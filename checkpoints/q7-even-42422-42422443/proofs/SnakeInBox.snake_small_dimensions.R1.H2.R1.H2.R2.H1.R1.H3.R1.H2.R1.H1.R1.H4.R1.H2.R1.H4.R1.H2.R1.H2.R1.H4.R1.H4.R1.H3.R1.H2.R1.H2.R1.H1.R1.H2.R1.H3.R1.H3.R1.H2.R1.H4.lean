import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38249 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359055) (lf 118759201587248) (lf 90117)) (node (lf 1035927981531652230) (lf 1117009263874179096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832672909) (lf 7896161339924160348238) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 114358336487432) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 3539327) (lf 936856486578520114) (lf 9597722763)) (node (lf 32439284424723) (lf 7896134290838605381660) (lf 32439284424723) (lf 32439284424723)) (node (lf 12544308438262509879316) (lf 1004403881905946644) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018041) (lf 972858892767887372) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801187861) (lf 107215269134388) (lf 936857587298123844) (lf 46732801187861)) (node (lf 66524816023577) (lf 9298275998224501112872) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 118756651925516) (lf 2023647) (lf 2023647))) (node (node (lf 10478020865789331144716) (lf 927827290380009496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738222010417) (lf 1080969471201902644) (lf 35738222010417) (lf 35738222010417)) (node (lf 16712081639) (lf 1099000918718709842) (lf 16712081639) (lf 16712081639)) (node (lf 3440927) (lf 114359142285332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 873778601320824964) (lf 3391835) (lf 114361826246704) (lf 873778601320824964)) (node (lf 1400875) (lf 7895963154052764991516) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 860278797419986952) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434676557187077582258228) (lf 936849886690082824) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1286285) (lf 119859854393368) (lf 8117414170323392626744) (lf 1286285)) (node (lf 64325255864371) (lf 6715398561528040243240) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 105014500917286) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846250171) (lf 882782497342357516) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 878304194132918326) (lf 118761216065606) (lf 5838675991)) (node (lf 32439015923739) (lf 9297978763947629002798) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 1004411580903374904) (lf 14832853205) (lf 14832853205)) (node (lf 17249050873) (lf 882786895388868628) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 1116985074618007576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1117012562409111604) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 6936606350433440595976) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 990883183661023270) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1613957) (lf 3178861) (lf 1098987168514752560) (lf 1613957)) (node (lf 1548429) (lf 819740897712701468) (lf 1548429) (lf 1548429)) (node (lf 63228026200147) (lf 118760074706952) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147479) (lf 8117450172732132589576) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288440841) (lf 1116999920441557020) (lf 114361558204472) (lf 3288440841)) (node (lf 93696104730989123407855638) (lf 1116985074618105896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 1099000915765919782) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792886373586534460) (lf 936849886958518284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1261021641035644936) (lf 927848738507571264) (lf 134154915807348) (lf 1261021641035644936)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 23623368796) (lf 122610043551804) (lf 23623368796) (lf 23623368796)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 116553870114840) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 9298239977124063477814) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 7305577260705321746440) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 9002956955159259398182) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2751537159) (lf 3342709) (lf 14496399408) (lf 2751537159)) (node (lf 35737416622121) (lf 8855256896282189807644) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 1004406080392364044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515448) (lf 945830695786921992) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 878304193596047406) (lf 9002893916859104002108) (lf 12013756563)) (node (lf 31339772813337) (lf 8043645199630836695080) (lf 31339772813337) (lf 31339772813337)) (node (lf 16644776148) (lf 122607894986800) (lf 16644776148) (lf 16644776148)) (node (lf 1056879) (lf 936857583540027404) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 1080980471888609364) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 963870381587218484) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 122610043633734) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 972885281584218132) (lf 3293461) (lf 3293461))) (node (node (lf 56628540203047) (lf 1080966172666970136) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 8855365002464456196160) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242032) (lf 8117315064743311228936) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3522881) (lf 7231970447087142141994) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 846777889042399280) (lf 286739)) (node (lf 31338833174537) (lf 1117012562409111576) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960239353996) (lf 8855401042256591503444) (lf 120960239353996) (lf 120960239353996)) (node (lf 16309182643) (lf 74774038839304) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 107212852920344) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 8043735265026314502172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704738771155) (lf 1004411578487455764) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389615731) (lf 6789149493632830849036) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108525670547) (lf 116553870237748) (lf 118761216049220) (lf 117108525670547)) (node (lf 94300641436780481642561560) (lf 954858784151732270) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9224371956382669815962) (lf 1004410480989077554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 1098955282677858316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020038557708) (lf 1080949679992307736) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115557171361) (lf 1080977167783411764) (lf 106115557171361) (lf 106115557171361)) (node (lf 16644964582) (lf 134154915053631) (lf 16644964582) (lf 16644964582)) (node (lf 3211559) (lf 9002956945263654748180) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 103361341259824) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 9297915703657241051164) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 860285394489851912) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 828737105475076104) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 385039) (lf 878294296783290396) (lf 7748515317645549535288) (lf 385039)) (node (lf 33538930286613) (lf 8043564134837543878696) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206549) (lf 1004403883113906214) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084845) (lf 945832893065068556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 118760544239686) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 9150422825756193669166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 118760075100216) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 945837291111579668) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 837765192095219736) (lf 221199) (lf 221199)) (node (lf 6778691653) (lf 1135043453861691444) (lf 6778691653) (lf 6778691653)) (node (lf 68727060930661) (lf 7748263089678137262088) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244337) (lf 7231952430489609371686) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 111057922768944) (lf 2617368583)) (node (lf 61026049810471) (lf 954848888547082268) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 122604674187272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 8117459179931387346952) (lf 16712130803) (lf 16712130803))) (node (node (lf 149536802701320) (lf 107213658423336) (lf 990910677626093624) (lf 149536802701320)) (node (lf 101717107859607) (lf 7822239234749645635624) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1004403883382341674) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 828739304498331660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 981890277923356707) (lf 990910679370924114) (lf 1269787)) (node (lf 33539064504349) (lf 8855401021365870575662) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 1099000917242314812) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 972878684514353172) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 136347495333912) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 9150449853951027707962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 972858892499451912) (lf 16175194287) (lf 16175194287)) (node (lf 3277113) (lf 114360618188842) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335881) (lf 3506553) (lf 134148204101680) (lf 335881)) (node (lf 62126769446959) (lf 7822257242551085383708) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 1098997065461956616) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 963877534318641198) (lf 891816087560699964) (lf 1220629)) (node (lf 66524816023607) (lf 7896161319033439420456) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 122608700391472) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 9002902897670079692812) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 1117010368419266646) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 864793387331960884) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 122609506795594) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 936857584076898324) (lf 3424537) (lf 3424537))) (node (node (lf 88859811084653856798556166) (lf 954868679756480536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 8043735284817523802176) (lf 14698504331) (lf 14698504331)) (node (lf 17248952529) (lf 6789167505832317108232) (lf 17248952529) (lf 17248952529)) (node (lf 3260741) (lf 936856486041649194) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 114361557778480) (lf 1204357)) (node (lf 12416524455) (lf 1135043453861691416) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 9298239993616737894484) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867109) (lf 972875385174114312) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 4496719896) (lf 1098992670234017842) (lf 1155085)) (node (lf 133603213598867) (lf 9150548916650155622428) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785941) (lf 118760074805268) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 8117315066942334484492) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747794) (lf 131948911951907) (lf 8117513256112264724548) (lf 116558702747794)) (node (lf 136902151184553) (lf 1135002771930906670) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241869853) (lf 990896933328093234) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 9002758786880050085908) (lf 1056893) (lf 1056893))) (node (node (lf 103914654638229) (lf 92362466721816) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151776) (lf 981901273039798324) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16644964520) (lf 1098999268176199772) (lf 16644964520) (lf 16644964520)) (node (lf 3326247) (lf 9003001981259928535060) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 118760409694256) (lf 9463472261)) (node (lf 12550758539) (lf 7084333436405832597532) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 860290892048072712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135043461982863572) (lf 936852085713371144) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892706443) (lf 107212853116956) (lf 9002893914660080746552) (lf 13892706443)) (node (lf 11363716799950966136882) (lf 819747494782468136) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9003002018649834406036) (lf 1004410480183771174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329366109) (lf 6789203536828359393292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 1098992671844630602) (lf 14429642887)) (node (lf 138001394393267) (lf 7896071250339426730030) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053717661) (lf 1098983324787834936) (lf 139103053717661) (lf 139103053717661)) (node (lf 3187075) (lf 1098959680723877908) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 981880382318559256) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 7822284278442500816950) (lf 116561454579844) (lf 116561454579844)) (node (lf 1639378441399517284) (lf 9002641686692668473352) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227955) (lf 972878685722312742) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 120960238452784) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 1116978477548339228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092925651) (lf 860278797688422412) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 9002920909869565952008) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 963877533915988008) (lf 9003002001051137835064) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 7084387486198430908456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 945860936517435434) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975708) (lf 972880883000770572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 1116999922857476160) (lf 134154915053676) (lf 3959644179)) (node (lf 68723839311925) (lf 9298140893534214635566) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 122610043617348) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 7231970434992514236436) (lf 3440913) (lf 3440913))) (node (node (lf 12886220956) (lf 954863182198259736) (lf 12886220956) (lf 12886220956)) (node (lf 22012280840) (lf 9150566947541339553850) (lf 22012280840) (lf 22012280840)) (node (lf 16040911023) (lf 747672308155727880) (lf 16040911023) (lf 16040911023)) (node (lf 3506491) (lf 1098971775351783466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92368171745412) (lf 3391869) (lf 7748461271151486107698) (lf 92368171745412)) (node (lf 7583703081) (lf 9297996768450533867548) (lf 7583703081) (lf 7583703081)) (node (lf 51132995624981) (lf 860278798225293332) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130745) (lf 666609713886167052) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004465171) (lf 1116999921649516590) (lf 990906279848017980) (lf 29139004465171)) (node (lf 35737953542185) (lf 9298113868637915480104) (lf 35737953542185) (lf 35737953542185)) (node (lf 12765696388194831515674) (lf 122609640030256) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105583) (lf 118761215590412) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 1135039060579942512) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 981886979388424244) (lf 516155) (lf 516155)) (node (lf 2023655) (lf 14967046352) (lf 2023655) (lf 2023655)) (node (lf 3375389) (lf 9002902902068126203924) (lf 3375389) (lf 3375389))) (node (node (lf 127005338443943) (lf 1116998268757737496) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832771275) (lf 8855401031261475225664) (lf 14832771275) (lf 14832771275)) (node (lf 7852679219) (lf 972870987127537672) (lf 7852679219) (lf 7852679219)) (node (lf 3375433) (lf 8117459198623085019178) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 101162317971504) (lf 1597575)) (node (lf 11342766217) (lf 6862945485923151052828) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 9298276025712291807322) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 6936804508817045258248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537246859) (lf 107215269134360) (lf 7231970454783723536440) (lf 10537246859)) (node (lf 133053390676114) (lf 9150666010240467468316) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510599237829) (lf 122605479493652) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980598971) (lf 972870987395973132) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 136347495456820) (lf 1098997069488488516) (lf 1237015)) (node (lf 136351858475176) (lf 7896026214343152943150) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369941) (lf 860290895269298232) (lf 8389369941) (lf 8389369941)) (node (lf 8658034753) (lf 9002776801278559600660) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730837) (lf 927833887449874456) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1080981565829988404) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 6124949611188743929864) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 828753594659766310) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3260771) (lf 114362497417264) (lf 1155205)) (node (lf 1053944579064422538) (lf 8043564128240474112028) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16107839694) (lf 1004411577682149384) (lf 16107839694) (lf 16107839694)) (node (lf 138555110105300) (lf 9002857859474782650376) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 927837190347636870) (lf 927848736091652124) (lf 936859785516105784) (lf 927837190347636870)) (node (lf 65424767508519) (lf 954855485616848936) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 990896932522786854) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 6936804511016068513804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301653) (lf 981891933633462330) (lf 990907380701823058) (lf 31337759301653)) (node (lf 9224227824150620029098) (lf 9298023799943902789678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1004411581171810364) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 972875385979420692) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 100059182432280) (lf 1826977) (lf 1826977)) (node (lf 5302181895) (lf 7896161326730020814902) (lf 5302181895) (lf 5302181895)) (node (lf 7584211047) (lf 6567707497755597504520) (lf 7584211047) (lf 7584211047)) (node (lf 3375413) (lf 936856485773213734) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 990907372917112880) (lf 13356032135)) (node (lf 855780147877691534) (lf 7600878299267658596380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133604958691475) (lf 1004400582834143244) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577650871) (lf 114358336978952) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 95661001654307) (lf 936856487249608764) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9150422822457658785832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376788) (lf 1098983323848310826) (lf 14564376788) (lf 14564376788)) (node (lf 1139548161054572732) (lf 936856484028383244) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107389979) (lf 981897981551394894) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 837769590141796404) (lf 12953559227) (lf 12953559227)) (node (lf 1925315) (lf 1098986074036666436) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8117414150532183326740) (lf 3178773) (lf 3178773))) (node (node (lf 1384581) (lf 864793387331960856) (lf 1384581) (lf 1384581)) (node (lf 50033081278475) (lf 9298276008120105762874) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946225) (lf 7231871349203642138632) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375425) (lf 972878685990748202) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 936852088531943474) (lf 2885787659)) (node (lf 32439284441139) (lf 8043645193033766928412) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 122605479002132) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114393) (lf 7305577262904345001996) (lf 16712114393) (lf 16712114393))) (node (node (lf 46731190542357) (lf 107214597963828) (lf 1098997068951617596) (lf 46731190542357)) (node (lf 66524279119913) (lf 9150566937645734903848) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139083) (lf 12818677808) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 972892977628856332) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 85765396856856) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 927847081589604404) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 118761350226002) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077))) (node (node (lf 819750800968704134) (lf 1135020364117164056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832722061) (lf 9298140903429819285568) (lf 14832722061) (lf 14832722061)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691)) (node (lf 3244363) (lf 846774590507466800) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 990889780730806320) (lf 286725)) (node (lf 1384489) (lf 1135023662652096536) (lf 1384489) (lf 1384489)) (node (lf 120960239354052) (lf 9298140911126400680014) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577880243) (lf 945830694041813000) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 13086654499) (lf 972885283597484082) (lf 10403029131)) (node (lf 63225878470707) (lf 9150512887853136592924) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308438262509764628) (lf 860290892853379092) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16711884985) (lf 8117234002149041668108) (lf 16711884985) (lf 16711884985))) (node (node (lf 83418980732527781374738436) (lf 113254932578339) (lf 972886384317087812) (lf 83418980732527781374738436)) (node (lf 66524279021593) (lf 819750793317351470) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 860290894866645042) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 1098997065730392076) (lf 2023615) (lf 2023615))) (node (node (lf 10478164980977407000588) (lf 954848888546885656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806492703664705601592) (lf 1116998268757737524) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175128745) (lf 120960776134748) (lf 16175128745) (lf 16175128745)) (node (lf 3490079) (lf 1098992668220751892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3490139) (lf 945859281344233520) (lf 1089541)) (node (lf 32438747488267) (lf 8043537106642709839900) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967695) (lf 1004393985495842824) (lf 131405666967695) (lf 131405666967695)) (node (lf 112434528969722038816768052) (lf 7748461248061741924360) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 131954482479128) (lf 846777892263657528) (lf 1171471)) (node (lf 33538661834773) (lf 6862972514117985091624) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771093) (lf 860285396503117862) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846119099) (lf 891789696731316236) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 878307492667850806) (lf 114362497728582) (lf 3691175955)) (node (lf 67623924949035) (lf 7084387489496965791790) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 1004413779926663224) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050865) (lf 891794094777827348) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414155484147122316) (lf 1134999473395925016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1135026961187029044) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 7231754255613330292744) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 91266713255974) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3195245) (lf 114362765885488) (lf 1105927)) (node (lf 12617859212) (lf 837755296490618908) (lf 12617859212) (lf 12617859212)) (node (lf 50033483997203) (lf 122610043125768) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147447) (lf 882780301003620360) (lf 8121147447) (lf 8121147447))) (node (node (lf 149534520999944) (lf 1135014318951071772) (lf 1098992670636671032) (lf 149534520999944)) (node (lf 93696104730989123407757334) (lf 1134999473396023336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 105014769352746) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 7748461250260765179916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1261038683667218452) (lf 954868679756480547) (lf 120960238583900) (lf 1261038683667218452)) (node (lf 35738222026805) (lf 8855392014166615818286) (lf 35738222026805) (lf 35738222026805)) (node (lf 23623368796) (lf 990896933999181884) (lf 23623368796) (lf 23623368796)) (node (lf 3178765) (lf 7453313349478921994260) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 117653515960344) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 9298276005921082507318) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 7453151213295266594824) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 828755793683021866) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1677795333) (lf 3252619) (lf 134154915053616) (lf 1677795333)) (node (lf 3288719401) (lf 9150404801462079504412) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 882810539720867852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583224) (lf 9002956938666584981512) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14161240211) (lf 864786790262095907) (lf 7453376421863937851452) (lf 14161240211)) (node (lf 66524279136309) (lf 8855301938875533361192) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 105015977410608) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 972886380558991372) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 1135023667417153620) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 1080963973643681844) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 8117450179329202356244) (lf 3326229) (lf 3326229))) (node (node (lf 56628003266567) (lf 1116994970222805016) (lf 56628003266567) (lf 56628003266567)) (node (lf 15772278987) (lf 9150512907644345892928) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200722992) (lf 747672312182259720) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3547567) (lf 7305757423382114566186) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 882806686598234160) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 1135026961187029016) (lf 31339370061833) (lf 31339370061833)) (node (lf 120959836651660) (lf 9298122900026426048596) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056519836713138) (lf 1098953083654111240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 107213658325016) (lf 972886383109128242) (lf 11476885643)) (node (lf 102816619585683) (lf 8855392004271011168284) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307530389) (lf 1004413777510744084) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615707) (lf 936839991353720844) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670533) (lf 116561319460916) (lf 114362363510852) (lf 117108525670533)) (node (lf 106115288719529) (lf 981880382318608430) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 1004411580500721714) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 747678905225494548) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 1116978477548142616) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118368) (lf 1117005965339246644) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136355549855912) (lf 134154915668084) (lf 136355549855912) (lf 136355549855912)) (node (lf 3227943) (lf 990910675210174484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1098981670956531760) (lf 1409392645)) (node (lf 12550791339) (lf 783712100559470620) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 1004400582565707784) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 9002839845076273135624) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 647183) (lf 878297595318222876) (lf 972885284000137272) (lf 647183)) (node (lf 64325524332597) (lf 8855220874082240544808) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470204565) (lf 860290894061338662) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732019293) (lf 118756651433996) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 1098997069622706246) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 122610043519032) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 118757188304916) (lf 17248952513) (lf 17248952513))) (node (node (lf 516123) (lf 864786790262095896) (lf 516123) (lf 516123)) (node (lf 6778560517) (lf 7084387493895012302902) (lf 6778560517) (lf 6778560517)) (node (lf 13429788193594314408036) (lf 972854494452875272) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326257) (lf 7453313359374526644262) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 1098989367538040880) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 963856087936040988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102158438002440724053245970) (lf 1099000913752653832) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 972888579313844232) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 878304193193394216) (lf 118759604715576) (lf 1204243)) (node (lf 135802102669479) (lf 8855256902879259574312) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 860290894329774122) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 9002839847275296391180) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946378259) (lf 981890277923381312) (lf 1098997070428012626) (lf 1946378259)) (node (lf 68723570860085) (lf 9298122879135705120814) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 1004411581708681284) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 8117396136133673811988) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 138546787024920) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 945849385739485226) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751668233) (lf 3539321) (lf 6936804531906789441586) (lf 2751668233)) (node (lf 7583703087) (lf 8043618171436002656284) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 105012756578316) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 990866692060708872) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496403) (lf 1080959575597105187) (lf 9002902924058358759484) (lf 15944596496403)) (node (lf 31339772715033) (lf 8043735271623384268840) (lf 31339772715033) (lf 31339772715033)) (node (lf 50033349713947) (lf 111063492804656) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093889000144529899582) (lf 8117477196528920117260) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 927843783054671924) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798631) (lf 118760813355082) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 972886381095862292) (lf 3473689) (lf 3473689))) (node (node (lf 88859811120682653817520134) (lf 963875879145439256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 8855392024062220468288) (lf 15772246155) (lf 15772246155)) (node (lf 140753663541456) (lf 7231889363602151653384) (lf 140753663541456) (lf 140753663541456)) (node (lf 3293509) (lf 972885283060613162) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 945857082320945200) (lf 1597573)) (node (lf 11342766217) (lf 6420223628153316507676) (lf 11342766217) (lf 11342766217)) (node (lf 1504245711217672206) (lf 9298276022413756923988) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 68727597867093) (lf 8117369107938839773192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946263563) (lf 13086654488) (lf 1098997068280528946) (lf 1946263563)) (node (lf 102266796662930) (lf 8855419025868775440412) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470319301) (lf 122610043224084) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599027) (lf 9002758782482003574796) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558232961156) (lf 131948912074804) (lf 9002956971651933814852) (lf 116558232961156)) (node (lf 105565532897448) (lf 6863008546213539004462) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718605909) (lf 1004423675128807474) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 765693303735009300) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 819747494782369816) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 1080980466318344244) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 1098959680724369428) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 990899676335603760) (lf 10000343173)) (node (lf 15772115115) (lf 7600842270470639566876) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 1004406080123928584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138555110105330) (lf 972880882732335112) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 936857586492817464) (lf 11745222791)) (node (lf 1499191) (lf 837761893560385576) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 909832139229970470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366077) (lf 936846588423585804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 9002956974950468698186) (lf 14429905047)) (node (lf 138001394393259) (lf 8043645202929371578414) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 1099000916973879352) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 6789203541226405904404) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 1080959575597105176) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 6124985639985762959368) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277107) (lf 828753598149492774) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13959528496) (lf 13355835527)) (node (lf 96218744414351) (lf 1134992876326256668) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 860280996711710732) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 945870280084570120) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 1116985074618007587) (lf 1098979471933669432) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 7822257249148155150376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 118760074985514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 8117414146134136815628) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107127827) (lf 1135014321366990912) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311901) (lf 9150666020136072118318) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1004423676336767044) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 7305757411287486660628) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 1080963973643681816) (lf 319523) (lf 319523)) (node (lf 22012264456) (lf 9298140900131284402234) (lf 22012264456) (lf 22012264456)) (node (lf 16040714415) (lf 6567788562548890320904) (lf 16040714415) (lf 16040714415)) (node (lf 3522875) (lf 9002812842170206535722) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11275411590) (lf 3416479) (lf 972878686527619122) (lf 11275411590)) (node (lf 7583834161) (lf 7600923335263932383260) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158341) (lf 1004393986301149204) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 6567707499954620760076) (lf 17249018101) (lf 17249018101))) (node (node (lf 46731190509587) (lf 1135014320159031342) (lf 114361826639932) (lf 46731190509587)) (node (lf 35737953542169) (lf 9150548923247225389096) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 14497079344) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 990906276626792460) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025429) (lf 1135043458626453624) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 1080966172666970164) (lf 516151) (lf 516151)) (node (lf 1892551) (lf 122610312151132) (lf 1892551) (lf 1892551)) (node (lf 3391773) (lf 936859783100186644) (lf 3391773) (lf 3391773))) (node (node (lf 100616656707719) (lf 1135012667535654936) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027415693) (lf 9150548936441364922432) (lf 14027415693) (lf 14027415693)) (node (lf 7986896947) (lf 8117333079141820743688) (lf 7986896947) (lf 7986896947)) (node (lf 3424585) (lf 9002920928561263624234) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1098979471933243440) (lf 1204363)) (node (lf 12416524425) (lf 7084306414808068325404) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967755) (lf 9298276037806919712880) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329169461) (lf 7231952413996934955016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155211) (lf 113262784528408) (lf 7305757431078695960632) (lf 1155211)) (node (lf 1089973376620322962) (lf 9298239962830412316700) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134705007239381) (lf 1098983322371915796) (lf 134705007239381) (lf 134705007239381)) (node (lf 16846315739) (lf 9002776796880513089548) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 136352529055796) (lf 990899677409542212) (lf 1677910035)) (node (lf 136352328261800) (lf 8043600166933097791534) (lf 136352328261800) (lf 136352328261800)) (node (lf 6241820701) (lf 1004406083345154104) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 801722100888240148) (lf 1056881) (lf 1056881))) (node (node (lf 6936696433977169445004) (lf 954855485616750616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 1117010363385823284) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 6272523563778688778248) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 882796790993518630) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 118760543928368) (lf 13221601413)) (node (lf 1548459) (lf 8855220867485170778140) (lf 1548459) (lf 1548459)) (node (lf 1728595) (lf 1004413776705437704) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 1006739465) (lf 963877533110681628) (lf 972888582535069752) (lf 1006739465)) (node (lf 65424633258023) (lf 963862685005807656) (lf 65424633258023) (lf 65424633258023)) (node (lf 1540295949585891350) (lf 1004423674323501094) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 114852675792889672658419772) (lf 7231952416195958210572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301641) (lf 1080971125435793466) (lf 1098993771758911570) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 7822347324439237607470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 909832140706365500) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 9002812830075578630164) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 102258474123288) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 8855392018564662329398) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211023) (lf 6789068426640514777096) (lf 7584211023) (lf 7584211023)) (node (lf 3424565) (lf 972885282792177702) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 115455969345584) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 7822239228152575868956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 860288693293219852) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 1098992667415445512) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 95662008336430) (lf 972885284268572732) (lf 14161191059)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 136354006221012) (lf 105015306240048) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153060609204125884) (lf 7748515293456293724172) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 864791188308672564) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 1099000917779185732) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 9002857866071852417044) (lf 3195157) (lf 3195157))) (node (node (lf 1376388) (lf 927843783054671896) (lf 1376388) (lf 1376388)) (node (lf 12175328519692063694914) (lf 7822347334334842257472) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084186161) (lf 936839991085285384) (lf 70926084186161) (lf 70926084186161)) (node (lf 3440961) (lf 8117396148228301717546) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3383707) (lf 972880885550907442) (lf 5033271307)) (node (lf 30240126951443) (lf 8855301932278463594524) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995510293) (lf 860285395295158292) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 7453151215494289850380) (lf 16712114361) (lf 16712114361))) (node (node (lf 29138736029701) (lf 107214866432052) (lf 990895279363031100) (lf 29138736029701)) (node (lf 66524279119897) (lf 9298140890235679752232) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139035) (lf 134153237332016) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056415) (lf 8117513225325939146764) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 819740897712504856) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 954868679756480564) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 122610043732050) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 945870280889876500) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531660455) (lf 963886874261880856) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14832771269) (lf 9150666030031676768320) (lf 14832771269) (lf 14832771269)) (node (lf 16846332147) (lf 846751500763267080) (lf 16846332147) (lf 16846332147)) (node (lf 3260747) (lf 882803388063301680) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 97863783039024) (lf 90119)) (node (lf 31339370061863) (lf 1080981565829988376) (lf 31339370061863) (lf 31339370061863)) (node (lf 990906280788394124) (lf 9298276019115222040654) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846315731) (lf 118756382998536) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 107214597963811) (lf 8117450195821876772914) (lf 11476770955)) (node (lf 92484965266054652776169490) (lf 9298086840443081441308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510599237843) (lf 1004406080929234964) (lf 121510599237843) (lf 121510599237843)) (node (lf 9445854497302812229816) (lf 666609717912698892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 83418980840614172431630340) (lf 113254932701236) (lf 936859786321412164) (lf 83418980840614172431630340)) (node (lf 94300641436780481776877608) (lf 837765192095268910) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956933029675162) (lf 1004406082942500914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 990868891083964428) (lf 1958111) (lf 1958111))) (node (node (lf 10478164998020038606868) (lf 963856087935844376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601584) (lf 1135012667535654964) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16711999657) (lf 122610312216668) (lf 16711999657) (lf 16711999657)) (node (lf 3522847) (lf 972892978165727252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3318163) (lf 118759872757808) (lf 872488965)) (node (lf 10994736881380318601250) (lf 8855193845887406506012) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 1004396184519131144) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676543674628493180980) (lf 972878683709046792) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 122891) (lf 136352529055768) (lf 9002857885863061717048) (lf 122891)) (node (lf 64325524299827) (lf 7084333443002902364200) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206597) (lf 1004400584578973734) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 909804095509233676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659603) (lf 927848737836482614) (lf 1098992671576195142) (lf 5838659603)) (node (lf 94902964506261946789871642) (lf 7822257252446690033710) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733455517) (lf 122609506648120) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050817) (lf 909808493555744788) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 95661001654296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1117024657037197364) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 7453115184498247565320) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178801) (lf 1098969576328527910) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 118760812396592) (lf 2617319431)) (node (lf 1433647) (lf 864776894657495068) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 1004423672310235144) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 9002893888271801679880) (lf 7986798647) (lf 7986798647))) (node (node (lf 149536802717708) (lf 92362466721827) (lf 972892980581646392) (lf 149536802717708)) (node (lf 101717107957927) (lf 6863008542915004121128) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 860285396771553322) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 972878683977482252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1261038683667218440) (lf 954870336271843392) (lf 1098999269317050460) (lf 1261038683667218440)) (node (lf 35738222026781) (lf 9150539919346505515054) (lf 35738222026781) (lf 35738222026781)) (node (lf 2883712) (lf 105015977803836) (lf 2883712) (lf 2883712)) (node (lf 3244301) (lf 936849887495389204) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 119852807651352) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 7822284280641524072506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 936830095480487944) (lf 16175194343) (lf 16175194343)) (node (lf 3178809) (lf 846770192460939306) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2751668233) (lf 3424633) (lf 120953527566384) (lf 2751668233)) (node (lf 62125695688745) (lf 9297978754052024352796) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 1004411577950584844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693423836756623416) (lf 990910674404868104) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161436819) (lf 864786790463569966) (lf 936857586761252924) (lf 14161436819)) (node (lf 35737953558569) (lf 9150449844055423057960) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 122608163455024) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 8117459182130410602508) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 1116992771199516724) (lf 16980123837) (lf 16980123837)) (node (lf 1603345246266892356) (lf 122608834936902) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3375385) (lf 882786898073387028) (lf 3375385) (lf 3375385))) (node (node (lf 56628540137479) (lf 1135009369000722456) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893197963) (lf 9298086860234290741312) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200706608) (lf 9002758780282980319240) (lf 1657395039200706608) (lf 1657395039200706608)) (node (lf 3178821) (lf 7453331375972059414570) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 891813885987192880) (lf 1106053)) (node (lf 1333091880732508168) (lf 1117024657037197336) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 120960239304844) (lf 9298140914424935563348) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007157) (lf 6789203534629336137736) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 107214061027352) (lf 891810590002561074) (lf 13624500363)) (node (lf 133603213631667) (lf 9298113862040845713436) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 122609506353172) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 7748380185467472363532) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 117660831105076) (lf 1098992671441977412) (lf 85771907383428)) (node (lf 136902151184567) (lf 1080959575597154350) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 118760075051058) (lf 6241869909) (lf 6241869909)) (node (lf 8658067577) (lf 6789149498030877360148) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1134992876326060056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151800) (lf 1135020364117164084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16108011688) (lf 134155385634932) (lf 16108011688) (lf 16108011688)) (node (lf 3260711) (lf 118757188796436) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 114362363183152) (lf 4630618117)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 860288693024784392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 7231970428395444469768) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 85765396914204) (lf 8117450199120411656248) (lf 5301985295)) (node (lf 64325255864341) (lf 9150368779262130241576) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 1004406082137194534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926889558125) (lf 990868890009862156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 990900776921169990) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 7600923345159537033262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353237) (lf 105015709368376) (lf 16980353237) (lf 16980353237)) (node (lf 1157563659344281792) (lf 990873288056373268) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 188431) (lf 927837185984806936) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 7822257256844736544822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639371844329750628) (lf 8117197971152999383048) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162419) (lf 936849888703348774) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 115462680231984) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 981870486713958428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 860268902083624972) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 8117477194329896861704) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 878307491728326696) (lf 1098997068683182136) (lf 1543675923)) (node (lf 100617327796375) (lf 9150404808059149271080) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 882810541734133802) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224522429) (lf 936852085981806604) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 981891934036115520) (lf 9003002015344788996178) (lf 3959660571)) (node (lf 68723570860061) (lf 8855419035764380090414) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 122609506746436) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 828743702544842772) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 837769590141796376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4765294601) (lf 8855392020763685584954) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 666607518889443336) (lf 16040943791) (lf 16040943791)) (node (lf 3391803) (lf 990885382684278826) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 7453313365971596410930) (lf 92368171745412)) (node (lf 4362477609) (lf 8855274910680699322396) (lf 4362477609) (lf 4362477609)) (node (lf 51132995625029) (lf 1098983321835044876) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 9003001974662858768392) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29138736029715) (lf 1080959575597277230) (lf 936859785784541244) (lf 29138736029715)) (node (lf 66524279136297) (lf 8855392010868080934952) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191374874) (lf 14966980656) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105595) (lf 9002920912068589207564) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 1135026965952036954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 954865381221548084) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 8117459186528457113620) (lf 3490073) (lf 3490073))) (node (node (lf 100617059377319) (lf 981890277923356696) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 9150539929242110165056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 936842190108573704) (lf 1990771) (lf 1990771)) (node (lf 3342661) (lf 8117450191423830261802) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 118759604289584) (lf 1138823)) (node (lf 1384615) (lf 756690502795198492) (lf 1384615) (lf 1384615)) (node (lf 1504262753983479822) (lf 9298140915524447191126) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727597867061) (lf 801715507710803976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946263557) (lf 107214597963800) (lf 9003001997752602951730) (lf 1946263557)) (node (lf 133053390700723) (lf 9150566931048665137180) (lf 133053390700723) (lf 133053390700723)) (node (lf 117112149942421) (lf 1004423673115541524) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 6789167508031340363788) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 131954482479156) (lf 990910678431400004) (lf 954848892909928580)) (node (lf 1116998273120780456) (lf 7084369475098456277038) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294557) (lf 105015306715186) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 972870987932844052) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719763613) (lf 837761893560287256) (lf 121508719763613) (lf 121508719763613)) (node (lf 1597507) (lf 1117009263874179124) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 134153237332076) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 6789167522324991524902) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3162467) (lf 107759387836464) (lf 1122437)) (node (lf 102816082649227) (lf 7822203199355556839452) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 882810539452432392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498580) (lf 8117414143935113560072) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892706439) (lf 878304192388087836) (lf 972886383511781432) (lf 13892706439)) (node (lf 31339772796967) (lf 864783491727261736) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 118760074952742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329235005) (lf 8117369110137863028748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 963870385950048390) (lf 927848738104918074) (lf 1098997069891141706) (lf 963870385950048390)) (node (lf 138001260109995) (lf 8855301942174068244526) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 882810542942093372) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227907) (lf 6936777493816350752788) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1116988373152940056) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 9150449851752004452406) (lf 5839118407) (lf 5839118407)) (node (lf 1957999) (lf 6272559592575707807752) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 7231970444888118886438) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 134154378182704) (lf 11208417415)) (node (lf 131403384971431) (lf 6863008536317934354460) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 105012756086796) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 118761215557640) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1116985074618228776) (lf 7305793462074738245692) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8043618178033072422952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043093) (lf 122610043404330) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445872513900345000124) (lf 846753703007846412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959644171) (lf 954876383787122766) (lf 3959644171) (lf 3959644171)) (node (lf 68723570810909) (lf 9298239972726016966702) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 107764958199876) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 936852086518677524) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 1116992771199516696) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 6789149491433807593480) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244349) (lf 7453313361573549899818) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11275411588) (lf 3506557) (lf 8117396152626348228658) (lf 11275411588)) (node (lf 11216124835161333678120) (lf 7822284264148849655836) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 46734814781461) (lf 860280997248581652) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283609) (lf 6789068428839538032652) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15944596496389) (lf 100059182432291) (lf 1098992670905106492) (lf 15944596496389)) (node (lf 66524816023605) (lf 9298122875837170237480) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 14967046192) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 114358605414412) (lf 2105535) (lf 2105535))) (node (node (lf 33537051025421) (lf 756690501989793816) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 1116994970222805044) (lf 516143) (lf 516143)) (node (lf 1892519) (lf 14966980716) (lf 1892519) (lf 1892519)) (node (lf 3440925) (lf 972888580119150612) (lf 3440925) (lf 3440925))) (node (node (lf 100617059360903) (lf 981897974504865816) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 9298122889031309770816) (lf 14832722117) (lf 14832722117)) (node (lf 8255332435) (lf 765686710691774472) (lf 8255332435) (lf 8255332435)) (node (lf 3457353) (lf 9002956957358282653738) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 882808885621522480) (lf 1597579)) (node (lf 1515689) (lf 7600815248872875294748) (lf 1515689) (lf 1515689)) (node (lf 114912858300559) (lf 1004379691844468744) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676557187077582389332) (lf 7305739390291907379208) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 116561319460888) (lf 936852088934596664) (lf 10537246853)) (node (lf 33538930286643) (lf 9298275991627431346204) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510599237781) (lf 1099000914557960212) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846315707) (lf 828739301008605196) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 138546787147828) (lf 9003002007648207601732) (lf 1677910023)) (node (lf 1531963) (lf 8855256906177794457646) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 882810542673657912) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 828743699055116308) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 963862685005709336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 1135024762163740724) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 630578717843881992) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 114360349753382) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3342691) (lf 990900775847247920) (lf 1220741)) (node (lf 1400973) (lf 9150368772665060474908) (lf 1400973) (lf 1400973)) (node (lf 50033618231379) (lf 122609506254856) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 936856483759947784) (lf 8121147507) (lf 8121147507))) (node (node (lf 3288457229) (lf 981891931620196380) (lf 118761215950904) (lf 3288457229)) (node (lf 65424633258007) (lf 981877083783725096) (lf 65424633258007) (lf 65424633258007)) (node (lf 1540295949585793046) (lf 105014501408806) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 114852675792889672658288700) (lf 7305739392490930634764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759285257) (lf 1116999922454822970) (lf 120960776274012) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 9150512897748741242926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23623368796) (lf 945860937725395004) (lf 23623368796) (lf 23623368796)) (node (lf 3318163) (lf 6936804515414115024916) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 105557411659800) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 9298113876334496874550) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 6936642379230459625480) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 972886382303821862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1098993765584617520) (lf 1122313)) (node (lf 1071961176664260750) (lf 7896026204447548293148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 1004403881369075724) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693423836756623476) (lf 972892977360420872) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12013723795) (lf 107214061076526) (lf 8117450201319434911804) (lf 12013723795)) (node (lf 35737953558581) (lf 7600923341861002149928) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354006221012) (lf 122607492284464) (lf 136354006221012) (lf 136354006221012)) (node (lf 1056891) (lf 972885281047347212) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 1135020368882270286) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 927841584031383604) (lf 139101174472891) (lf 139101174472891)) (node (lf 133056612319426) (lf 1004418178912763974) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227925) (lf 936856484565254164) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 954865381221548056) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 7896134310629814681664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723052) (lf 7748380183268449107976) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 828755797172748330) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885804043) (lf 3408255) (lf 8117414167024857743410) (lf 2885804043)) (node (lf 32439150206995) (lf 9150449837458353291292) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045589) (lf 1004400583371014164) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641107641) (lf 936830095748923404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801155093) (lf 105557411659811) (lf 9003002003250161090620) (lf 46732801155093)) (node (lf 35737953443865) (lf 9150666016837537234984) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 134155384815664) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 9002956940865608237068) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 837755296490422296) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 963875879145439284) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1004423677276291154) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 118761215655956) (lf 3359007) (lf 3359007))) (node (node (lf 1035923583082487942) (lf 981901273039798296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027366541) (lf 9298239982621621616704) (lf 14027366541) (lf 14027366541)) (node (lf 16443662547) (lf 882780298319101960) (lf 16443662547) (lf 16443662547)) (node (lf 3293515) (lf 114361155076144) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 1098976173398310960) (lf 155659)) (node (lf 26940786663433) (lf 1135024762163740696) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362766885004) (lf 8043744303011894837332) (lf 114362766885004) (lf 114362766885004)) (node (lf 16846315699) (lf 990866690986606600) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 107215269134371) (lf 882803390747803698) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 7896161312436369653788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530437) (lf 1004410478975811604) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056315) (lf 9002677717688710758412) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371454885892) (lf 113262784528436) (lf 972888583340376132) (lf 83418980840616371454885892)) (node (lf 94300641405253634983526424) (lf 864786790262145070) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029609626) (lf 882810542271004722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 9003001976861882023948) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020038606860) (lf 981870486713761816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705568816) (lf 954876376337989684) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16712081577) (lf 14497079404) (lf 16712081577) (lf 16712081577)) (node (lf 3162407) (lf 8117513229723985657876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 990895278289027120) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 9150341751067296202780) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 105012487651336) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187076642734132) (lf 8117396129536604045320) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 122887) (lf 138551552344088) (lf 936856486981173304) (lf 122887)) (node (lf 64324987412501) (lf 7822203205952626606120) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 860288695038050342) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 114358604922892) (lf 2072701) (lf 2072701))) (node (node (lf 3691175943) (lf 954870335600754742) (lf 972892981521170502) (lf 3691175943)) (node (lf 94905178124558541550665770) (lf 8855274920576303972398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 1004418177973239864) (lf 16980353243) (lf 16980353243)) (node (lf 17249018097) (lf 114359141793812) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 819750793317302296) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1135039055815114804) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 936825697433911304) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211569) (lf 9002812839971183280166) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 990902974870536240) (lf 4764803079)) (node (lf 26941189349415) (lf 927827290380206108) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222141603906) (lf 105012488142856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 972886380290555912) (lf 7986667575) (lf 7986667575))) (node (node (lf 149536802717704) (lf 92363473453096) (lf 9002956965054864048184) (lf 149536802717704)) (node (lf 135802102669491) (lf 7084369471799921393704) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 860288695306485802) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067049149) (lf 8117396131735627300876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1261038683667202056) (lf 963877535526600768) (lf 134154378182764) (lf 1261038683667202056)) (node (lf 68723839311931) (lf 9298113871936450363438) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1098983325056270396) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 7748461254658811691028) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 131948911951896) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 8855301948771138011194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 7748299118475156291592) (lf 16175194319) (lf 16175194319)) (node (lf 3211577) (lf 909820588183650346) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204809) (lf 3449251) (lf 1098999263142838320) (lf 204809)) (node (lf 4362477615) (lf 7084387479601361141788) (lf 4362477615) (lf 4362477615)) (node (lf 8929206032956583854226) (lf 118760074739724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693423836756607032) (lf 118756383490056) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 972886383780216892) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 9298023796645367906344) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 107764957872176) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007679) (lf 891789699281633292) (lf 1007679) (lf 1007679))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 1135007169977434164) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1099000917913403462) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 9002893894868871446548) (lf 3408153) (lf 3408153))) (node (node (lf 88858040197222780681601030) (lf 927847081589604376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772377291) (lf 7896161332227578953792) (lf 15772377291) (lf 15772377291)) (node (lf 16175194321) (lf 765686706665242632) (lf 16175194321) (lf 16175194321)) (node (lf 3227973) (lf 936852087995072554) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 909828284765110320) (lf 1138821)) (node (lf 1333096279248805896) (lf 1135039055815114776) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 6936777487219280986120) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7453250302387237781643) (lf 3489947672) (lf 9002902918560800620594) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 8043744272225569259548) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206611) (lf 1004418175557320724) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332443) (lf 972868788372684812) (lf 8255332443) (lf 8255332443))) (node (node (lf 954848892909928580) (lf 119859854393396) (lf 972892981386952772) (lf 954848892909928580)) (node (lf 136901614297257) (lf 1116988373152989230) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369947) (lf 122610043469874) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 747678909252026388) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730843) (lf 783718697226534936) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 963886874261880884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16644882600) (lf 122610311331932) (lf 16644882600) (lf 16644882600)) (node (lf 3309863) (lf 1098997066267262996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 945863679390810160) (lf 4630683653)) (node (lf 15772016811) (lf 6862972507520915324956) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 1004403881100640264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 7305757404690416893960) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 85766403686428) (lf 882806689282687032) (lf 11745222795)) (node (lf 64325524299797) (lf 9297942731852075089960) (lf 64325524299797) (lf 64325524299797)) (node (lf 8117540287063797563540) (lf 882810541465698342) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926889492573) (lf 1098955282677366796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 990906280787542090) (lf 12282159239)) (node (lf 103916399648923) (lf 7822284274044454305838) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832803997) (lf 122607895412792) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 81371108605972) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580033433614) (lf 954858784151683096) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14295801989) (lf 8855274924974350483510) (lf 14295801989) (lf 14295801989)) (node (lf 1639378441600868458) (lf 630578721870413832) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195187) (lf 7748461264554416341030) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 14497218608) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 1080949679992504348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 1004384090159480844) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 909801898767892488) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 927848736896958504) (lf 990893080339775544) (lf 3422724115)) (node (lf 135801968418983) (lf 9297978760649094119464) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1004411579963850794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 7748479264659274694668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 1080971125838446656) (lf 1098999269853921372) (lf 6107144219)) (node (lf 35738221977629) (lf 9150566940944269787182) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 1004418178778546244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 9002839851673342902292) (lf 3408145) (lf 3408145))) (node (node (lf 12953329821) (lf 864791188308672536) (lf 12953329821) (lf 12953329821)) (node (lf 22012280900) (lf 9298113878533520130106) (lf 22012280900) (lf 22012280900)) (node (lf 16040911055) (lf 9002677715489687502856) (lf 16040911055) (lf 16040911055)) (node (lf 3440955) (lf 93465736511530) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9195012228) (lf 3219847) (lf 936849889508655154) (lf 9195012228)) (node (lf 62126769446953) (lf 9150422815860589019164) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045651) (lf 1099000914021089292) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130777) (lf 1098953083654602760) (lf 16712130777) (lf 16712130777))) (node (node (lf 46730922074131) (lf 1080971124630487086) (lf 118761215983676) (lf 46730922074131)) (node (lf 66524279136281) (lf 9150539916047970631720) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191309338) (lf 115461539381296) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105591) (lf 945870280353005580) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1117024662070427760) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 963872580610506804) (lf 532543) (lf 532543)) (node (lf 1958119) (lf 14497218751) (lf 1958119) (lf 1958119)) (node (lf 3522841) (lf 891794097328144404) (lf 3522841) (lf 3522841))) (node (node (lf 96218610196615) (lf 1080969471201902616) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027415749) (lf 9298113881832055013440) (lf 14027415749) (lf 14027415749)) (node (lf 7852679251) (lf 7748398197666958622728) (lf 7852679251) (lf 7852679251)) (node (lf 3162439) (lf 936857585553293354) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 990893079265738800) (lf 1204359)) (node (lf 12416524455) (lf 6715371533333206204444) (lf 12416524455) (lf 12416524455)) (node (lf 1504262753983447054) (lf 9298276023513268551766) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 66528306045013) (lf 9002812823478508863496) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1206980094170578948) (lf 107214866432024) (lf 1098976173398786098) (lf 1206980094170578948)) (node (lf 133053122240658) (lf 9298140883638609985564) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470319253) (lf 105013293449236) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 7748398199865981878284) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747780) (lf 136347495333923) (lf 118760410021956) (lf 116558702747780)) (node (lf 136352328261814) (lf 7822239238048180518958) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056889) (lf 765693307761541140) (lf 1056889) (lf 1056889))) (node (node (lf 121506572181645) (lf 864783491727163416) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1135023662652096564) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 5460866824533992112136) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 801731996492890150) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 1098986069003108400) (lf 10000375941)) (node (lf 129205167055019) (lf 7895990175650529263644) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948559) (lf 1004410478170505224) (lf 16174948559) (lf 16174948559)) (node (lf 138554908754132) (lf 846751503984590856) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 13892968591) (lf 878307490923020316) (lf 8117459206319666413624) (lf 13892968591)) (node (lf 65424767508531) (lf 927833887449972776) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834291348) (lf 122610043371558) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68726792364093) (lf 9002812825677532119052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13745439023113) (lf 954870335869190202) (lf 118761350365266) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 9150449847353957941294) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1004410481660166204) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 936846588960456724) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 1135002771930857496) (lf 1564833) (lf 1564833)) (node (lf 6912860231) (lf 9298023804341949300790) (lf 6912860231) (lf 6912860231)) (node (lf 7584211051) (lf 666607514862911496) (lf 7584211051) (lf 7584211051)) (node (lf 3326259) (lf 936852087726637094) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 118761349333040) (lf 13355901063)) (node (lf 131403384971407) (lf 7084369465202851627036) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410819158163) (lf 860285394758287372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 990906276358357000) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1135014319756378152) (lf 7453367414664683094076) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8855274917277769089064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221012) (lf 105014769844266) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153060609606779068) (lf 9002857861673805905932) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107127819) (lf 963883583041880142) (lf 6107127819) (lf 6107127819)) (node (lf 11658900736126696718364) (lf 9298276001523035996206) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1990891) (lf 122608700719172) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 972880883537641492) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 1135007169977434136) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 9298239979323086733370) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 6936723444023752441864) (lf 1974385) (lf 1974385)) (node (lf 3350935) (lf 936849888971784234) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3539325) (lf 9002839868166017318962) (lf 1138699)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 105013292957716) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 6936642381429482881036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004497941) (lf 100060054863924) (lf 990910677894529084) (lf 29139004497941)) (node (lf 31339638497305) (lf 8855419032465845207080) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733439131) (lf 120959097602096) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 1098992667683880972) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 783712100156669976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 1135009369000722484) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 134155385569396) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 909808495837659156) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 1117005965339246616) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624713357) (lf 8855419045659984740416) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 801715503818473480) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 828760191729549360) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 909830483788398640) (lf 1597587)) (node (lf 1384585) (lf 7822176177757792567324) (lf 1384585) (lf 1384585)) (node (lf 131405666967751) (lf 1004384089891045384) (lf 131405666967751) (lf 131405666967751)) (node (lf 112434676557187077582389300) (lf 7453313342881852227592) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537246853) (lf 117660831105048) (lf 972880885953560632) (lf 10537246853)) (node (lf 31339638579221) (lf 783718697629237288) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 860280998456541222) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846250203) (lf 846753699786522636) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 138551552344116) (lf 972888583474593862) (lf 3691192343)) (node (lf 33539064487979) (lf 9150404811357684154414) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 1004410481391730744) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056833) (lf 846758097833033748) (lf 1056833) (lf 1056833))) (node (node (lf 8117414157133615939732) (lf 1080956277062172696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 1080983764853276724) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 6789032397843495747592) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 118758396264486) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 108858899480624) (lf 13221666949)) (node (lf 12684976269) (lf 9297942725255005323292) (lf 12684976269) (lf 12684976269)) (node (lf 47834460741651) (lf 1004418174752014344) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147495) (lf 972885280778911752) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288457225) (lf 1080971123422527516) (lf 990906279579582520) (lf 3288457225)) (node (lf 93694038668630720082395158) (lf 1080956277062271016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 1098983323579875366) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 7453313345080875483148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428896601853558792) (lf 1135014320964337722) (lf 14497218668) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 9298086850338686091310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2883676) (lf 118760075132988) (lf 2883676) (lf 2883676)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 113254932578328) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 9150666024534118629430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 7231790284410349322248) (lf 7449927727) (lf 7449927727)) (node (lf 3424567) (lf 8117459196424061763622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795335) (lf 3309941) (lf 120960775323696) (lf 1677795335)) (node (lf 1071961176664227982) (lf 8043600157037493141532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361344659) (lf 860290892316508172) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259515448) (lf 8117513223126915891208) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 878301994572759086) (lf 882808888305942588) (lf 14161207443)) (node (lf 31339772813353) (lf 7822284270745919422504) (lf 31339772813353) (lf 31339772813353)) (node (lf 16644776150) (lf 105015708942384) (lf 16644776150) (lf 16644776150)) (node (lf 1056887) (lf 882782500026875916) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 963886881576763476) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 954863182198259764) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 118760544919622) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 7748515297854340235284) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 981886979388424216) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 8043708263219759530048) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657386792662171696) (lf 972868788104249352) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3506497) (lf 9002839863767970807850) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033517067) (lf 3506559) (lf 9002857882564526833714) (lf 5033517067)) (node (lf 63225878454323) (lf 9298023790048298139676) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135043605) (lf 860288693830090772) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018073) (lf 7748299120674179547148) (lf 17249018073) (lf 17249018073))) (node (node (lf 46731190509573) (lf 105557613084724) (lf 7453376426261984362564) (lf 46731190509573)) (node (lf 66524816023593) (lf 9298239969427482083368) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 860288695843356722) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 990910674673303564) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 864776894657298456) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 981890277923356724) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 122609640243282) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 990906277163663380) (lf 3408159) (lf 3408159))) (node (node (lf 1035927981128999046) (lf 1080980466318344216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14832771213) (lf 9298276011418640646208) (lf 14832771213) (lf 14832771213)) (node (lf 16443662515) (lf 909801896485978120) (lf 16443662515) (lf 16443662515)) (node (lf 3342667) (lf 945853783786012720) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe84952525f874a497a1b3c1cf06cd46b629c91aca3730dec8dc526386b22dd2019c03324c6043295fc0cf050e482c08352bd82864aee415876990ce1da295cc0db022909761318271161e2e942e4825c8eff1dfc0d752b78b164ad62a986328f27219c3c9481d906220723dfc8670f7d4ace1158336a563057c0cd52af801a076a956c7eb10bd4aae1388263174a045c58752a9839e0e42953c76110bd4a9602c857f07954a8e05980af00414a862aa801903f94a7e38f8540a53b3cb481381791d594a661a29298a5374a6c23b84731ec14a6e7c2847f221d11961d28464a533146c9385297868a4a560a68184a22311dc88852938e2e4a2c948c81f10f6209c2a0528f8e2e146c93e928d906606143bdc7e30ef54a2e0ac8691251310f427652878aea163a942c5c50b861572941c7170a824a0632e927f905621964338864a4fb146c2a0527ba4f649f44cb82e9132549f618082ef158d49ee18182ed05fe273a93ccbeb17e210f45fb514d8aea162a88ecf91223a11d48a6526b8dde1bdc36844658c121192934d26b24d149de39186d2a4eb32746c084751ab549ce81b8f3108ea4172232c0e508c949c638f854123c60e12937c3a30b461572936c555003207fa19dc37906751e7e2cb80790a9e089c41e87d70f3d49ae93582fd05ce2b32935cae505d62ed2934c9d513420b944f8526781b6119a932c013003201b2931c01700d9498629c84da809b01340ff525f8a6e14e4230457d8afa15e4384525d84560ce2143c1d7050d496e23a8e3ea4b309ac59b5257874a036c23252558d320cea929c3a508c9494639091f50da5213e1d08573078d1e862ba81fa8e83213c3d045f38152093a15dc56b0be60aec2a781eb0e8220f219ec3790679493e1bc8699067949360af81a0a4971c3430a86bc84bf0df412f524986ee073c1c5524784b617462e885cd0ab949160ea80790451490e762813d1d0149061f6841b081948fe8c48742a47b458c91e923f16b60c045b2523f85ce0bbc5c1523da2c627244dc82e9137948ee01e810ca4731c3c35e5181873616648c09232a46f00b4917523586f217ec2ff8338a467075403f8228a46318e42fe84aea45f15841d6522d8ac2165c1cb81d500f200b4114879507591fae41287eaa45701040ed4761904a1d82914c3030c45489e3679225893618e23b1c7d70ec5488e72f8e6d08e63902910c5510aa61a928b4c57f22d1487e0808184a43b1c9436b521b8e3616f490cc82d242f214c42885e2a42b16f41ba826b015209321b3c36724271c941c852118e260e0a907c71b0a85483675082412039461e2af9186a4171eb43ac5209a3ea1c8438452078ce21a04384520580fe089a3d6c86d0f59480e01e81daa403039423442c186e60b021c3c36f070d47fe1d08053016e0f2a147c02122de0a3c16a51fd90f61e828fdc543030647e641491f790e61dca8fac6950d2615728f9c59b0ba90e4e1bb8729061a0e4a8f8c377072547be33d858aa3db053c27751eb8b7a09942f144318a7602dc21851e98d36115428251e786d21b628f2c3870a86478e3ef882f906220ba8f0c3650da5477e01b918d0041477634881590651476e1bc86a10b861c228ecc1db008200f425b41a58c12039414b41a3834606c40d251c98a9e47242d851d7854e11fc0678106a3ab17242f551d38d321c228e8c7230da1473e40b887b0ec9473635885b0a39716b42a791c9908221b441a51c78d6211f431251c58b2a16b28e1c5970b59470635985ae806b00d403751bf8b6246f63f3884590c621128dbc6b30c491e568db8794a37721042d647398e72217431251b98cb204cc16a47f78fee46de43687e4a36b0054007806ea367158c017847f075946c630386a3053146be23b80d1020d46b632c8133099d46ae0d785410efa21ec41351a9873a17bc068844c8ebf21343af51a78fee21b43a151a58cd219cc38451a3824219040a291a18cca467e3b6883110d146762518074a33710dc8ccc5c70bd5465e0da81b304be1bfc16b41178b92097a088c6970a0901d608b8011022101ce03a800d00e546562c491938cde19fc38442c98aea085c16485b380aa07fa2d7c5b30a8e16ba8c8d18d0219463e2ca85b0a31b035c06a81cc8863174c218479186fa097236dc53b0ba610d236cc6d90dda1b6a3a0c7410f211ff63fe8794a3171bac2f18879109f21ec42747ef90da1fda398c7310fdd46264368794a307165c8c14003800600042cb8226a30f1acc2d8480d8e7220323d9c7390f6546163fc88631015460e42085b0a3030f748bfc73d0f3945f62d8917b8fee1ff643688408f1321bc3c4425986fa096239ec73d0ff91e5e3c4886f0f2d45e625083b08f0f21b43c343b1873e0ec23ccc8630f3145de06d848b022945d60649173905a1d4e4298752a2e304b40988020a2df04bc095802087230ddc1c8516d8d2e0584282516b8152099c063516980b207fa1c2c36f0709459e06c8296a2cb1bd4378822d04b9458e8b1916505f60b8c4e75165a2c62ed417089f0a2c70bd416e82f313a9458676380c11c4d457e06c85ff052d45760d981bb034141e683c915d20de0a94861515d85560a748485079a0f2427415090f4a2b706d40de81a0a2b31bd4376815f0675455e477894f04d6239a477c27304ce23ba8aac2f305ea22928a9c0370229) (ReplayFast.packedGroup 6 0x146c368862d1729083e1078b8326162b041a0826d25ee1f7c3aa9303263710dc5c5806924814c660ac84eea3af142c34687110a522e840ac91d6a62f0f84281531583fa0b62107d30b0e56083a981cb8326062b02989c57503f94b8e9718140a617083c985931306d21cb2989c3632617083c3858ba515820d049858b8304de4c4696d930f8fbe4c364178544a617294410786f10e162e945608725175214742a1882d0ea621448f58b0f04761e44051827100d2031a984c14f0a2e4c1e34584eea60b0f84283530393920c6c17e9010a6030f9404752ff87c24bf60b586a30a0d4bee07c8184a5f31bfc26845e5865608843c845df8bca1b842ef52db8e3a0e12107c20f06d24b6a97bc71f07094bd690792f3a3f2061a977c54325cb20bc3d152db94a2083c56089c900ca4b9496d851b0a222e545d0807325dd4bc60558414a5df142c702824109be3674227817b022236dc0b2923aa5b72b0410792e51392019452892db00e6381a96dd2db0a7d4bb697085e2a5d717142c752db868220a441991f70fc24b6c5c1835d16ea05340c280f90a5a2e5296dc71f25b54ba62dd83b5082d4b2e96580c4a5cf1f8442b52e584da0d945c152e3a3ee1d9a970d2470a89083e1078ba90e222b041a089c90a8a20cc3f092db06c62e0a96fc76d0fbd4b761da83d0a5b70bf41c152d9829e1a2c9445247905e215212ed247018d083e5288ba9041e147412e52d790021d32107cac1139201ac5d4834117060bf442e87db0f2609b410746898b921e4212ecac1139201ac5288689175209743888541105a1d4c8f881b5018e02ac054823b17162c3c96ac5d30f211a2618d82db14a22ea428e8688a4c7031c5cdd2470bc51a269158ac1139201ac5288ba906821c442a0882b104e20a43b487cb103e47dc4268145028e069c09080cd023a03a407a80f9030e2e6c5ca92d524c612d434492d6a4c70d0430692d90d791a261a086890d7a17c419492628eef1d4c3bb52d98d1a498a96bcb950a3a1c4448c89170a422e8434591ed0d7a460403d8623107e1cda96ac43b089e2e8434584eca5a7150435f92d1909a20a2967d20f259b45cc06352cb81562e2a964c7eb0f054b1e41c8826a58b05845d052c3893a01d2960c73f104d4ace0e791f0a4f71cec3c15175a2ea483a934c1af1075497606285e1248f1d5c42b406d802a01b212ec377068247c40da87110a3a0974110835916ea053434691d6a48302ac063522f8e22484628e8540a40b11cc79051e58b92096a8ebc54306561f4e3e98832a39b03943048298a38f38242b08dfca32f003400b8114a3031af42af86be8f3f07543cf488187464902147c37b051d0aee0e982ba90ff0df4923487da536446243dc7170a8121e62af91c690e7157c8e6487186de4792437c379256521b603f91808be70dd42f9486786fa4972431d27b24d121761b7921090a70e5c91748318b324812412c72b0bd5208e0db91968fc700bc8eb428583ae0a12126c375049908960ea822484530754114422783aa089a161c373058507ae0e981ea83d3074c0f441e783a6079a127c375049d092e1ba824a87bb0e6c1ee42bf86e60afa193c371064d09461ba82508513075c144438386de0e0a1d6c3970759112e1ce844a877f0e641df4447873a111a224c39d08911e063f187808fc31f8c3f047d38fc61f4a3e1c7e30f851dbe3f1876e8eaf1f8c3ab41af906206ba3bcc8310ef1201e41888068faf20c4411475590621d523b6c8310ed9002e3eb800a8f571f5c3d5474b8fae1d2a3dbc7d70f6d1cee412873a8e9320943a4480f904a203a428c85310a1201642988048feb214c3fa456590ce159240ac86710291eee43387ba9033219c40c47f390ce1fca426c87310e120864398820902721cc40947cd90e61f3241cc87b10711cfe43d873e903f21ec40f481790f6205a400c87b10011f2e43d87ca8f7b21ec3de483f909a21723e4c84d0f911fe643187f88fab218c3ea47a990c61ea23a2c8630e891f1e43787c68f4f21bc3d3483590da20d2397c86d0e5d202643688088dd72204375483d90fa1baa41dc87f0dd520e643c86ea8acb20fc2b2454f9072153a41bc8370a9d20d641a854e8f0b20f42a747839076153a0d7c783035d1e063c281ae8efb1e040d7473f8efa06ba005c73f00151cee39d800a8e6f1cdc00547358e6a002a399c73300151cbe397800a8ee7150c41488730ee605340c288710d1a1af4413887b0f960a9c194432d86e20cb2192c37106490ca61b8832886570dc419543df87360f7a1edc39b07b511361ce844c822314dc088525586f24952933c3a524cd48ce38f8386a403166491951e98c1248028d9c397236547761b891dca2db14dc8f4411786fa045a295c52b22d9096e1be825a886b14ec21a45018a6e14021f6c3a307d910be29d842e885b14ec21644338a7610ca169c37b05a50b5e1bd82d685b30dec16c4461874a118219fc379067d0ce61bc8338866f0de419b4469874a11a2231c3a508c50f261d083c889a714e426944d18a721342267c539099d0b461bd82d085ab0dec16a5165815e45921e5c3a107950f1e1d083c687870e841e143c587420f12233c3a508cd132e29c84ca899b14e4266438d86ee0e321c7c377071d0e2e1bb838a8a1314dc28445058a6e1412281c5370a05141e29b8506a54b)) (q (ReplayFast.packedGroup 6 0x2b049a1924890df057c43789190336036401e92a2888305dc0508440a6eb0854901536f8ca21c229a4c5c10829245e30187088883049c0bb844126e22e0c38f891b26de068c9a48b0f122e2ea439186d724064dce2c191f4a6e3073c9b25349824e090c1108437171602ac99793490f454dbe2208437171602ac0bb850b0a662ea43888543105a1d4c063806713914d963958390a65f17041265303839e4932220c441174a1c6c981444181222e9438d936502ee049c48d84411706245c5d485330346456c01e9203265e4d5e9878386a6431bc412f4917824e245c8ad891916ea0d1c999491982be4d5a48bc1270a1649c4121834704562dd2220c091174a4d940bb8127039e49241b3839117521bc499d92c516ea483c4138829109a11040d1915b04be110e10892028883207c3e58ba90d1a0dc4048871b02de049c48c89170a5214bc1fd824317422e5431c822102b213b427791d7065a110c220807b26421ae42399034a643169c2d486b3264240dc3a1936d805a025a9b2d365161d4dae2d08238a6d31a8419e5365974a05dc0509364a6cf02449b2c71b024e4d8c2a252c5824e142c28792c503414d8e41391fd242a4d861108242a4bb02a42de925ca6bf0d4c3898384a6bb48bc2dfc34d0b7d4d4e351833ca55702a413380c482ef29440bb935325561d4c416922f17521c8c9acd35b0a7d4c6e3888542a5572b04093931b04da2e0c1bb872b072206d494392aaa6a72e9452881770e362b0413881271392019403987c71bf605fc0bc8e051c0e4b0c6db533b84561bb4378833d037a21da998c82d10a247aa0bbc17717061c7c093933917524d4c21b8723171602ac9ad85431056209c416933b102a20043a98b750d321b4c36b860d0a5a2e549ae9271018a031c0bc848326b20f34998535d824e099c9ac8b0ea6b7049c28585110dae1a5c5d0533b868a053499c8ba90e46049c48d882b104e20a441987f3103e47dc3f092f70b0647d436b850b030e0614060933aa6a7049c5d2827326a60d145ba9359161e02a490d920f02fe14440628ba10e9a05ac8fe924f044248529acc6990456493c12181bd07fe21dc37886d6a6a74c9c5d253398e3e246448b83530a3a0c249388543174a099c2df8b0f16ea17241159311842a096a0bbc12713924c445d48725071a0b6c1858b6506e6047c99c8ba5086e2e2c03380ab028a1d943b587690e7e1d4c41580c302ee14fa99ccb65023e1c6c99f5311a62227240da81b1024e1474388854310561da49a98ba50e560e3403382db06164ce40a25353904e1f2c8fe812726a64d641a68b7524364d5c587521b84d6486a9acc51d024e409c1358b0f26a22dd49abc22b26ab21dc37c833ca6a314740a692f501224d429a9c12707fe4d441a68b75048608ac1109215161d4d46093824304424854587822b16ea053499bc68d06554c46093839107161c2c9a147d78fae13b2107c7f51059049e99b81271706099c58793110b922e0c38f820f0682246c2a288330fc20e0c16d923d03da4d3c12d86570ca608bc2ae534f83da0b5c9a6c1c3022d4cde0939336a697206425e534993921d549a3c067018d179605181a90bc94c160b09304a68b4b842f05311974a1c6c1a08127170609cc988412786c6049a9a1c9c905b60c2c5b29341823e4cfe033933d8a8a4aec0a2409f813e042c0ce5339823e2d92994c7690ea14c0e4e487c780ce03243add1730a890af68fe874c824f0af4994872306c22dd41b28b8314a2083c48d933904ce2c3c2e4858323ea049c2889303174215741f3822f0b49049e1338b0f06fa1c7c528814d06de0af410782030682246448b85431056209c41488330fe6207c8fb87e1030a061c1c1802b012602f406087810272033499d86d1267a11ac08287590eb61cbc3e38127060d4cf631a85f90e1249846c2533b8a4e14b45d08b9507a61a4423a84eca6730af41b2933797064cd638f834126674c3c97b5331882e1704587532f85b648f40f6825904be08b437f932da2de0b5a995c0ad082d4ca61a08ba5057a0d945c1932784e64b6c3ef882f0e3a151298fc6a30a1119160a58184857b0af45d28a5117521474322836b17061c4410783410a8649c441982670fc22c3c42e85c904564c7c12d5325876a4c8e32381290979191628e87110682246448b835916ea150c2dfc68d029a0dc428e8711104e20a43e591f7109a0cac1948185030e1afc35e918100f2165c2f880cf0b5a21048c487ad106a089c14386450b7e20e215eca511752147415e834106122e0a98fc1ed24790c261399270857b0d645ba82bd0d1a05341b8837f0a3a1c4410782030682246448b92f5241e024c04a8827105220cc3e591f7109a07641958329030a1afc91c91810b2e17c40679321263e1f143f288592366188c23580f906120ec485342bd8d1a05341b8837f0a3a1c4410782030682246448b8543104e20a441987cb23ee21341958329030a061c35f9239230201e42cb82770be200ac067931f26421f143f288592366188c07c8309264602f42ec873f1072046415e863b05aa2d92991d01707f6402a990c7ad106a0a1c32285b910714c7e48c8917061627245b280f9023e188c3c08859014e1cba978c5bb25e14c7634e816305220cfa43bc22b0f211dfe8fb877e8ef71dec43b530b82b21a4419553038a16) (q (ReplayFast.packedGroup 6 0xbcc1c153df86f2057c0e653dd82be0cf29edc72b23354f660b083e70a0d4e0e033938282b714bc04f815b00414f5e2e980b708654c060589300a71304a49c453198d224c62301c0d90c060a629eac5330dad4f4e2ff8634a7a3053c28a921ea79f0fb420553cd815648bc9e5d17301894e1e0af9386a79308ac19e4737816607d412f427f84fe09f439b880d08994f1e3ad80c6a78b113c26753c382421df696085448eeb05341b88775030202f4060877d0ed204fa3bac7750ee21da439f80bf027d4ed69da816505254f0602281eaa723174c9c853bf83860b629dec06702894ed60d293b505294eee0c281a7027d4ee607b81848bc309ac2f053b784d628f29acd35903094ed63038504a74314649d053b382560b429d8c415275f2014416524d81420d7c926415b82b604240ce53ad8142066a9d5c27923b94ea613c8328a74f14649cf46eb82521baa9d2c0d905254e8e09984d0a74348e4968920ea73f15049ced2d10d791bae1b8864704f20b043e186eaa73702ac0548b3ca07f38241e6903ea6fb200440b937d082d4b4e38892d2a0fb09e483e539984be07bc0fa8318a72f4a8c12f5371a6e2113c37b8504a7270e941d18502a72302dc12f538f828a4e2e0d680c6a713191c1605371889e140c26783e922e12e6e08f8b9aa697005c0864803a696200a147c28f0ab94d9e11d8ba4a5af4b5c0634bd18d1a1a2c5e84777818e1ddc0c25339861647c437786f126714d6e29092fea6b31de43e85351a652030a3b9c51d0ee54d0e1168790a6770dc43e5873f0652046413b82d4a5df07b412d82590dfe4bba99cc1ed04be4bbe0e182d6a5ab15fc02c83c8a58b0d6499d4ba984562e9605b92d497431d2c3f646458e761e72078c0f10c892e6e170933e972b1fe439a4b8b84761e425c1c6fd0dad2dd687c8f5708fe436a2bdc57b07912c3e07c934324f92b0625583b094a3036408949c98aae18d248dc231271521be10f807290432084414452b80ca031a218c7790fbd05de05580c4824f10c45c189c90a5602840bb8273174a099c5878b65175209b45608127123621bc5ba83471d9a030410f8e308a5702840bb812720422e0c48d8a51161e21bc5ba8347175205dc67681270a6641440d1840d0db212ac5ca86350a1a17f42958ba094a32e0c38f81771d4e049c0549367174a294439185eb048616d437c82210dae093428592ee94a305dc09390211752414c35b86b320a241542978638939310c45c18a51139209cc1368267174a2b04587817716ca4ce45d44b658e4647524e4ca5108622e0c0bb812720420d4c1a28ba916ea27240488b65161e08ac92781bd0f2216d42e485d3174a2e2c38e80ab17360312955c8550bc52d9652884311706049c0bb902106a62ea41a28b75139202449558753105a049c0bb9021068a2dd41a98ba90e3e150c285851b0a2205f45ca8ba11e4e05ac08884970db12726093817720422944753817f02f24144793852d007a04540b180d924a910c62188127039e4dc45d2836724920b6c9a8827104d62b04587830b26762d944e48b7506e6047c0508ba9024e4b14907882b104e1da440f935902ee3bcc5d4868d0a5214bc5d08b950c7205642768ef708ee050a9acc0bd01821cfc09f814901d2066a9a8c1cf06ce02845d492c502ee41445d48127204214bc31c90550d66414a218ca510862049c5d2872b072227240dc81b1071a05dc9ac882b104e1efc9a8935b23aa2c3a9adc80105b61cac1bb812706ea02a41318ac106162d9408f873f029e05345d08b750d460cec13b81a50582142431d86e907aa1c2420a85c717154d46093872b13924d644168753071a4d44048806701914d66917935917514d46093817720423a9c0bc8f2725970874901443194a210c41388ac126b602449658127271e2c3c99d8b7502ee483c9c89350a6774cec1158391036206d49aa53538df221da9a8d20f104e05dc09390f125ea4d440a4814f029a4d4c5d0535ba596049c9c78b0f04e22b049c48b7502ee483c9ad9391904e4e4c40f80ab27222e2a9c4d33b27124e560da8390a727049c1b8814d069a1cfc5d4872513920e3408f830b16c94e2699d822b071a084412c535b824e483c413827115824e3c58781771d9a43c40608e3126a24e2410d81b507154d463e591fd044208ac5ba814d26a20cac5d486910a4e2e82218ca51271e2c3c9c9938f161e10c4965c51d26b510c60488177241e414441683f90ea610c49655393824e05dc8108a511d4e05fc0bc920f20a23c9c4138801103e4e445c585bb015610541ea8407094e01d29c8c4310ba602dc1ea83e110ee2e845ba869123d94e3e0938177015209ac9c78091018a1d4c416920f245e4d6e5d4872526b54e3e13590211d4e4d8c0bf920ea71b209c2a2538b851600829a9d35316e94e261098258a70f08ac9275385823a046c14387b30e6d4cde0a6933682bb056c0ae8020a66f0d3499b5383823e05129c0d2190a854dfe0b081a0a6fb1ba425e537b83ba0b5a9bcc06924c54dde2a29343a576051a8ebc6ef0dee1b5a220c74b109505de2208177024e4d0c9b88b8304da099c56091d7161d21be48c81b510dd475e093891b0142090c110822b23ae2ea4391853326e61b5a8ebcb75024e4dc45c1834723ae456c10a8116a68711040bb8127174a09cc38d82711706) (ReplayFast.packedGroup 6 0x35541128d3d189a187c1208c6318a63154123891c8c3f51d4a3b8c6b06f60de414a855706fa0a4c00d82391a7a31342f680cb1aaa32ac37e86f50da6187c6668cd119ae332a30fc2ad044a165c30f86b31a6a24741238ce2923b11fc01782ad06f60df41bb8b0318e22c1a30fc22503a60dec1be837716222e145b3891d03c20ba441a88590c3d313611286fd0dea0df46268c7504821b4c6418c770556365269ed41b28ea34f410e8c7e9a7b0de41bd8293052a155c1be801b0472032ca0d8c6b28ee355465582250dfa1bd469e8c63199a09043698d3528e2339a6cac6b3048e2c4269ec2250dfa1bd41be941d04821b4c6ca8cef1a7a3344a38c247055e1acc588541d843a316a6cac6fd0dea1b4c66b821d1a31335e23f802f06f20ddc15786b3236e2ddc5c2885f068a5072635d4771b2a51d464b8c6b28fe34b4156822506f20dec1be8377052a155ca38824119ae3514a3e8cf8a8ff0874a0d547d848e35661c08b069aab35642b1855f1aa935661bc837b1ab215842d58d94a8f70eb48de85aca8f31fac8d9547786f20dec2d551b788ee17bc8db4d5984ee3562a3ac37906f64e92a39c24704e951c61bc837d010951be2398622a8db11d41d6546b8b2e21caa34c07b09ca0f7aa33c07b07b95196135827313550896112837b06fa08543d05463893e0ec2a30c4ab0225517e33c8588a8bb126c270545b8332043aa2cc12127ca515e8cf8142a8ab09cc1358b2ea8a720fc3115423a8462ac2a28c5570c6551360068017022535661bc837b1ab216ac6834085810a08e2a22c37906fa510e2d1808d0471207640e883aa83b1d8408352458b320f723e0d30d0f8148a62bf8059040145e603f859907bd32fe03d8096997b1fac1d64cb5801e08e2657c5fd0c6132ae1bc837b01ca182414d4ca7807e45e2650c8450b61327e02083b098e30ba41738c2098a317c40678c51050e1ed43d6876110b248a40824c5185d60bb4610c105254e188a112c2250046507410f8c210052009c6578c7122f232d2112cca1044a31c46288cab193e507410e821f194e30841bb8381197304f44de4c5184823144650941d0182087c6104ca39702099c5864c9f86f20dec15782a3197e328c2d5c5ff0529089665e8cb9044a32fc1bd8379274a328c37e86f506ee16ac65586d3054a1acc5c28a5315830d145bb45ab844a32fc2af8cb906f60de49d28ca301d250741bb834106d61a9c5608241193e328462885970b6221243a4942b018230842d5821b0542329a2d5c6a70abe165c2d88847107e17c42d583210c4a4a3c30f45ab8b2e0de41be837716d22c149228269231221042d54cb9997a0dec1bc93a5194608945608c9f02de32fc2cb9443048206646288cb900f221cc2208096a88732fc37e83790dea32ac36982a50d660c7c5bb4ac1997e507437e86f506ee08ec6508cbd0da632ac15286b3170a0e0410e8ca6844b0de41be8ac1044a01d40b79445193e08f4628809700ee01eca21544582de50ac0508c50a85701e404b4225997a2b0423584ab195e158442987e50fce46244228225048208ec6288c9f00f2165ca154cb3895201d2560ccbd15821d2c425874323120896655837b06f24e946518377288a314411e8ca1193e0c7c2cb9201044a32cca26945119721adc5e582690b5d5146254944f832e01d2a26c6fd0dea0fe436b544599560dec1bc93a51946511465c9449193e12a403a8533007a0de41be86370aae08e4a25c01b0225512618f94478b2e4912a22c0910dfa0de437a81b7037e0dec285817f0d6e068436b8a6514e209e45294ac18e96212c01e837906ee08ec65e8c9f0b2e51141b586a7158216c2a22ccbd0e961fb41b494450c7211ac2558853195d2b062b08ac1195d511633c8cb4a88732cc2d18238a88300fc5605153832e454aa1fc19b02f250f65228a43068e294aa1dc2e916d150e625f9256a86f12fca1ac573079150ce2fb80d3089550c624b942f81b6044aa16c9c50a1e272aa15c37906ee16c404b94278d4e05bc1b5541f807e0ec2a0ed42706f60df41bb941f16b62ac4a0e8b02a84f0dec1bb8313284d50a62f88622a84f507c1bb9423194d50962fe9266a847508c17282eb1379508e4c882e7156950861bd83770625507ea0d8ca306f60ddc9018c71053e0c4c653541d84c23282a0dc37906f60a4ca0cc01103b517862de85e0a82f0d4442e541586e21a3441c53ad836a06f49d6445d8aa60f1c22e84d2922f181c48b54138d1a1afa9a1c02125464d0aa08c79104be08bc0f8855ca76316f413585e2a73b1cbc3ac8104a69302b49a4481b8a1e1a2c388922f06aa4e72044c0890102101a40bc0ab27621512402c0ab1036205c4028827082e1b842a2540f82d61a8c282540d8e4218bc342540b8e224e7aa04c06726ed501e0a694058d1a0ca2927c361249d500e32b82d8a8031c449ffc50f0a854ff638f8544a7f7209c416873f0ea605c406153f986c60e429fbc31127e520f628e81868f9b1f3441e53f58a3a2bc2360d2d10d814fce39491f0a7e320ac416886510a2199437485dc8f871f0c41951df810a477a9f7c14f0a224bcc2a040e385de038a161c2ef023e190c16153ed82fa05fc74053eba7ca4c3443453e98266134a9f3c50f13194f96320866081c7047c9f140df81c6037c0e653e38e2e4cf29f0c3510e26)))) (q (q (ReplayFast.packedGroup 6 0x565e28e922f23f20622acac7110ee5553eac180592a9d564e2848534ab2314bc205558f89c2137c24284d2ab1b2bf417d8abeab17562c0938b6305de271aac5d58b05f60b8c4e9558b977e0b845064c5388fe0ad42f88c52ab13048499e5587a39a0b62ac2c5270da1560e02c81fca343190c8d09382ab030e0c65e8664a9bf1854a6f44c780ae131c1e4557f8a7e20ac3b4814301ee2a64530957d8c86047c38b8545105655ee3b487bf10ca54d40a182a70cc155e638686150cc155de13b82b0aaeb1c34934c643023e49a2ab9c7170a8955c6123879eaadf0b64189420f841e1512ab6c7172abd1ea63d487e6aad703dcab4d2bd0a89559e07e8142aacb4a7c8f19540aac71c7c9879540aac338a40608ec8aabf531c2a2555d83da0b5aaadc67d09c155663218664809f013c42745dd905a21442ee55578602271aaaacbfb17020bec4f75553989a041aaa8c04f078d553e2e9951caa9b00b4a4d554b820e001c04b5549819e5402628c2ad18a150462e89410a73302cc9cc525d84d64972440c59b110154162869504a99b1584a664ca188e2328230ec55f0c3953862b094e0a8db00bca3654978e1a525a8dbc55f236d4e9e38893a68ee70d2c3b955078a22541a635c47118d5474e1bc91d2aa8f00b41d655458ac2463a48cc35f1231027e297809ea5b3145496c55438e5647c2a8cc12f2a314fa632c93e8a80f0d34a035439891650e29c3c361270d4f6629493d8a60b14a49825237872e48da418c1d51061550638f8382a84b125ca12553f80264a12a9ec0790b2e089aa2dc03d28b554ee8c68114aa730f94058842ea74719649d155378ade15c438453f9839e4fe2a96c5252a5954d632182c0aa670d7ca98c22b293d54be2a193af082d54b6227952b82c21412a94c06b05d60512a93c6ff0df2182c94255258aaa1622a90c69b2a41548e0dd81b3033954860b0845b0a52141222ec017025a1172a8fc59b07d954762bb83c6aa37014c0e6551983e60b5a209c0ab0825545e82795159caa03047785513922e0a629f4d3e902661224268489f913e1572a88d5112a262dec07b89e8aa27040407c89bcaa2325fc52280fd14e9485e2dd92168b97172c2ae53cb84d602a49e5920eaa1f02ac2dd84168f0752242ca840f0f0616b2a86c6f10df21b42a85c1cf071d54262dd9380aa0f053c0c35505a516208429f55038e2e4f92a80c5f1050d31ae0688c6aa9ff17f423454fd84e2031aa7dc5ff0c6552d624f94b4a9f308440ed54f78e2e4fbaa48c4e5292251a2927c22b249d53d62388d7aa9e711ac64f4ca1855e3282a78c67d29a953be06c8114a9db11dc3114ca182fa1ad465054eb83aa091c41854e9833201d2a73c0a100e9539609082f325bf050c96f8382a9c7123c92f461d8d621872a70c02d072e165c0ea8837106a47243a287e52856147c91b51bd872e11e4a3591bd246d537e30c8c10a9bb036408654db894e0ec2a6ccbc729af09ac5914ba1875a2e8404b54b98fde5222a52c1990a6e12a4a5c4871892252923fdc71f10e11e0e2eb8438888b00441d843bb888a0eec397473d81564f1a004c4e5073651a43fd873d101a1e0c004844ca54b14e429d8cb7254a3582a6ac53909bd534e23694b51aa153462ff94cf81b20a62a66c6b7231d532e10d8072a54f50ac5d08852a35f1adc2cb85610b6132862f792a7235d216e2cb8ca110b553261c8831aa98f49fc33254c58a5e044aa61d2bd0a8153062ca880b101a1fe43f483df0002214a1edc59509ca0f6a39cc7390fd15206a4087eca97f14dc5468511181952f629b853b297702342d183eca9731b3c29a54b78bfe0a62a5ac53909b152ce0dc81c101420682a57c537295d52c629c853723d14a9e9538624a7cf4f9c288851d141552be4fe851113054cbe056932ea95b0b5c14a53818e364e02a55c7450e69485e90b87dca953036c23454a58a7214dca5254a781b248ea92fc5fd24bd529606d8462a3d30e948f454a3951a52862878a88a93f1a8c0b5833ca93b0d4c1a689d8a9371654a3dc56128f5526693f8540a92f1464309887b24fe19829f3d3e7130d474e39191d2a92b012c0f454938d06163a162c575058952462a6844c8beb17d42fb83288f6b203c3da548f8d2e1402a46c1610a11522e270864d09b1522603d94878b2a0f728dbc2af236e05e442f8761235d0b1616281fea90b1a6436947338f121ccaa41c81129031d8c082547f8cb24fa28bec07b0b2a45f41ee547d8462059c19b547982fa0aa45264d3d86f20ddc0cc8d3ca8e30ad462d541d848e33ca913ccbd0cc1482e33e92269ab317f433c86349aab0ad46964d3181a634c269ec6cf06d531d62b98c749a6317dc2264cd9800e0a2266bc5970b61334633e8634999719f431c4cbd8fc221aa5e9cbd30a2229c20f0c22503a61bf437a837b06fa183435986d3162247240f08b66993720fc4234c7588320f0a638c1070ebe1fa41d6407d997a217a024c1d300fa01240054c6d86f20dec1bb8b5916b60d145204c6b89ca1132629c0cf005e041490582868a97152c1434c4d8e5e1d6248ed479109216c22f6c22506f20dec1be947528ee0a4c14a941b0036155c11c85ed193631b466c82411a8e33ec123861f043a34c230fc37d06ee0aa46ac45ed86f20dec14982950aae0df400d82390bda032c635947728ea) (ReplayFast.packedGroup 6 0xbccb7e8a0cae07005400681f322de016ab80c2a320ed5bfe5fe8a7b069a2f1a835d0a51e7a0a9c83556fd93e209a44da56fb937a25fc1aa89f2adf31864b0e8a02adef0c0417a89c704d22692b7ac0592a395bce37c86f10c5a1b4ab78ca7f0a222fe2b77d23d22aa0a3ea8c828e8ccf590c3335155adde4554093830111255bbe480895105f62262b76c90112a218544a956eb86860d3c1a88a70add3137cb1cc6ff09a658e41d29284acf359e418b56b78bfe5adab73c10d09695b96518932b14e55b8e5bc932b160d5b8626f86ff2dbf58e494256dd8df21bc429186d6adb7090c19d8238adb30ed45ae56d788620602b6acb1126562e32041c08312a55b4e515835316215b46b688a4f068a2dcab68c34f068629b2b66d6cd04d25b3a323cbf317c6191c5da56cf869e0d4451f56cd869e0d4454d56bd8e0e1be438286f12d795b2e19f836aad931be4378927709361b5a9c6c3b5082e20049c64083916e597c4804081810602040e656c7801a003c05c432f81c20cbc14956c580a60f1ab61c01105255b0613c9388ad7f117c28256bd8afa0802b5dc5fd0c655ae625680db02195adeb2084b2ad6b2a74b068a62ad6704ccb2082d8ad630bec55a552789361214a9356af8a421402b56c0f90a3e1c44acc56ab91564a12b3ed67d0ec95aa628d92bcad4f03dc38686152ced1ee63dc82b0ad4b14440a791aaad471484a0756a185f6197ab4fc2ef160557a628e95e910795a7641481a723ee060ab25c1210c820becb25569b81ee03f452d569981f22ae2b4bc14d2b961f4c192569586ce2222b1cd63909a5574608f95d0ad2717f431684e12c895a46530957d149d5a3e37c86f10da511562928454ad1b0bbcb33557b823e190cabd568b8a365662b44c7112d055a1e37f9519237204cca8e964109a5530e38894c2ad070ed4b418544ad0b15bc2c6561f8a3603e4033853f2c9e20a40d3961ead074ebc9955681869e0e0aadec2f52b7959fe07b8126acfb053c39f567b8aa6155c2ea567984220b623bdc77b249559de08f864328ad59d69f08126ace7053439f567185aa0b4c09781fcacdf18b4b1a566d8e2203dc28e9598ac7358e4268522786024f8430a9226accf55cc93f9666acd71c5cb31566986921dd2b33c7172ab159960d88390acc703dca0456198a3e5862b30c07509c23d22b2fc70d0cbd597637c86f127a9487e0a68349243d530e07e851929851db608f871501ee1db40a1565b806e0432b2cc52f0345595e93f86628cbf0d5432f55998a8220ac414876923ee56640a1465f8a3a185432f56558ade162a9acd407069a05349ac45cf8ade16222e5c5cf0b95594e27091acaca3136434244bd824202ac1da8805082e12f440086df2719593e28d80f90a7e4aee95d8140ac9b3d847b583cd1b914b7e17992de88ab1154a95564b81fa1864a2b55c785ba571aab5c11f05c255aab24c2f3024d591e0f6830f2b694b7e07b834f25bd591626784cb02620f1ab21c3a50742132ab20c3a50c12157299cc30b267207b4411563f900e4ba2b1ec05705b158ee348815909d958e622884e08ccf45c426846638cce1b7c33156378d9e18e2b1ac52d2a1958ce30986bcac631274a2d562f81720732b16c6150e2e197ab15c6190c2a2bc232fc53d105620a4432884d0cbd4bce979853eabb31344aec84ca94cb2a74532957d14a558a628481bb09a5589e07e8a1eaa53047ca94562596ae2c44abe8b20ac4703f407c8a2aac43047c95e561fa3ee0612056c0ad0c8f04a4323561d8c2618544e0561b8d16053cb0cc6bd2c2f1dec0c256158c36049ab09c6150c262ae2b08c68d064d200e18095628c8f0ed43238802ac1f1efc160560989be5824270560d823e582e388933cac13113ca3f5607a92e184c37193a6831303e40c456058e2e5022b01c067239d52aea558096a8af515c33056018c865052af7c0f72bdd57fe00d8017017157f60d381832bf747e429f52bda57a14faafcc51b05f61c5cafa95f781822c3aafac0f705f61c5caea9568abe704cc16c55f181ee0d54917851d105620a43b491f72b320502af7c3552b2d1bae34687110dd51b0628e922f06aa1b02af6d5ef2bda293aaf7c0f701f22e4aaf6c0fd151557ae2a2882923ee03dcab49377034e03040c0528da51a150aaf4d1f90a81579e38b8afcabcb290407c8b5eabc7038c5b155d78e36575aaf0c11f0e2a05143b6c76d10d25562aefc7110a321502401c803082d577621e84baa39f0484ae791cf0289576e28e83532ac957660968466abaf047c99e55cf8242573aaeac1a723f5574e08f9534aba309dca9a47c18e2e1f02ae7c3b52b9b190425e55cb8e361512ae4c11f0285571e1a795628f831f0416155c58c860bbc33245dd8e3617742a2519fa33e0512ae1c71b2679570635b86b321a156fe270844f09bd56f61a79564ab7712e426f55b9848e52543cb8830ab6f05ac0b18466ab6b04cc16b55b3a31254f2ad8c769270556be1b38638ab5b0f3477355ab8e2e56a2891ce5922160f3489155a98a8a569e8b980c2a92b15b4a4a55a5a14e38841e690b29fdf3fa47f783cd1bd9568e1a9885cab43037c23351299cce445c1e69128ab3f03dc09f559d8d06164232fd24b0dc6197aacdc3b309a14a3e080928ea77714749179597105620a4060876923ee4eeaaccc1a70309)) (q (ReplayFast.packedGroup 6 0x2a4a913ca2b147e0becb16850b0a1e141451c4a99a76e2a625eacbd5244e4d4417d87172bd54d465d38b731222244c97dc5bf0f99489e135922705f61c54af552279622489c5824bd5824e03dc97d8bd526b2306a97dc26b0e362ca43b98b56a44f501c3e987cca4235194908925919465d4407b82fb2c094846908946524b2328c1338a3b069e1c6417d95eaa42351949088ca304e65d4407b92590e2a0bec9bb80c12e894846a32925919464844bbd970d244e5604ba8522784ce560451d5211a8ca496465182732e5a5c44ba84bbf8a3e4bea3e6c70d24211db62da93510682489c1ac8365177e1db4b93973706e6190cb36898913c2283c13c868d0e1a1f32b36c7152e3d1db63b6966d16c62984ac08bc0acdb09ac5168b031642560617d966c8edb1db4ac095fd85de55f2afcc0f7023e0bbcb345581823e0dcc5278b0d16e62e9c054814d0e1a55fe28e91aa8edb0bbc135876d2afa28aa3b6c2ef0eda57e25dfca0d2afe5bd45df557f824e55fc1358a9917aa306c07b827926b35ca49ac557f823e0b845948a3d2ad703dcb3447cd8f9a501a913d35106824964a3296c91946489c1b0811f05de55acba880f702861d943de95d304f25362913cca328ca4964b6493510682489cab5972ca44f1c3432182ef244e5a9cba8556b8c860bbcac053518de24d4416d838d24794d469a8973926a255fcab555f9aae6209cbb28b63149e2c345b98373023e02a4b39557faae620ac3b486f92afe55f4afc826b2d2203dcb2f814702862f04060974b0a1657f2abfd573105621943df88270de20e440d887170df25d945b18a4f161a0dcc321811f01c6574c05486612ad2030413b873f0c1a0cec0b991e12df955ae9a896c92afa328a9a8c6f90de249645068127071a0b6c9a880c12ad65e0c5df974b023e142cabf5785843a0e32bc1d56b153257c460d578186920d2c53f577f936e099c4f9541796f2580c5be4b1984ce1c649f28b190cc132f630a870d05ea505c65e93e4aefb019c0a35455a8aa5de6bbc8beaaef75cb41338b54aef3099c5a1571d81ee5c72bbbc905120616fc5b5577596ce4e0c4e5577393e60bec5c2576dadd25db2b00cb5b2c022da2bb8ca2b11b623649ae8b04aedf143c53c576d84ce558cb678a2b2bb62c42bb5cb39160e0d2c591576984ce558cbb4941706862caabb4cb05068e2c42bb3c71714622ce432f8b06abf355f438b8a2d2bf2197c58b975b2c495d96ab9882b10ca1c5c135955916055d8e1a58bc6ae8b1c5c37c86f12bd65d8cafa56c9ad9209ccba257638a165d861a086d6ae47099cab1834316514d4609386f12e460d941c6830b00ce55ac5a99351177d5c8e093972318362a64bafc7112cc55a7629f969d25795d7653e826714795d6e1b2852d2439569ead38542aeb32d5c1338bfeaeaf2ffcb068bb4ad7b1bc410e96bd04820e32b8fc26b12ee26a43b989b6adfb1c5cb8f8ba716e65bf4527571f84d628ac582971f16215c9e4d2826b138d5c8e1358a3d2bde2d5ab7ac26b163d176e2ed8772aabf1c5c320955eadd30c0413382f5134903960728466ad7b087437f96bd2a3216d42e785e70b8e5ba401884df2dea42f4b91975505f65c9abaacb0716fa2de438b9682ae470c04b91538d8e2e4e32ba6c2fb2e7d44968869125079a396ab64d74d17655af612096bd0b9e179c91e821d217a5b2427056bd8b9e179c91e821d217a5af410f8241047a3eb4710909d1fae091c03389a5136e0d444d5575390721aa432e575194f65d3e1358a30ae5b2ff41358b38ae3f1474b8f56f5ae5a5cea018c03100dd5ba62b785c30b8e5a1ab5ec5c72dea5af4b74574d84d62c529a8d38301524d42ba5c3652439571e1338127147a571c58f571784ce5c5c4bb8353136d5d264a8826711e12c663218b18ae8f2264133888caad709ac51e956b163d5d161338b1cae870f0402d4ca399465d06139826b160d5cfe38b8067267e06b4ad451e18df21bc48f0556b8e3655aab9ec3cd22552d265a4826b04ce2fc25a4cb3104e62d22b9dc9f104ce26d292cd25917f6099c5a9525984e64962b9cc7170a8a20ac43295592e6f274c13589a6941b283413589b4a8cb51944f7826713655cae290846909653a668e694d1095d3a3e74780c11be2091c6ef4e8f9d1e091c74c56db84861be4b85972b2db55cd618b86ff2e1645bc1469678abcb5a6caf257338b9e179c26f972cae6347c4b97c1b305ad5c1e72a970721795cb60338e54ae570a4401057299836147454c57278e2e5c8c4f3972713555c8e38b82f52e455c9eb4189eaad135a2417d8301170a2de45838b7d0e1a5a0ab44c12705e62f8c59b8bf32d122ffab92c1a1093a066ab14c6f90dfe58a2b91c9c3137e5a0c4d2572192fe0ba44bd571f829a4bcab8ec27926b15c6e118808e8427086c10956fb92fe27ccb7d86150a3a1974371940aae33022cb85421384260b5a963c717166a2f1c5fe8bf10a8a0dd43468641258d083e10783d0ae2f1c641c1570f85b65bbab86d70f2d9a5c32b8ad6d117022f1c1a48a7aab031c64ac056fd829a57a2b7bc02908ea526aaaad5552dee5bf2b5ec0552d795c4e22984ceae230becb2f570f949e2e041a98ba6ae1b2ff41aa8a7aae17167411c570981ee053c0a68b70a243395488483cd22415c1e09e8f7cae0b15dc1e156fd824e) (q (ReplayFast.packedGroup 6 0xd243ba814d028e1b7408c811f0eca2ed43e5933b065209dcb3c46478426171c9cd9749010617142e186f90b6a1bfc1b0828f24ee571c32396930ab9240e4bf826712ed1eee4d6826713cd1dce4ec826713510a3e10985c50b865af437f8243097a0764118828e897b084c2e285c32d7a090c0ec82312e6a1572158cec10182388210dcb3d04ce2f8a041c08304260ac425e821b0e221bc42e385d70df216d437f8773130225e430a8545102e1eec41483d505b60b8c426838d23e225ec1a08359036206cc4be82d50d1a473435e850927cd1eee37889790c2a02ac38885b50a8a20ac41388651002540cabc8417130a190c1d9897b061651fc1c68a6323711dce38886f10df216d437f922f1056209c3dd8801120618541aa877310362414055841507aa597c16d82e3071a47c41ac81b10366277c4e682d5239a1422482c6f90de2276c4fa835902d60e3419d82db2aed240e917882b0f7e147438886f10df216d437f89bf111e22442df80ab2a5e26ec1d98359071a0e4416d830b036206cc4dc833b04ee06949c484d31385086e38886f10426171c2e196bd0b6a049c452939b131627dc3b9851d13c654bc1ac83b3071a0e441088243036206cc0da823103b2086c942805b2db512f637882130b8e1be42da86ff139628444fc87170a8a205c481882707aa0b6c17187cb071a47c425e89d692071c5c37886f90b6a1bfc2a28817104e0f543e5966713ae0c2c1c691f1097b0d041ac81b10366279416a8277239a47742848a0a8563020c25e8a650e2e1bc410985c70df216d437f95731056209c3dd88651002240c48282fb0c2a55f49f282b10156205c20b83d50766292c185838d23e20d041ac81b1036658b416a850b0a1e4734283947f151d292e2da9573104e200420b83b30e2e20ac43282fb0c2a4f9452e8a4b068258b4b03850f14b62d3452f4a4b8df21bc437f8391036206cc26981a5067629541a5962d0a16143c2838a5e856318549f286f114b22a0418591b9071a09dc1a082b0920b55cc41388010e2e16d45158a470152105c1d98a4b14820bbc4824a4b8de216d437f830b071a47c41ac81b314860b54a0a91cd0c8251fc5254905aae620ac43287172ab22902481c7172d4255cc41388010f961c5c37882130b8e175c37c85b50dfe240c16d82ef071a47c41ac81b103665dc41ba80a92eee205c20b83d507360ecc48282d504ee4734a03947f0a122dbc5b8814f2785241647a85bf16b1240eab9882710021f2c38b86f10426175c37c85b50dfe240c0558817082e0f541d9890506160e348f8834106b206c40d993bb2ee20b541ba8277239a501ca3f850916de5c249e149058e2e1bfc48288f900ce473c99f8b6114e30464b6f4905ab6220aa481c82b0f7e1bc42e385d70df2240c48285bf16d60d641c68391061606c45ae95d10675299625e87170de2020c10985c70df216d437f95731506209c5428a530f96205c17d83d514ca0c2c1c691f106820d640d881b314e20b5413b91cd23ba142454b4a83897a1c5c041821315060bec548c0f726ee0304b9f4a83aae6209c40087170de2171c2da86ff2daa2e3458883b301560dd454182db05de0e348f88b6706b206cc5bb82d5029a47349e1947f17392a0e2e38b8d2ae620ac3b487170de21bfcbba8067239e4cfc1858b9d02320e348dc84d314c70d648e644bd8de2020c10985c70df216d437f8127097a1c443b68a3d1506151440b8a91104e0f5416d82e10f960e348f88a6306820d640d881b314de0b5413b91cd23ba142454a4a918b8e049c3b68a830e2216d42a2882710024cac1d988c10b8e2a0c2da8067267e5a0cb5a811926a22a4225ec5c727361bc409386ff298a0b6c170838d23e22f0c1ac81b32a320b548e685c7180a16d4a8e947f097a305aa62c127153a03dc2e38c050b6a019c0a387650ed2200441584170a7e0ed428d8511182e304c60c8b4d889e2d329dbd6572ae532f68e6947e969b16d420b841507660f54b144083969a1c5c041977f197a25fc4de922f10562194b7d5359809607aa65ed6e904ce5c5c4bb87df105e48ba041c5b50426171c5a687172eda32f404188b7146229cc52280a90a8a0bec30a957d1056209c52b886510024f9420b8a7707664b1a9a8d6e12745020e10985c70b6a2d34bb68cbd0e2e147404182fb160e2de4054952f0766197e91e91550b8e16d49639688810716d410985c7169a5db465e851d0e2e020cbb3865f01522de4a9783b3233e171c2da9755258f4e8c09996e0a44f1c5cb9f81792811467eb338b5a997b1c5cbb98b852cc629fa5a6c1272e765d74bac876dabde0304af842138eda28341094a998242467c9f242138de21db49fc946524b22a64bbd8ca32aaa084c90896072c5a143cbbc977b0df216d45a68bf72a5a4b1a5a6c267197a2d34a968b48a4230d44bb14bd581d25022109c6f10eda4fe4a328ca324b25af454c95552afa5b241af821295331bc49fc82732e5a55cc415886519460bec549c6150cc528361b4965c8427455c37c815f06760a3414593dd0b3a08c437f81d9004245bc2ae82130aee5c0c8ad94c527591db637c86f10dfe1db4908830b071a47c41a0835906ca06c40d982d504ee47345498a0d2e4e1c5cb8f898913c21dcc5074a9397aa2a64913826b149e2a6c53686150d1a502c285850f0a0a) (ReplayFast.packedGroup 6 0x213c2b996c500b2045ab0bc57503fd58162fd85f90e11580e10b92868f6b17c406995010f6a112a9cfc72723a934ae38885190c361a349cf4d299a5634a40e655cd8e3a4d5a325c64b0c921572931c0ab0e3a16ec9314a6584e62992970c1212b9947ae97091eaac031c84368465d8e2a1514415882d10ca214432e95eb8dd2178aae9c0570791574632684d0ab8f117c284403b80760ec2ac3d5871556099c57155b5aa6e1622ac0d62b2b0156c688c973d1cd140de1e69036ab0f09cc1358aa4ab0724041398914ab03049c577861b160155de572827315f955561d1839f081553fe25b94ff095d553e1a583511789485e38e9217070954be38a85e2aa5b1624a81c5530c6953162a98588a9832a44a0bc5730b112f6e5ed9030a7d7154cb62503ba07640cc833847f1e5940be23d902ea7b340cc82c84751e594eee29686d8a7371c54976538982664e8c8d691f32b0d4e1605081a2a6e3084418d53518122090a9a2c6f90dda17aa999c58123e94cae9979349100e1e8a973c5730b194b1eaa181b5022d4ae65098a2504d2286a949c56f28bd4a3e0bd817f1e3d431e1d090c6a4f7286c573834d15a12a6e1a38a9aa4e71c6c3888bfca36f00ac8db52478a1a4a4a5e1c197178549163279646a44f0bbcae952198b824caa22ec65108b9115634d8454a40b1964ada51f38afe560a8e7c69f27b107862af81e084ff0e7413f43bb87320eea8dad39326e1467e08f938495072a0cae545798af2553a863c5770ab913de27b816ca1635acc8d650a98ade175281fca750a222fa25dac6f90dfe134c0dd850494c72ed45319272a07740ec79884791e4140ee23e847b206d40e642585ae95ab053c0a68ad49fab15e40fd4faf9e260c7c78d4fab8b2a165c7ea4f8781f25aa27a3c07f24893c36025927a982f081c7d98f0d1f523eacb7b8fae980b00a4a4d4bf59e7e3d3c2398f4697e715e40fe4bdf97be11fc23a90c697bf42c423b90a897bb53046984bdba0c611fc7954bc3806e124495c4bb5a4e611dc23f902e96df20fc5a6c5ef0c492a468168a911c012cf681d9031079a381258cd47f09bd182621291f281cb18240724a91879a40e2547d00b201a0f346fc4a85a07e40d2541c71b24312a069d7934894ef1bfc2bb96452e0929c67c384731ec529be0a785110309299638e838694c748147944a5fa48e177a52ec71b2689296638f933294ab4b9c96d4a4b893a1382506c4e108a6137a4fac22b02be0d7c19e46bf8d1a053435f49e38d16053c28b84ec8d7f585c35f49df81b6182a3e9d22f0fa64cda482c905068e0d4c5374905953a0d145ec48f39c56030476547bb8c2a1dce38b93ea8cbf0f3476e44bd84a25b341aa9750810f1c1c382859d04725c6404381cc851f54d40d3832884a35dec139972c8437148c368421384ee0c92076c613274d020e0418a0d01061bc49fc82130b8e16d4076977f2e761eecba389050e1a185410d89ab0a8a5a0c415882713d62194400932b07660944963923c84a3198432192c7139d086eb7489de81db086c14782132d7a1bc404193f902de171c10186f90b6a55cc41588270ed221948fe8801097a0becabe865f0c2a55e4a81863f0ee602ac20b8717102e0e6c05582fb2e9a5df41dc807b01f603b404b87430f0e1cbc0f581d504a2238a3b9c2fb17ba5df407480fd17b654b42978bdf0346143c1a0962c8cbf55cc41388010e2e171c2da86ff17ca254c05584172c064cfc1d98a7117e912f610d9573104e200438b828f0426020c37893f90b8e16d437f8773097a2e14baa96012dc604cc1d996de851f086c14788f28437084c04186f127f2171c2da97492eb2086c9cd81270e221514413883310021f8420b93e107662cdc32f968300ce4cfc5f9975702324d424efc3512ac5240e968924a91e755cc41987e106025da2455c4d3128d0a3e25e82fb04ce0a3c323c35110050a3e041835f0de24fe4b1288f3051d12f6041835f03b2084c37c93dd04621bc49fc85c50b861bfc25e40838de2020c32383652f0912f63b984bd051e5bbc8cf966704ce2c0a3b9c8dd04ce2402323c083042617142e186472e76240cba388ab0ee605342ae89050692277cb74956293bf4a3cb3789e8920b269413389bc9157191cba3973b0106084c2e385c50b861be437f8361097a0a3c93b923d0aba5a4c2ff84df20e624144ef82a3213d191e10985c70b8a170c2da864711560b6cb7482fb247a5a1cbaa48ab9156084c4fa83410c8e171c2da89e32ac629ccab987172c06209c99f8a771002046452596e493c7084c04186472cd6278a525c3b32c7127d6b5e82130106171c2e285c30df21bfc93b82432e1600748da855d2d265cca4f1c9e3148a099c51549e38e2e171c2e285c30dfe278ca0b89010aba5024b4996352a21278e913956291575af404182130b8a170c37f836104860764118970f0c8e020c1b0890513c622ac13388b72afa0a3c52b48ab93c6020c323821306c2241445596ab051e277cb7996672d35278e0418647120a1c5c54849df8426020c1b085c50b8612f42ae96f32cc1241610986f10df20d8436b850b24ee18342e385c50b6a1bfc38b85411056219429686350ab65a4c1478b192ea9191e10985c70dfe5d24bae939b0c8e076448282db247a5464a8e806f258e5cca482c12701ee5c8c5e480672812))))) (q (q (q (ReplayFast.packedGroup 6 0xde41be800319a6510c6b58595047a319c016923700f61f943f687e90fde1d8c41f83df2912103c0278c9107760abc11d8d3e877720242ca822503a60db42b58d0d195635e42f780d108962d3427483bb106a188c082864125c21ab42b4881c8ad71eb40e985f1019e20d439781e52a01013e11281d306da00f4a3a8d0d0be220d42b6856b0ad2357c0278c41008a002c06981530fc6188c312870d0d521ac43eb883a8fc707140e481b7037e0a84144c1db043a34a2001c28900065bd46bc42898b2e1584112836d19221f8c91b82892d7a34323f1cc910b2e15841d3822506da17b468691b305130a9c06785f1005e0e5c0e987e50fda1fa43d688350ec6012441f9501051215a43f181050c4618940a683232ae9000eb7c800318cd5be606d8cab1a1a46f49168d83063e1244b66d45b1a7d000e2b082252d9a21044248cf323121fac123800307595bd6b5e8d0d0be2158411280d32dea0eb491b8c6719e6091c001918910825b32b7ac5970ac20e5c11281d30fca1f9c8c48835108a5b3463380792a7a078c016872ead9b165c8c382411a7d5af62cb8561074e0e5c11281d328ea32ac2f68c911af200b403c923701a217bc3f2872f231220d40f1953cad470d941c8536f8a724dba193c5530b1d0afe13c882b104e1efc3e58329064e069c11082bf03ba096aaf5c44f2d45573648b829aab370d3c093546da43e049a9cec14d06494d8e0e796cca5af04cc32c91b905b207b418d4c218bde0344610445782ca115c28152c9872e51b42fb92c8a4a33f0c7fb831f20111996af586649cab09bcae646b986e6047c3c046118c2216a435c48138a82120c409882893f709cc05592d72a1d20862a1882109dd2276b5e899b26c627fc4fd8a01273a260c1bb889d2b364d94b818e55037227042c0867b299601a4b7a835524a2280ab7ac5810ce238c471a85e7240e4824b4d8534ad7b4d8c4ff89fb0b0e2802a63c6e306514d8eacd8e55298e483c0489363135e270496289dd273a260caca8a030692566c4fd8a010e520e34b7c830d04f22742acdd39d13060d941ac8a03138256544ee54c7a73a260c72a920f279620a44d791f7258a27740a681870692270272ac9fb14021ca49ce89830a3a5c2450149fba73a260cb5e8e5514061c94a6389ff2e121c5cb8182db26ca06ccb7a899b0a8620ac3f9955f13f6196c27080692ada0f4431d959aa98f395450187252d7a5bd44cd939d13061c54138838d05b65c249c085430dd2531ab84c50b0a2227f434b86d69cab5bd44cd865b273a260c28e807309c201a47328e5507f616441f883ff1c7e175c7338e4b2a9a36aab81c72b07195af6b7a899b06ca280c4e082f90cb65af2b7ec69924395bd6b7a830b13a2190c16d956cadf34e744c196f90a16144490e869713f95be60a6920f25ea209c04887cb0486088419256f5adf6280c32d939d1306270431c96f906aa5bd44ee92c506b226bc1c6902b0e5609ac4ff56fb86ca5a1ab7ad39d130627041a4961d0d1a5ba2b5ed39d1306597c500539da73a2804b09c72927f1297e52f920ea73b073c1b1936513fe196c1b38a03273a4b144ee9613133609c44e086392c3a0d2c8155613a67227444e095a186960a3a9cec1cf06c64d944ff8bf5135d4a3e39496bca25702dc30095a0857b09c40ef80a90b7a17cc15e80c69d3f1be438286f12a6e47ba5fac26b0b7a2a0a5efcbdf17e9364e2a88557053259c26c2d613158535f6072947e850f034c1434d638b0a157269ac5510b15347689591029a0f15442c44ce78c9e0b52399c73303d1333614e8b5898c7074c022813d273930d6112837906f60df46738d85199a358c6be8c630bda341c4378c35040e090469a831f16262a8c15a821d1a39363e20c804e9b0b08f46318d7d99ce03044378c349ae700ac0bc80969adb006c007810c9ac708941238ccc9aa719e42c740ad8b8202b2689d28f1ce205f474f4cbb888250aa622cc451ae532560ea80790e5d31166228d5310de5bd226bc67909ad31a617096c8988b0ff41f78c691ada363c1cd807b0b2a32540128c44992b010464a8d9328c6361264ad6f71ac6157c6be96fb197615b47868d13192a329c6c24c4590de3112b7dc21524553c360e98f0cadef14e429d96daadeb311429c853b079a5b6c6b14d1381a2033c6894d7d8be217bc689cd13296235f2895d12b08e6449a226c5ef08991ee64cf8a2501ee2afa147c2e304f21a3430a87b90f7a1f2c14756efa3e602dc2bf56e98a3a502a8f1d5cb23c62992b72c06702815b8e0d991f0adc31934265567dacfa050ab6fc62b0ab95b6e2b983c2ad5705a4b5556d58cf21382b66c36326c95a86b508432ad7b0c34a8556b582d61a8c19d56b38d464c12b57c84123855aae0b2802088b7116c3289644ad530f9cb5751a185de4682218c43107055a9e393919aad43070c269531f82d64c7ab4dc69b0d3e1572b49c5710ca21572b48c7230bd55a2601f84950761203e407885ea4cf124493342878bee0a1a8f3c53323cd5a1e392838cacf316541ef56738a3a0d4c184566f8c52172ab36c37b0c9e1c222bfc0590afd599e2c0855cacc3019c4c8457f8afe0f1ab2ec65509a1591e2a8858eac73245c14a42cb83fe0b2c384562b802a02bc0ff8116ac2b184cb0a46018c0a180438456298ca21c2430284d2ac4b) (ReplayFast.packedGroup 6 0x22dcbb4977112a648bcbb9c82923ee5d8e28e839f07460e94bb18406aee3253c38d839f0746100c203850b0a4e14b4048894d128a053c8fd976d8202560abb4d74508715d9ea47894caecb0464455576381221aa4499931f129a24041aa9506aebb0d54ac15759929e0e7c1d180a12eb2142c205575981421c6c1cf83a30a8620a4426840b0a6614a4297890112a625344a2868b0c3648e41a0834b2eaf090c1158932897702841cf83a3080d10febac9756824b049421f84baaeb3019c44c5757929e5d144a080ab2ea9504e1a69412aeab031cba4c753105a572aba2c5d32e895d1e499868b263e2532992c94d2e5622da402c3b5100a4c92ba2c3a1074602dc21a573d8ab618dab9dc3a10746171c21a5739a2924454239914eae6f087c9015735873e0e8cb99c0a108155cb62e3842c9b7f11c42368dbeae5705849c95159886e10b2493c3a1074a047c09089268db702dc36d495fa2b24aa2493c92728fe257ab94d4b7239a03840885723861a0e32b8fc30d0c9e0b540d98392a44f181423047cd8c2659da3e1c7cd0f86489ab8dd6ef0f215bae1a981e495830794b758ac0ae330d1c07644058872101227ec70909fa5c5a27dc4fb02d95c5e3008466ae270bd4ab152b186be4ac2b87c1672e355c3650c8a292b42285ab84d109228211fc7be56ff8a224a32b7cc51d25a50cce2d0833304715bd627e84b4ad9b0bcc1708ac6a36b14848da562f823e0bbc0a24081810258bab5ecab504ce2a7aad9c26b131d34fe69f8390a16319648585231ab6648c2a1fc271287d5abe2fe8636a46348c45c055f384e22ae2ad9c27304e22ad2abbc26d17f955d6af689890202271aa24d449133d2a6e279853494db5bfc54d8a6d06a62f5a54dc3451535536e1338a3aa99b06d437887908ffb470c3fe8830a90b114c25752db8a4e04425d9cbb325b60b9c1708b80a89309b44f7543f932e09cc4cf4d6f825a35baa1ec64d2e255076314855ca5d30d8c92452e193e60d2c4ec52db938e0b744f752c985c22c7a918c26d157d2feeabb827104da2fea87ecaed04da2faa86ec27104e62b7a5e5c35517953ec61358aac9e070dac1214ef98df2096a6cac72529092ece5b189d305e62eca6c5cef908e63c0a6c3d4eb1fd131a663494649b0714b425b4d79a3125aba6b7c64d099d35ae131826d165d357e25494e8903b155c40e4d0d84e2098c6864d3f836a097a686c26d166933ce7d882471fb13366b9584b699a7172404149e9913a27a265ec31f19b208a2648c271270131b605592e918cf4ebcae54c418a22150a5eed5cb10561fcc1e84b618cb257ca589c4f301c90cfe11986a1067d2076117887e8fdb10642bf47e3848e2a9a3ebc1ff0f4201443c84733848e1cca3afc1ed04bd1d1e87e847f21b91ab61a292da8d5305341a681868ad7171c1e084328ad332f48dc43bb8aae18da0f0c27104e62b9a0e4d2310c65000e0e48d3f0482319c6c3823b19a6089467982472a7a1e743a48003285600944378c4080071bf40f0837706f2072469f816f06d61bd43688d83000630d41208c6702f6324425580748513091ca9e41e19ade000c1fd8c34839307241a086fd0dea1b5c0018c3503c2129464f41c9839232441a08003186a0de40db81bf06ee0a242008c67033605e40f24289839232441a08379036e06fc1bb8d83033e05f40f2d43d2dd65e0453341e19b160d0437e86f50da6072464882af044a0df40f0823d1b0e334c6ca8cf283c30724648834106f206dc0df8377287e319a0e4c003186a00fca6d837906f64e9468681c91b160a941a086fd0dea06dc0df83771b061b5435a8b77170a0c7c1a28cd314a608f40d041c98006510461a40038006361a027c4792a8d000e1bc837b0006362c02785ab1a19013e0e281c9036e06fc0278cd303c200e41208d3f03ca0a7414441e5848234fc18f822506f20df4a0e8b0483c3319c016804f19a615840f0816f048608941bc837706d61a9c66b8cf31082091cad941e1844a50ac3a19189283a54f2027c0031b16158411281c506f207240db81bf06f61c0c1be94431ad616540278d3f03ca07840b7823d18ce066c03d80970e861d2c90187ef0fda0f7c1d684e3043a509469484cf1af20ad414e843d16c10796016823d18cd07860278d3f044a07140e481b7037e0784901821d1a52078e15a829d18d907860278d3f06fa0de4a218d6b1922033c151823d0b2a319c03d8179012e1d0c3a3874b0fde1d7c42583df020e5514a6684e308d61a9c29a8d82809f0df41bc94430006362c1d3823f009e0784367840a809f000c6c5837d06f2510c6b5822503a608fc0278c910b2a15840f192c91af217f40db81bf033a123c367863683c70df41bc9443009e3244067823f18ce0d040018d8b074e089420586cf03c205bc2b481e503c60eea2b4c37d06f2510c6b5807b005a0e5c11281d329550eee285837906f60df45898b210d1a502a0f0c37906ee0daa027cd6b0006362c37e81bf1a7a141c6c194251af213942368bdc8007000c2398d7908fe324406d84791b0611ac027915318cd013e001847f192211e46c184731af2036c235945b1a7e1acc6558d0d0ac2013c6b5944519a6335c3fe9448809f000c23f8c9108f2360c2398d7901b611aca2d8d3f1956343402785f1072e16540f0404f854a5b32001c561072e)) (q (ReplayFast.packedGroup 6 0xa3c9629745003e156c159829b02de1dfc466893e8eff142c485893511f602ac1aa82e10efe053c49c85212d5a24da3bfc11f06e61dfc9dc490b823e0dcc285814d069a5c7448380ab0d721cfc4198771177e242c2909401121d0a3eba2828f0156226a147c28f112a235e99c948e851f4b14147814d112d0a3e9628373114e225c1a6828f035e1f44a03827911250a3e2ad85590aaa0e841d281190252227c269864d114a0a3c44948c391424c7c44b484381da1c941b296fb072206d44218117042e49b418688c2919703e4b4e484381da1c941b2839103665bec16d92c5047e142cba285270a5a210c00f816f0026043c46b8897119624da46bc0ab06e2053446b896113d2249c38d91aa91af0dc400f816f0026043c2ad85590aaa0e841d288cb1142228ca8286910e3616ec907889f104e134c31d883891970b6c2ad839f074a03e429f969d10561da40a380c114c63344795484387420e9449a895911362554a8280f912ae5884a3f8924880b4ce40ed423f81da101411f483d8e2e1c6c4b74405a6c65d141cf83a3014210123d5d17302ed1e9e26a87a68ea3073c9f942cb92e224fc4ae896d12e6229c49885bb0e2a0dc40ac80ab0d2249a211fc0ed2e8a156c2ac955501224b143a887ab11964b0496e86a511ae210c622883d0b921cac46182cb2cda08fc93691e491af4b74b9e932512c6235c1cf83a524ca229c0329222a5bb156c00c85550e4a5d2cb7d836507221be436c81b504be07fc1868634a58303b4aaa87510f56007c1cf855500260e949608d532dcd4b0600f839f00260e94bb4493b8c5e1b62465d3d1047e4e4a461c5550b1d20f641e86a9119624d449d8271279920f68fb8829245d1eae99c92c501225d143d58935124202ac41e893f2622230c2888938907b48bc414883323ee20f41a093d1112e24e40a786b8907b20f4a8392c091875bec47d8897062257d449e47aba58a007c2ad9339053605343d588c306924b74288950725ea1dc48fb87cb10524eac2a1892d0e2e161c49752dda5ba233449852dda6225bec49588a105b60c44abe896a9187230c288891f2622243a461c14d26725d14461834125ba150c41988f9120e224c05586b8a5bb1c2c38b838d0622049a461c14d25ea061c8fb88290a861c5c09388b58b0e24523d5c14d072a1eac1a6922f0fa6565497a81d50b7d1d463a892c5003e156c99c829b116622d496e88c106225bec44488b111860b8413c87ab20e94b7644488b985de55f44584751ae8a22e4055955501220e841d288a900d2222406187510ed21fcca9492dd2c8722cca3f88baa7270e8c1d293930a0206f437c8790a91f004c0ed53d187460e949c9850103624d963768390a64b14444b6531187460e94a4742cb8e561724962837d0ab600642ac855526ca5c0c0d881b503724e4c08b86a505954b0649c814927254a2e2dd8a5ca25b06d4344511ba45e56542df48cd923e09e4461801f0026229c086811f01ee0b84b348f1a917b1c941ae966524a91eae96287aa9087147428788bc8f574ce428e88b1116a22cc28795a1117a23049c981b127ed10fe7838e6d0182419a076c0ed0df21eac42188b70b9210fc37883a5074614044a6814f129e1c6c2888543105247dcaaa8091119a061cbb08952919b253c38d8511029e150c41491f72eba20f2421c3a30f560e7cb9947ab81da17244a786f90dfe5d144a080ab07420e94285920f104e20cc40f87ab116e14a429789f5129a2514499837102b24a2cbb287808f5703b42e4894f0a1610fc907882923ee1eac4a985270a5a25344a2814f10860244bb68182908724049e8921f06825d5a3d5c50b01da17244a7920f105247dcba2839f07461eac21c84068f570ffcbb147a78c9a590a3d2c3a1074a190c320892328fe251a25dd66d0c9a248c4a38129258214fa13ac2210fa503b6bac85d72e8a25040558245073e0e8c1d280ed0816024405088b704ea254c38884bb0a3a569c414806923ee233435485872ee109d61d183a50d4e09d4288976684eb02ac29f882d0ea605dc06180690f4a09d42d787a710851e961cf83a1225a0f3488d44bba45e5004992414bae562532076c50b2e8a2504bac80ab029614cc294852f12a625344a2871128021a2c41587690fe612ecad380910f56254407683410f491eaebba87aa8977052cbac84bb00d21eae2c388cc897714cc4a98529129a1a2c297894512a203b41a084bb07fe1e96121822b12020d2c499414b8a165d6445b814b23aa2d9438589532ee6150a0a5d7590a1622dc1ff87ab029601a406088cd0b0e5bb44a987a504424c42b76c55b003e0e7c00983a50a5a045431a8a6312891e962ad86a70fa624cc11586332dda3f420a5d7592e8a250445b95ad105a1d4c41587f30ed2142c1ff87ab012a024c2eb80ab110e09141ca83a1074a031cbbb82030b0e09d44a887a50e2e0f4496e83b9128e1cbca3f814b12460dcc09191aaaeef2334bbad74512820e841d292dd128e51fc4919529113156b6285853e8f5722dcba289412eb202ac3d588cd00d2030c3a9882d0a7d1eaeba289410bae02ac12283a3074a080c2c389510e2e56a42a18829105a47dc3a9817704ea1eac42595ad0b5e1a9c354977192664c7c4a689012dda206aad6c39f074256b476f56198202186cb0c5769821a12babacc43f2eb2) (q (ReplayFast.packedGroup 6 0x1f3eb0787ce91331c94b5148978e3a09a42f1488784e609ac076888c90c309cc13580ed11d1211e3278684907724f498f896a8fef070438447c99b163b723ddc5630be20a1c3db886128dd1eae32782d28f4f1fdca4447a58ac6157c88b478596de211a3bfc15f066d1596009856503b51a3e3d595ca8acb087c15f43b9add62b02182d1b10a010afe1cf83a3060a441c15f83a10aaa445c2ca85890bae523c1d2910f22060e5410a8fbb03a615b41dc91190bde157c8e543b9860a0e7c1d0948f04060afc2aa91170b12175c10a8fbb0772440c2ad801f0aca1a9c2d788410f0e0a3c15982b5052e420a2b2c2bf0ab618ca25dc13d1ec10ee6a47839f060a087485542bfa91e0e7c1828e3f057e087485583b921b60904202c0c11db90f5e38895e8860b156c1cf83a107460e9418283cd0052447c89383d70bae44a4a4d846b1a3a11d47b592030b0e18d21ebc305079a0e8415f95250aaa163410e90b50772439c1d0824101823b8a1dcc3410702002c1d5c72907190c161eb83a1057e0e8c7238e4b07720eac0168dab291e080c10e82151c4a377c147878d0f161f243cc8845097654942028241060a384414e8e3289770e841cf85d7238a44a21dcc3a31c960e9472e83a1073e15541dc82030b1a175c894949b2406496c6e443b98742391c1d284bb042a0ee4950947f2e8a13ae46883b5119d12ee1d18e4b0742391c1eb839f1bbe0a3c3c588450976175c89484e98ac2471225dc3a11c8e377c147878b0f321e343e4878f0096074c1d18e4b074a397415f83950aaa1634a92821d1c4a0c142028e1101a60a7439d8e3300fe08ec6f844058746392c15f855b003e0a5c14c864f063a0b5c90081b31be20e4c1159156860b156c00f88f9060a193c16988dd05320f6611592ee860b232432d8587060a09a448a43d78ab60acc00f82970026076c1dc821d07420f5c1e6908b216a0ad47de43d79c22389415a8dde877300642aa83a9842a07fa1b3c4b30d9e12ba165c4a908150afe1cf83a116790ae637b86ed0d090a3e2b6935883073e3c23a914a82471bdc369410fa8fe25a2066c3cd1dc1002e0878953019a4c444a68123012203b4005894f11ce4f2c28880a1116d048eaaa80cd8016253c07688e70b7a455c2859380801703b447380a9021e254c1ba8887072a0e7c1d083a3074a175c391828f0572251415f850b0a66149c45b894d029e03342038437128256b44158827105a20bc400873f0ea6105c20a8119076e0ee41da83d907ae251c29c947f09a6248c31d86f70dfe12ec09189510e2e20ec34784e903060254005884b0f0a16bc30b83a90ac9060e1cf83a501860f3476d40cd857e0ae44a285d701220ffc1658941021e254c293894d0a6622dc0a7850b051e03b447380a906ea221c1ca839f074256b44138829105a200439f91f70ea6105c20a818301860ee41ec80cd01fe0174005903922450afe15c8945021e254c14780ed11ce02a41ba839f07420e8c1d293112aaa100c4a68091086e14344a080a1116e14fc0a792f3104e0d04400873f23ae105c08c83b511550ae608789530e4614b49889555129a024405088b7029e144497983410dae1a6449983491201043e08782b8829710dc165410f821e22dc285850f02950ae608788b72e6a043c45b80a10e22150c41587691066209c1b3880101da239c0548711021e22dc15f837500320e7c2aa801307420e8c1d2828f0a52101c41c894d086e250420a9683128e51fc1008923113201bc9c186b900ce0ae42758ddc86cf1c442a1882d10a203b4473894f22ae16f42f142cb87420e8cb9642bf87460e943469746821f0a3c08789510e1a1e9407688e706ea0e8c1d2851d0a82209c417883b282a5d1a147c0ed11ce0e841d185b50b7a17044a791591281043e15f8711021e0a3c4a687a7128e03b447383752d4a048444c42bf81da02a4473428f87460e9498f89332b2a2402087c71107460e944a2810f263e24cc0a6834d0d1a5864480410f928a14740b786a7003e0e7c00983a1074a253429a828f128e51fc4918899021e047c07c8f6d1ec60f34b27428f8a3a1c4494892d8847f1364a4584d281db5d14076823f0a160a3c202877f0f760afc48389150b760b2c64888c885970afc48a81cf0a160d9c9fb891f024e190c3879745120e16ec96288fb282a209c90742bf8566142cba283a3074a4b14974836727f20b6c37686f10e525234165889712de24f45e8920f06960afa44bd5a12afa225a454c35b12bd21d697493f90e520c623ddc77f117e22c438d8b9b11111dfe3bf93631152222445c858711811dfe101948e8ef30194a7e4405851e03b411f850b080a1de444492e906c6073c962839111261ca49b187bb0efe24b23ddd20f105221343bf8931124224bc346834b24951dfe16d855b0ab215541d083a528fe227c45387bb11491de6b4a8405880a1de4a474405880a142c1d083a50efe51fc99c8367116222ec45482fb024201940a288438ed220ac43d477f86ce22ca3bcd339116624bc3b8c1cf27ed1016962850b11ae22cc49888f91242073c9fc836306960e2c39482db2c5a24ba147c0ed047e142cba283a1074a210c962828f0efe101446b892511f22484055834b01ee0dc40a6868d030a1dc43bc873f10ea0464090924b125224bc32684d2880b004c20289308eff) (ReplayFast.packedGroup 6 0x1c6cab4401f84d637e2005c0710bae10e4a4780710bae5d140ef800b0e3600740878019073e004c1d083a3074a0c4400f93f7036606d421a806f0dfe2a3c269826b10c2221c46f8129267d01c615f948f00e200740878149125a047c03393830ed220ac9fe960b001625c41ecc3112df505260a4948e857f523c08785871145077e47781de84470afc00e810f0d0638820efc01d01d901c60878071061e523a076c71f26ad01c607681df01da01c408783a1074a51fc1ec88c125425d1411143d983865cec1d083a528fe088e932801d07420f64136888b09d6088a1ecd265003a0e7c1d08a8e872b0f34617429b803a0e84859422380ce3872076c14911460e841d2947f12ce0484038801d0e3e4cfa038c00b003f043c394838d06b2007a00ec10f01da161c00e88a3113601c438e822325d903b600e807111160bc44494071801601c40768223003a0b6c44688a30b7a5bec97488a7111209fe28e938083bf15542c6407181da002c0a492a100260064038801d111a222c034810f0e52088c00e82db23e237440d981df11822252111c01d021e088c076888d110e098c45185871115088e111801d04da222a111c01d0292221c45141498b0e043a00fc10f0ab6007c14c971e803b523c0a482db003a03b4173806701da5d141d083a5044609fc45f947f01560e5213fc0ed2e8a043c49489570c9e4d3c4b3886124c5088e0769745021e088c49283b513f60f62111c10f0ab6007c0f68222803b019c00e8019002601bc13f82bf021e19e415981490cb6156c00f839f074a0a6414d8df71c0637f4705874d85421eea2acc56d01a23c3214dc149021e156c00f82992e3e099c005427f803a0524087855b003e0a6446e971f05e6002a111c2990f55007616d81490e9a002c00e82e111ba0b6c0a4874d00160074170811f021e1ca445c82db256602a416d88fb11625bec0a6891f0e2255fa00ec0190aaa080400f855b053600742ac8239002601bc490806711be1df43aa874f23ee22cc0a68885003e0e7c00983a107460e9447c810d069203dc6da93b91b66370c6e38dc11b7206041118dbf09ca012c04a827e8efb1d44087475591f202a400f80131166043407b8db51b66091c063474d85ce019c46f916b0ea620b49fe4395821e0e541ecc58712590e5638e8273049b15140a9c82d0ea64d1a0a4c8a505ce230c1ec88a505e60bf416d814902a6103c087864f07420e94a3f837f121a23249a789152b0620ec38e963f2555054e0a483d9114a0bcc46e871f074a0e8c98f83a128fe099c4868121121e09340a98157072a4cbc98687a2872b0c741ca873b905a15121cac5c111060e543a98817240245ac3ce805f00c61cea126c36f0ef905261ec88a505e60bf416d88cf11920e941d0947f06de23744868907024209340a4873f0e9a2382126c10f049a070c46081dd04ce22d43aa87a2916b043c12785bd1169093613383a107465cec21a89150b6a1be438e87550f461f7c126838504420d0419e47558eaa2386033916a919f5d1448343d987b2229417388c385e623e21ecc8a505fa0bcc46182db07b22322461c0a911b9229616d810f00161ca4452838c9183193c16b48a586b2002a44fc0f92cf920f632182ef292d20ee48a85bb120d1b8634697188a471c548d044e7860229920a5ced902963bba087c10f09c215920a5c4731ded043e1cf889f107614b41d188c1081602440a5895b0dc2043c07688f101520dd4452852312d60e841d288c328fe019c49780c3023e1d343a9873f100220b420a84e70a7d052e460814b1079230641d852d021e002c44f852312d60e7c1d1975b0d32102c49e809101422304093834927dd043e44f88a51076148c4b5836f11c2233c38f890112b602ac2a288e711e24e1c08788c09203227c38f974511e21514473c26706fe20cc3f09155246523861bf91552ac5233e44f893d0686049a087c14f0a22043a45dc0f714dd227e45d806710760e841d2889f28fe549445d80e302961c5c1cf83a3124a14b420580ab012256a245dc3a1074a227ca3f88e7112a55b41718892916f0bb4ab6489f917615642aa88b70ab6227c41d839f074a0174ab9882b0ed2137c29684af01d2051c17d890c9187006400984df00de0afa45cc37106ea2382291c5232621226e2de85bb111a5d1444d48b7ab76159241dc83b12e6159448f88a709be0bec1d083a528fe55f449848a186a20bd4aa0483b920220ec45b88a511ce55e4434882f0e1a597c44488cf27fe228245bc9011076156c319839f074a230c485870d0c2a22e4467852f096a03a445b850f2cae150245cc70d003e0e7c00983a5021a22e425a95790a165262485c8c1073e0e8c050959091872404baf883b87460e9416d91551186229497488c10e220d5428e80f70a8220a48fb8a6f119a20ea461c2db0c2a0bec974888906aa5ba4346868b11852406093856507420e94449890105de2c6447c49019126049c26f870d07420e94a3f934111f123a6090814291cf156c2ac855507420e943208643113e51fc44a48d785ee0c0c09348d184e24de2467c5252e55230e1d183a5118523361a69294917f0e841d2892528fe255a087c54110660e841d291ab0d720484087892e9177137c15f48b987420e9432086432c8522de1d083a528b259dc4b2947f125522ae28887112c35)))) (q (q (ReplayFast.packedGroup 6 0x1e263d684d708d607ac026c5f1009a55220f5c3cd189501362b191b316de1fa417794528097071c58c870109ae142c66784b529620b542358d1f190e356c68482ad019e17c46b2804b186e04f4082876110be21e46ab404b819e2c6468f82ad18720134658856d00960ad4a8087af0f1207ac1028ce89acb21bc69ccd39005e00a460f4d39990e009c61b4ccf846e319633c94d4987308dc61c867929aa08da61cd6f71a962c6469084d708d6142c6b38563187212d464494b123660ab468587e50fd2033c2f887ad107e2dbcaa482ef0c4530e611b96f709ae122c6ae85ef18ca30e439c8d6498735bdc014886f1871319658c8d21055634e4120823b18ca333c8de8d649ad30ad41434c078a7214ec1e243a98aea0ea211bcb19038e06e460386f323e21c0411b82d71ad2161c26b850b0a7214dc901922b03b60044a7f4c078a76301a6b4c1cb038e06e40e0923d1a5133b629d843919d908de10a85751632135c3798701250e1a14495823703b523a60e581c7037207044744d5198860f346a842379632135c28587050396071c29c87010a6e003400883af03fe07f4a7f82d50f2208dca684d6398961ac46244d4d8aea163268ecc33079a34e261ecd4d079a30f2689c4e51ad134362878a22993752c416c444dacf2001c2264c4d8a723132628cd5b0d62355a626c68309bd302e312854d230d2c6610e8b18980f10e46b84bd18ec6212a5b7d1b3005e520258cd2cb09ae142c29c85370a7648ac0ed800f002200e4a7f86832c8e4f3a474cd29188604f464944d796de25cc26b8b190a6e23a437981b917a247c481f81cb038e070469482f3180d2f46605821d17a1305e33d85909817080c039820316de305c6058c2f09ae2c6417b8c06982f305c101920316de072c0e381b9038225cc6038c93027a34a260bc20316de302e33d863516de19ec1934c0789ae23a4a574bd189ae23a429b8a1f0a222baa26bcb6f0a722f442388c0709ae507c6494c07a9a62f465b7925f11d22f446a7847b00ea323a5e8cb6f24be2f44a0f8c8e97a32dbc92f94b529e92dbe37986fb0a161b444748bd116de52fa5e8c50d0a6e146c28c8a9696df23a429b851d29412c664748537172214445244ac1989a040a4fdc53b0b0e10e24b9c67924c123a647489730a6e14642868ac113f60da41b18bf895830da45d149fb92e60da4474850d0a3225cc1a085372ac60bcc50548e992e60d0428581b9038214dc47480a106c606745c88be901d214dc38f8539180e53944fe48e992e60d0428581b90382143c4fd80a106c606745cb8bef11d20bcc50148e997de14e460580e92a821f6c3b488e9140527ee1b4897292fb1a0c18d49738a1652ca4b8c1212ad125be6a794b11a1125b6296862f24d525ae2e9853b06fa44aa27cc4f92de925a630d851f0d79259e47d85ea92cb1c4499f4963a93a25f41a3897e80db003c0364961a3e64e8a4afc5f10abe1acc2cb862510b246243d68cbc92830ab409e8c208e73158c23c86b10e72214a266c941025a13324aec67b29f5256e34b958492b31d0ca1549578c9a1a1228bc14f0a2d255638d85e292a71f7c4a8c82f2b95253e0e381cb00b51a8e02b951a82d705ac351940f08ca0cea4a6c0b50041251e36785fd2b6e49524a2c14f1041250626593a30ca20a5a49fc5750ae6016c010493d823e55a249cc5690afe481212ec06704ba54ba49bc369034524d62fe849324a524ce2ba8673234a58142d0855c926317fca5b8295002207b40ed400b80165072497c00b272d2076005881c925b002c6b1492b80165b7a494c00b2d35249e0059692924b002cb55415d80160572491c00b26e5248600593328c97002c325491f80164cb248dc00b2cdd24560059666921f002c48d45cb8016172a486c00b2a4d242e0059342920f002ca08415b8016056a480c00b23bd174600585d091f7002c942487f801621fa47cc00b241123c600591f491df002c8b748e7801645c2010c00b00411576005855c91c314bc92648df86964eaa1d2c7db0fb21efc3e583a491bb181427a8468919f002c8d285a12dbd232635885ae918751ac64d861c917f0d7c08648b98c36146435e487d90fa101a3fbc1bf0fed22de17795e0916b09cc90b455b8e26156a44bc5bd112d22ce32188b687730dfc1dc48b18e0e3a7a22dc55308b5086e34b821a914f1354a1e48a58e525c8a2b5c0b50ad51d7e2e4875e809f158c02748a38e56475244dc1652b8d225638f92729127002c951488d8416305a35fc34d0d7d222e2a996b691130b8cabd488783ae467a360c7110d8122161a1978091070bbc9c1487d881a14a41f648618a1e4c1a41dc71b24b91eee0d982d88a2f145c9dc477d805a50aa3aac31107551d3e0e7937e8ceb1bc49ca466b84b21bc40da91f08acb1474938455b868e0e122aac0f700ca051a275c2d305a21bbcb71413f80ca04fa1d2d4c705810e8e19b81b126ca0ce21d0c3b526f908661888072809b15d410c804c873f12fc96a42bf805e158c628429b8cd619d43844183a536060c43e422380161a74350966683bf344c94e4149869a2e12094cd0d2b0d043e0878351069e2a32087cb9706a62922037c1330cb2563c9d1401da1ba43f200cc13d1c09004ea1f94488017002c2b28019002600740378222803b0074087839f0d060a6c1e690a680e3) (q (ReplayFast.packedGroup 6 0x8dc61580d30fc7087491540d390e2081c11b8a0b2596309458c80d30a7214dc68791e9096608ec10e87e319a930ae4378c25188525be24c8c9e90e308dc9658b1901a614e429b88711a2e47a493a4871846e282c965887101a611dc23f896e984b313411b4b199416012c62286cf046e482c069895d1a1d0b1610b82c49417282c11b86f3037221bc10e922b03b600341c88c07173a08dc33d831a941708dc10e81db001a301c437922b14160abc68e8d36941708dc10e81db001a301c43792cb24562c624a7c8c3190d08de06982370df6071c0e087011a02253c6998a0b1a360abc640886f26ea30bc16b8ce1274a0cf411e80c118b9282e11d823710de30bc0698d011416320401385370a7247a469380d1048231741ce8705039633246978ce10f222e2c6548c15842a203e2ba880f03b52e2e03c81d5008a2e2a4a7c2370382072c0e381b91849034e11b81cb038e06e40e080d3054a0a8c4a78c151a52034c1518237054a253c60a8c81009631142548972929f253c64e4c158cf60d0461540d3846e034c1538c151a363524a788d409857087437981b92991305606982a7046e072c0e381b9038230546998c2598ca34a2611c215183f4abc1d44c15982a034a60ed46501fa515260ac2a704ee1c140e5886f043a08ec91581db0f2200346038b9d0f5f012c62281c70e021b3c33d86330632154c98a40d38f5e034c438c86f183e090462780c118f1034e0eb82370096311443892cb1a4e0e74069886f26ea30bc120823b1a5e32a462e8cc919c2011401280791717191414449fb801a4d2a4a7d2cb1a651ebe11b8d1b2596321211bc04b188a1ebc11b894f19ba27ec63c82a919ca1b3ca7d867919e927ee01e84a914a1253e11b87af0096311414f829d18f2529467242378de606e416d91f10f5e071c380894f171627ec16a91630cf2324c437829f183a08da4fdc7af0e0a072c4fd8575042a076c006801103fa21dca5b49fb8f5e17fc0dc81c705b61bcc8f8870105ae458c14b86790022076c4fd8d709717253c3d7886f05b61bec0e381c10e020d04154829d18fa17fc5c58039047a076c19e821529592e2e60f80c1189d253e3d7886f0096311401e84a914a2253c14e8c2b1716030462c4b8b90de00f40258c45095229442009153002e0ffc6038c3d1a15253e01e9375009631142548a5103961c1412f82db0e02071c16b94a50de606e48f8886f195a341415a894f07fe17acb64494f9866030463047af90de1ebc0ee8b8b182a0a84155894f0482282c62c8cdd183b03046154a0b8096282c622494f85b600f438081c705ae21bc37d81c1129e341260ac2db171600f438081c70f5e077416b886f0df6070460a8d49053a345c4a7c0d9274a0cf411880212dee253a60acc4b19fa09040608c6e971706e40e3886f05b61c043d781dd05ae012c62286f30a7247c48b186852dee136424c8b8b173b312c6ad83cd1acd2e2e43782ad1633321c60f88c3879a32223d7c04b188a1ebc15682a10556230c9ba8ca5195a282e06c81992475230e38281cb18e6321410a85750476076c3c8880f801a07f23d7c705039633049ba82150aea32740ed82a9001a35245c581fc8f132dfc2878b8489af072c0e381b9038234a211bcd0504823162025c86f046e135c02584a116321e243d78a0b18911ebe4078b19046e135c025849f094221bc3c48c15173a1ebc4618c1d19160fbc64648c3901e17bc11b84d70a7221bc26f865b08d630eca5e88c31849307658c813d1a460fbc6924c159a66355c64e4b9d8f1221bc11b84d70096128424f8b191ac6282c3588d33027a3272505cc99027a34ba3c4c23709ae012c24f86f30df6142c36881b90942070429b93e7033a0ff450587890d6235d2505c04b0a16070411b84d7094206e429b93e7033a0fdc1fe880f1a26282a407c23709ae012c2508b1910de121c24f96f70a161bec37985390a7635746478d27187e04f440786d113f20ed4503480f846e135c0258487093e36043588d7e8f5f08dc26b804b093e1bcc37d850b0da21284b7b8b190a7214dc29d84e5180630541da8d211ace322415685ef18d6203c43c478980960ff411b84d7093e35da0f5c7ef10125242025c23709ae012c25181eb1ab62c6468f850b038e06e438087af054234249ba94a705ae1e223d7c1eb046e135c02584a31ab6122c6a78b191a3e30e423581c70e0214ec3d7937505ae32c45ce94a71a120ad4b6c87b4973b2c6468f850b037249348f38b67274a0ad468447af83d608dc26b804b094631421cac51d0a1e29320f5c86f046e135c02584a318720e540f54789a49a4e921cac04b26ea30e41ca83cd18450e561ca84d7046e012c2518c390a161bec37985390a761e241a086b50daa2e741da8b8c8f1330e42b696f71a3a012c26b8237091630e4120823b079a30fc6248c1d184a17bca7043958f12135c11b804b091630e43d782ab072a30fc61993750bde090411d8c2318923074612856d29c11ebe11b84d70096128c0f58c388f132c641ca886f185d0e561e68c38809721bc025404da3661f943d680cf0099012e02584d70a16333c25a8c391a720e541e68c1e872b2c641ca94b10f120ab414f8d168f1352c43c480cf079a30aa3c4c7af0f12135c23587590fca04148d98d57827a312a3d7c4d708d630ac68b813d16dd) (ReplayFast.packedGroup 6 0x359e23d8a709acb29c423f911c9ac7039c0104d618d3a157232ad36f0caa15726aecb6705de272a6adc0170069355e286851917f134266848e669aa3490c6d54d4f8e42256a6a5c48919a113ce27994ba9a9352ec293840c9a83037c92946cd8d9a14da69cc52d081534de23f847d222934ce32b86530ab934be961840c8a0f24a449285069a53167c29b4677a5761512336c66d0cee14da693c0e711253496af695751139348e30386a49a435b1412f4d1f855a3b5a68ec3ff1a37248c36b4d179c3242641e6909a9a27367c75d83cd1d791ed615a87b48993015c2644d0fa40a137a685c38b071a06d49904d09827a3e32682c7210da534060ff815d11de073267ec4d525a933d60de81b5033d33c6148855c99db439471883cd21b133a6325870499cb1c9469f4ce1802231e266ec43707853356b81838d0e521622667c0d90041332635886b720553306a5b82950256322265bc8f10da132c64948c72995b049cb4f89a49953239c2694ca5924a14120cec1bf036e067264ec2330b49326e494850099331bbc37f85ea992705f435b8a52991f1624412923c991b00ac3b087492a95071e1cd81c6991705b40e64c8991820b5c2b88588990f1adc35a91468ebf1d7c5c24c8584c609b458341c780f616542af81c68893087c915444789ca151c2a49469230a111a003c7ef101259e4003844899031934b224c51a01a3e6480c81d30ada314263ec92b0769314680d8c51202d31e6474829698e7167c1f644ff89fe1fda637d0bf213a1adc8604c6592da1c12630c9290a0d1e162af86b10f0a232262ec26304da2cc262cc379044614da628d00f089a404a2acc3990ab1313e068817b005607ac3ac8106906f17bc635480d8b2a51a22a7d1cd25fa47a2226c55f0b2a0e6c27285ef106e153c3fc880d089915662f7855f00f600ac2ca8558989b0ddc3958900989714dc368837906d5200e1f4850282cf059c2bdc16300411326264857a8f6f38cc1e690e68ebf09b4139826715862e9c58887b7024e1c642a2882b0ed2200c1a0838113965024441973f01d22d9c0bc875f275a294a401c80313951ede1398587174d17d6058843889db1c5c034820e88b70f0c22d94ba858703f4179871f069e5a2a024c69110f6209c40f91ed0736053c276882923ee1f2c41587bf06e21c5ca83818506560ca42fa93b900f603d40758887286646ac40880490f6e0b0c1434c49a4de101a622c44f2d5108d611a816726a9135e28f84d698870a846b44c3f80aa01440e64c3d893e327a61dd403025611a261cc2a72a9130de2bc971b23e530ce267812d022529c65388c331f1211e47af4c3388da11bc7b34a7194e23e42617d1f324520c3c8dc4c2b8d1a0d34b744c2585e6567a468c0ab0b762342351c1cf02be0d6c0cd45f98c621a8c2fc85fb0bce17a429b46a3a98a18c2025c04b0d4524ce0258932919f012c467429b80960a6a610c04b2c710206025808089fb012c27e4c0780965c5a5cec04b23252c6602595cc9417012cb1449c38096544a4bec04b2b691806025860092e7012cb02494f809659b248bc04b2a752406025953691f3012c8e948e98096245a461c04b27bd1ebe025890081bf012c06f457d809615f2384c04b240d1c1602588f88e03012c8d246fb8096476a379c04b232914ee02591908a73012c8c6453780961c220e6c04b0399135e386963288630d142189296876b192c342423780961a8c1e341c78bde15620e0c3270c65012e437804a8373154c2c640d3829e5bfa025c2370382034c617804b188a135c24c8d1f2dee0f3469040d3838211ac3d7804b188a071c29b8499090a127469c86fb2dee034c1058cfd129e082c32d8ce90416158c4a08cf081a714dc3d786fb2dee070432d86f30096311424e84991a7212140dc846b01a614e429d899d13322e741da8c891aba352c2b18c208df7535429b46f38382012c6228537093a12640e3813d190e5bdc4614537837208dc29b920311d114de0e381b901a633d40e5c20b1321071e29c8c4309be1ebc625804b188a07042428c3f0bde126461b8563093a34e423580d30cb601f431141b9846e1bcc0dc91f10e0a072c0e38587042a097c29b41c7846e071c380923d042a0b5a29bc0d3194633b20e0c6f3037208dc0e091f10e02071c9ba82d70f5e14e429b84db247a25ca29bc6f30a721c04b2841c18a72136411b87af01a61bec379853903821c0429b8685024e3634474961d138227144e18a0b1396491c6bd89bb29620d8419d4973846e135a3d7c97d12e625f40258c4529c608dc6bd8a0b0f5e23a2505c0d30a7214dc4e089c5087a270a3d7c03d07621eba4bec04b188a126c25287ae8e670e6c0e9807f0e6508de10e82368f5f5bdc58c423783b60034603922b2596012c6228705039608dc12f897d184a282c36794fb0f5d282e6128c4d038e1c045058c9b0631282e16d8a0b06c60c6a612c683163335446b04a0b8682034c0258c450a6e060c259853506ca55945bd497d846e076c01c922b2596012c62286fb038e1bcc29c81b903821c0429b819b072225f418d83130cf60b648f484b30da614d24bec6f303720e444be487196fa0ed45bc4237a456077411b86832c0508de6a892a481a7034c612823714161c140e5823b043a1e440ed800d262632da069cc2519ea07740e5870504be))) (q (ReplayFast.packedGroup 6 0xbf41758b5a9b274c4c00b8d92a69745a42d995d0a68719cc334870512e618da9a0c5fb0d8618da52ec5bd14b94cce71386b11c51474e0708298a31b1ca4a854d6f852e06946b742df91ae0be416f442d8b9610b254bc51b0a322a5a5e4d18d17920d345ff410f821e474c5bd532f97fa143c5fb4bb9823e2ee28c6c90514f935266a48406832b06ec8c6418f832a063c0e6532d8d2e5d6a6dac6ff1b690bb609382ed024e2ac41778990a64b247c98ac6ef07194c4614c967b1385359e0be91749acb3c7c81582a71ff1038606e80e094e33594538847d1acd4c36ab18996a60f558c55a52f993260b744cb52f5a5ba25d2176c30305d94bb61b181a2a5bb26444ca959513454b6617b96cca5933c842368f2881bf13fc06f52c187e212d24ead2fd23990b7e16f89d4959b235c1708acca5773c7480d82a71fed322e1bb838906b2322a95cd1591f854a9e17b82f105be273a952c23b1a1534961388d24a54756cc4cf52a18bfe18da94ecb7b13820bf455c4d298b3634a294dc3630e9d4a5e639951f129d4a4607b8146a42f485c017802d1ce14a06af98b92a10f48ac203445f88be421c940928586025922940d6b115c915f64a7857ca4fb10bc55f826b153d10be13182711619021e217842d27ae06d40e18086a4f71ca43279194a4ef0bc417b89e885db0bb44dc49f1a5f227c293aca73269228c2939c1c50ca935d61bd8d7484cb3bfc0bc8f8a84c30984132826f257149b69298182809b11fc0265207845e481a934c1cd04a62302624c55118912c4e26d91b9162651fa7cbcf971f363c2c15f8fa4a4cb15442c6525d84864974a2152639efa3bc40bc90ee84c3098453d52618dfe1be430585caa4bf40ac78f847f20394976b5a94ba89e7101c279840c8b17154c2c5525b88da452a925d24b2ac62b7a926c8dd0e11492e5698adf068e2bc27ffd4290c4617bc7ff5233836e066a7d8d2331f61491e1358aa0a48709c41318b54a46709c41318b529f633ec457e52298b9610ca911c5d104bd485e750802b1e41098695c82611475099695c8265146148265b084daa40f07dc2ae51f59a66247a873c46b21cd45fe418917f22f146561869730a31b06cc0cd445b8aa6116a62cc72718b10136153804c928311dc4a049458a2225124afc2a512bd25a61aa896891731c4445c47cd8e1a1f324a3c48f128d0afe23f82bea2b300b4953488b8aae222a88bd19523193116303915890071a7c622416982d2200a11ac0af0469229e38b927c825b04b4453489b8d36226a631c02718c51f3617787cca2071c549f847fd8ac21ff27f5c8d72b19184638a86109a570d2c6954fbb8cb24e2276ec26d01d92f2e0b18bca8f4b40c47f591191f76440c88b8edd21061e9412383990ada17c43cf5115a22a446423e8f60a3df527c8f451ed9ad647b2624c557189147b656f8267154d477e20383ed23b7148420651d5829a4ee2889c8ef05a9359e2388d672225474e5f7835514e90d9e1b091cd06cd2fb617d8beca3970bd41798a00a16f2de49a48b06a15b42b485b83cd1c4d46968558e25079a42d2267c601099d468611d96ca97972f2c19e519f8ae215cc27084df11ce134c229893e81c303840e65195844a08241028c26a31b089466f8207185932d62d08cb4a23b25d450a82f31435338667081da88bb0a4c22e829499e3248c8c64bcb846633c419d414982922da2442c88517951fde47384ce89f708f491a8636846f213c25f8237098a005c25a84fb0fed3d8e47d8f62a223248433d92769acb44746b2911114e1237646e84b6a3270ee493d40df81be301a8c8c9230a6d463639186d728ba49da8c2c57f0ae648141e140498a22012232ac6550a6d45ce4908708a2e31c8c36b516f87f214128b1c5c91fa945661988294a2af0ecc90c515592e618d217fc2f105fe049a8a9c6f90dad0e86090814507421d928a3ccb1129d377637b8ddca25717fc47d5127a3e615ccb1e83c8a23f548c085808ea20f2d848f9947ea13314dc27e860109f242624b0c96116c124964928502989f11c462750fda7ea287a047c1bb011e23ba873c4650305437608f94c2a167146c28c8a2893e3282cb2e855c88bf235c22f82f105f227c222fc12706060bfc4de411188be044284dc00b0da52a5e2868a969283009c4a050998b3e1a92846c84f0786003426a83b095770dec2ae8d3311d259c255bcabb15622a7c0568ab6a10f26444cb82f5134140fe56189a305f62c0246ec8dd096540e600a884ea01b258c4c64f37a01a0a841568f36a01b3e0c14f90909f7b34cc16a4f9983860b2412f4f91a44256fc2694f89a77e045a7b6c487193d2dbe23f8b6e9ed71c5c94085449b7f073caa14cad995a36fc17d92c89b7f36fc4da4f638b4a15727afc90123dd3c3670a908d079a421a771d62312ee04044d2497d8d8a25f276dc4b30306227275ec97b05c625e274fc9730c0212ca32fcdab0cbe3b8a72ec5fd1901392e37f86f10d09380e34e86a1125935862b9965c8df70de429b86fb1ac1071638181c509a137762d289269b6b1bdc6da4dc18a3a5dba6dfc2e3134d36d62d28d329b1b46e496a4d8b8c02494a6c0d5ed2aea27fa6bfc9730c6535ee02583c89aef082c1028dde8d9b1b1c3664d759a6614da6b8c05103fd35a62e4837d0e4e192c29b457d8afa07fa266c1a50999) (q (ReplayFast.packedGroup 6 0xb46ef8e47051e466c3c7878b10e21fac42282ab075a16bc734846b0d4e17e225dc2df046e117491e920509be4eb42f385e90b06090411e91e50976028404885e9247a4efc59e87b707023474bb589051bc6258a25dc3f31791117616f823710c6481426f87a485bf5c0c11b872b06b20b7c11d824103b2550c0da81b306ca4fe42eb845d240a5cc427584df1a665374a7d91cd0b26439c76d8d091aa24f4425d445d822e1cac9fc8377195a38fc22e85e713b61cac1bb8d7f09be13842c193db100614dc494898100ce27e4ac784d3081628348bb909893f3137c27083b3097e0f1c1e889fb0fea12d441695ac93034f9c4fc853f13020f54413840b1002455cac7480388d6175c4938ddd0b26200c1ea89f900ce36643fe93d119e127e69f3853f150226024edc72b06ee179c6bf8e3f0b063a5429b892909c211ac2eb93db13b6019c7048de71bfa4f3c6ce49dba7ce14fc4138801130248641d9958f121926064c089db137e56544fc4e9589be138426289271bba2a1440183f1121a4f9c0338de71bfa382c8de8d9c921b381c81e83cd2065117626f84e10e56466422e890c9d13019c9f34e3faa2e179c6bf8c211d1e38147cf90632002019c15082b513710b7e16f9396921b17ac486840c9bc7019c9e64d999b32091c6cd4cf19bb2091c6f547fd9bc6091c6fa4405880a38fa16fc4df240a0b7a2b5cd9f040e3a2211bc2370bae15ac9fa84e108d608ec9f895611d2a030470d93cf1bd10cce7d493cf066515ae1208236866737a41038f94846f0ccc11b93f509be13842f385e9048610dc2b5808d288a168c1f69365124e56fcaf5857304724d34269456b846e4fd4270846b0bae102c6028a4b0ad655840608f908ad73aec3138ebe866708dc85e84e109be32649a28243081a101c8ed8485011a52ec2e393910ad65a84a2185731796163c0ec8020846f0ccc7d587fd2726160c678823d046d1ea605a9742846f138423584df0bce17a404885d7014210dc1f9809b03a22f243d48d7f046e345c4b1973f120908de42789fb046d30168058df92032301480747fd8bae42ac8659015047a3f6467987fd1f670fcc85d4faba17a08f4270846b0bae43047eb8597214e4e1c7104f919c36367caa68e1e9d93189c7d547a9986a34b49ef8c2c86675c0c9f993f509c211ac1bb90390bce1cac1b28d7f06fe175c7c8820304760ccc1f893f11fbe42bc7d98ec921a63f742b195470f5251ca7efce951fbe030470d4fdfa46e4f443f38597108a3f6c4648fde9d2b367c75d8e9500524df29f8d00b20323a749e78fc286675c0c39591f1036a045c81c85e727e64fd48cd823b09c211ac26f81b306ee175c20593f11bba292c199958e9f23137c1ac836523e206cc1bb96470b1e195449385731f214fd67128ec5a02a030476253f384825c0a9f8d00b1bf240649efc0291f550cce42784c5002a14dc19993df1c36030475d53df8c4e55847d5cfab28f53afe764949b1d7d40e639591f103665c0c2f58c99233242f42e184e1048210348ef90392b1d4f46016947aa79f00b49bec59728f5023e0e1808ea4031e549004f33854a0abc7994acd81a2318a176cab515a20d2c57342df959a0b7c17643d795aa0f5a9b2c5a3011a32c432a4d0d8a3a3432895c62d0ab9436e04e8099123d39763d582e49ac3019c9e544cf9ac2157449384ce99bb180423047a5a1b61604895922b0f4933665618a150fa62aca3d2ccdd26ca000c86d85810e4e175c72e82b91c961a144a786490c9a192c9be85932e060d6414a920303b64e4c11d800d0022008c1e48cd922521e946c5818328f5397686d93cf0bce171c72e970522414f3e86d80030e4e16049a18c7d0b2611ac2eb81db27260034011919b109e44a459e865f28f6030471f5387805251ea7cdcf9b040a082c6ec4f9b9bfa08247cd4cdda1b6160466e912ba256179c9e79386a2571604393939f193217ac3d0967122561a129c3c72705721a144a7864b270e07ea9e7c5e703ba08943938669126625cc62c87d7122a364c34481c31262339a66ed0db1c4a48ac80a90cb0b021c9c85590bd0bce4f3c3428cdd0c954f3e00187270bae25cc9e789149cbb160439385eb2332397447d4cdd8b861c9c2eb83cd216a4f3c342864d19b94f3e0018669119e34a47ec8cf30ffa42ea86dd0db08be1cac9439397a72e15c42c750dba456163c2b991a48f6f1edc86d53cd815256aa9e5c99704ce263a9dfc43723094eb69028c9922420b5c2b995d2a72f117cb989365159b2b34176539595ca099c55653659aee4d929c9c03903b54e26084890aa70f08bc3eb537f9c523ecc10390189f53402c70d82071f510b96172937ca01b0f8429a478588de1e125e4c3790df61bdc7b188e90671258e4b1900d13e60d144f24905920a2f220b6c01702d94d0625493410e014df69539422a6f3168435242cb89560b2a9b9c57308694dbe2b98d7a919f233c9a15365a02a4d6670282091f3d006680a80191e554d5e272917ea6ab10cc05a931285630ac4808534f92021572264c2d309920b4225dc4bb1c7d1f5e2ba87d689ef005400b84f7009505b600a816d187d4be669982d2a5b359c43d04627805200bc6dd46218b3a168438045498c4e15243104acd959a26841718992959b0bec56652a7a5b24be2172d2a7269e26f417289b8a69f) (ReplayFast.packedGroup 6 0x388a4fcc9f920d5245e01e89169fef402480d82a51fed445e88b8f31055240aa88bc2ab055a3c7a887d25905f6519287eccb50602269287cca45060225e2875d557170143a6804901b055e3c72070c0e10525439e032933ca1c33f344369046a1a709ccba741f9a2d21b6c0fc41e183c255dc57f50bb9f16453c23b9148986707bc48546518ca230ca859cb3926922f92723c47d1c8d29ae1a583550a1e29aa302c605099542be0588432a1170de4149445188a212ca820c22d112540de82090371c15403e341900ea1073aec0a44e119c22420c1e6908aa13305b40fe507ba4862abc1358afea073438487583cd1c7106860d081a2a05f21fc98e88928ceb096433a825aa01f08742c8500d8a5e4bb23a0c7412429021ea2180869fcb11646934fdfae1a289a7eed0b321f93e6e7cd90f91f1e0a8c849445990fe11644494fd594821f044bc4893912609627cac2711f293d667ac8f2c9f572c0428e8a269f53491c5654f9b9f360abc153907a9f373ce41528f569f2f414477980c11cad3e5651d82631449198638b86609f2347fc12f4f599b9603047414f3581b648ea25ec4bd19453b6e9ec8471205d30ee2a991e91875068608980d703413b2608593889d7f06348cb4099813202740104ebb806e596ca6e80d7066d3ae65d3851d149d2f161a18a1894eb2dec5e2834914e929b6536827123253a565d2857f10fe4fac12c4443807a110c4424a71807a294219cc10f02920ce45384e4788f23d4271fcf5b08f6438216cd4a72476035416c4df186720522693c259037a070c69349e5837a277e0da819a910b096c43f82590dfe1be444980d913bd0796970834306a227920a4c14903ca0ee444241f9a3e607e47ea8051086905261dc814903c937b6508851d1315253638b87110e36306a058c0b11299064e8f791cc831b064c0c681cc9bcb003ca254607a74a459c30393dc91df23bc16c4de38d2e489a6efc29318420a5407084232cf5376e30092569aa33544b9c4dd3a36254aa6e8cb970a1e2e426d9d54f17de0d0c5e74d519b6611e46a84db3a4b644626c2c50d0a322e8a32ac6ef0ca935ee4dd89cb068e26f219cd49f01ca0ce419b86052b6d1d1e3a38f588cab1bdc37f86549af30394a4f91cc9ac30a54b3d8c209aa311bc8874d1d949e2e9c1a68b7299e3049c4df830116f132d65838b3705f626aa602cab3142a0d1455a4bdfab0236140934bc98b2e16547f24a81a39e54842ae465f8cbe40224fcc9f9055a0a8479a49f993f23d6a500c017286927e614f907e9303128c31a4905879a3672446c3cd21d1218e47886d29007127420647a9881a403420347a581b2270a2b5ca0113d20bd44e044fd9246474225dc4c109f90ccea2182428173005c05c80e085db570486986b5219d08de19a9378841308dc39385870b0208241bd87ab1182193c8ca920510c606ec0d9812b0d0a13646bd82bf0b86171c2f388fb051a0ccc176824103b6003c8ef42ed91f6179c2c396f3130233b425d838105d90cce11b820906f61eac32788c102560afc2f38581036606ec9028d7b15210afe3938c591385082611b858704120ddc1728802841308dc2c3820905ca223415f85e712090afe11b85870f4a19bc15f820905ca22341a088630b021c9c2eb8b9d0e0a24a46228333260e4c340338e2b2ac6383457382a70e224dda15fc2370b0e08241728863203622342eb900b0482480c11d8f1d08fe4fc2104c2370b0e1ea439391f1036a045c0e7888d10c616042eb87a50cde082415f856b0bce316438292f513b60b845628a172b2a2b3a4edcac315662314463935d142915ae2f591e106b24bd40338e5b1bb6480c11d8dc51bda0ab42b542bfa406076c1ac96c3057d082611b85870f4a19bc3d4872723e2073c44688630b02276c2f38b9d18b21c14622820925ea019c7058dd11bee0ad41508ab08413480c10449db8b0e1c9c2f5919915224abca8e47a9846e1c9c8f881cf111a218c2c085870bae1e9433787a9120a179c5ce8c590e0a24a419992f500ce386c7148e2b2336480c0ed823b1b76003c23f8cb11d9115ae1238a9e86674dfc120920303b608ec2b58011066611ac6038bde920b090415847a98b0e1e9433785810bae40442f38b9d0e0a24a462287a924064aea446c2370b0e5c0c17288630b021c9c3d2866f120a26042f38c590e0a14dc44689db2722045c40e9625037a06d40e18915141613649c9865f2e4a464a4edd39303b632d4121488d8b021c9c2c387a50cde14dc4948c590bae4dfc9c9920303b6090c00785a1047224549c8860129762f7c4468f909303161c9c982b0920b161c3d2866f2e060b9443185810e4e40648048df920361acc80885e718b21c146108ff7054a21c60348ac290c7161c33c87a49007445c1be837719be358461642df88fe51ea15fcf9b04160afa104cf9b1f2e082416f47a9a032402c6fc901b1fee00a42f88739202e14d41f884852016406c80984731809197e75c80c11c3117e681590290d62409a098c1310f5112ee548820b040a376a22ec067132d0afe1028db31ba60afc6f242df9c1637dc15f8db6846f0b7c11b845d247a481426f82030bae4eb425d8803167a44a432f85f9080a1584060823b1bbe37c46bc828890074efc91e45f98bd248f41bd82b30bae2cf489487b70cbe10142b083810182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcce04890a50bda30d485181650dfa1bd41be8377047a090436a86b504a2328c1998d911a220a946a1433386f20df41bb851d066648446a386b11a890cce19990d28d6b1bd437e86d506f20df467d8cdb19ee330c67184790d6a0c7c4af8bd710762caaa52c31f1655528e18f8b04a14b329c00150a3a14600dc0ed50a38e0e1bd485141658e0e1bd49018165214717ac1fe93f282cb059400142ed85da429485086b1214552862508074a93b2e141b48a44922f0de40d881bd02be245a5d0c02d174152660be847b18e300bc63851af848208f48048fc3235e4062a4bc5cf0bfa23eaa49c0a110f9181e0af8607066d491e06b9246a6a7158c3125097ad72360a45fc0d9117e4e9284ad0952c4e285284ac0f72d3142468e682d2a11f16842638705125208dc7de5089800a010c113824503f941fe915907790de1bca163c6ef058e31e2423c729061a211a433d35310cd19562f794ec899719542655007893e00ea2a4d1b3055a15243f44fd3811e36d416b4fa78c0e529a79dc2151a99085e10b8d4c9d6f15cca2f4e17827a25e2379c591250e0822231c57301b650e425f84630d365b6c20f86f2997332e412094931d6d32e683f908f20ee524c75b8039047a425c8038fd3070221bc9c982151f4e091c79d8cb91c2e422420090950db21adc59c4e17a9263adc11e9393042a423c83b90071fa63e9c1238f3b1c2e424279dc3ab236213ac6564e17a9263adc9c983a727e6401c11e821510de41fc01c8cb901420ffc36c84bc9973385c8479077200e0e044428f3b055232e2a49d49310de385aa49c0c1200d424e2538c9ea11f21bc70b821d245642241e6908f27aa424aa23c21d03b54f5610e857329251d1603c87990e8a2114a238097069a335a61fcc3f2c2d4d3e346834d2df118c633c849b1a3618c2972c03d285d3d3e03d954508824db2799cf332e023d3a8f3d20523e615a287ecb6926322dfa199c0a10666102a65ad0fd196a0bd417989b4a1b7436c8ae82d6a397193c86d915d11812fb697292148ad715ac8f391cb17d9479e093830116f514ce390858510c514c68f3934f06d214c4390858511e24f52298c5330b124d3c1b480a10a6224dc8ad915d2a5a042408584ab043e24fc121808d1a7114c6298952ca92318a449641238dde048aa47c69504714fae1b493eaa46706fc919534f86d2028490193ea9a371b243618973269d1cc67de81ff041114ce3918369014214cc9f58d1b24050efe39883bea91b16bc7975483a4064fce10e93f2a90301cc10452b98da21a54349892c9d3b406474e92b9201551f68c2947ea8e719f49e9546fa856110466b545d8dea1bf436a53b5834a503c9da5289829e4a22a2cc7df07052596388896528a706b49e34edd85fa3b721c3c11f05c2559a137c26f05fa0e1aa25c7db0ed2512609093bca88b21bc702425d815216f4135825ca87f1c6caf348439086050aa1ec48b285d50ce8ce84a32b5d508e16985ff0ab908a62cb82289cbb397422f4a559c9659520a2c2f7028909a61348a55112d32a63268ca8a83b292c20651538de2454a672c36519c9506ea0d851d0a222bd42278afaa8372884514844f1a1950461ea92f0a7ff31a465153f3842a087c10453f18d6e16c29f6d39108714fae29981a281cf06f407350f782422592768c49d0942102a132ced127da0992768cf571da205ec87b53df8dd255b2304c5770c11350625883fb0965130e2618d40a7bb1ad46649068a7b741943599066846f23a411b8536a79f00940158db682cb059433c94c4a79b19e4a96458b8b1618d28d4c84f16792a7654e8a26a1a3351c23f8c828e9b0ad43a64d7d9afa46e2226c56d0899433ea4191a89fb741d47ed90d112be433a493d2711569134e49384d29bcf379c70453bf9cde0abc6e64f69879a3da25c1c6f5170524762af891ca75b50d489053978c5e4eea9c4d43516794e1e4b6940ca6ff1bbc37b91d709521b4a926c67b24994de652c8dc0a6cb1fec5c0534d8a5a1a64b0040e78386039c058531da04e419c832900312be3f32986cad704d62a8a983c2c711f14c0e27b83caa5c31c442a24dc19b825bc26f3cde71bf6382c4af8df688a7006c22987f6899b4e8c266527383da4e42845c7fb16f531e68458c78a4b73cb480182a720cd495e825906709ca4172923c18b021943fe3448d7104b50e661cb839921fd490e8878ca28c0b249c3029272a47f098c59b52279cb6358e77b80c120a9333615a8ccc9797006c5e5823882bb05746b1457b866e51f42bd4405880a40c290cce6520bd2a861338aa09ccb39940608efe990b3214b5e50f9a1f2049a8ffc0c11cf93b4e71a80c11da547a65598ac3068e2ad26e8c08f118136166c28dd0a01b0becb164981814240320b2c679130104460b2811086b70d6c98151db895258da6cac35d1b29455e3869752998317fc660511f8386447a6eec6ff1bb93386a0d8ce089f7090427d508d8ae642324bec6cb12f91136237844c971700945c5509b8e42426a54bca9729452a762888af88a9320fc2a44a95a2ae2a742878a94a3630e34a66838aa32b4b147d8519380f250ac91f8226a2ef042c0848020a2af14742888c18a29332b4135958aa25307b490246538aa6194cb3851198ba21e4287ed0fd024d445e84f90cd054a41ca874d11721d141ae7158e1b08e6) (ReplayFast.packedGroup 6 0x31360608ef4862b08749c982430d064f541939647062a0c6c1ac8365063258243524315a88e08743418591064e54fcb238cd727aa48ac4378c4d062a35d42f4912291634adc4588d351a35070633d821d038135fe2f485e71afd0b1e16385ff12ba1b24361853711f63d7a6b9c21d27263c044378e670883030483042298b2a01ec8c384411ae501fe18f807f04513b5676a817d02f23c1276aced502f643ea646cc8d10913bfe06890ce9d7717c495f4eb9881a102c21b94ba977304845dc4dab9c6605e46d54e87a17611f4238914a9a6f2ce41318ae69817445469b847b229d2476359855f18151896312854d123937ce2b08ba09bbb3da46e246258abe1894956923699af08742c74cbd8d66157c2cb8cd7108246243d685f11979373e2ba887e9b4b21bc6db4da391e21b5a6c9c6f907f25afca8f4797899a153a0f3c79703cd037e0df80de9ab700fca3045158a2a4a22229c01108a534f669e8d5a8f5f05943d742c78dfe0b1a1aec35d2df90e661cd839886730d0419c4d7b9b261e82645c363191512ee25d8d8a81bf06c406f49f186fa49a20e2c1c513e135c61018f948aab0bdc2aa4d5ba682476a688c52901424a6a127c00b2c01046641391fd10660dd43c0824f02324dea666c62f2c0133266d18daf293636923adc75b01892f4e235926c97873e3c431c86f1b9e3cc4431823d17a5218e6648f6710de373c7988bc3079a3dc474a886317a70304743486390de373c6648f6717a60f347b885730b1219fc6e78cc91ece3cc41e68f710ae62f4c1208f5b10c61d5405084bc978733247b38bd30b1a15cc5e14cc99f060ff4743886f1b9e03047984bd39e622f4c743886f0182373a5e9cbd307fa3e0a5e9cf9317a63de4798886f1b9e175c7b38561238a08f44208f1923121fbc1e68f471ee253ac207857f1e212f4e1f98f8297870f347b84a6b87e21b6a4a6cefb097e3bfa0f2c1e51af524f6345850f25a5216e64f93f29087128caad477f83860b546b846ed82921b561158ca28d6b239c26945f98df254aca8f4509a6260822254cff11be60f347f64443a4c210d21d1c71112e108062e793730b11050e2fc93dd27b5020609782d0806f3fe481582a120110006120823d27260004a7381430956110c20086d9094200dc25487550102028491d8ebb294e0fdc22b92cb26ea1b520a1c2010286036c35a4201806e539c11e819707f2127491d83ff040237742294201a476356c4fd93ac828702841208001047a00dc9c984a902861d54040923b01ae4b2c4fd915f074650cc8d89687256a142410086d58daa4094376901720063e841908ccc8ddb2a543768a6b07291bb69f38bd324a20bec6ae46d5a292432484f90cb1fb241cc67986b7294912a618592491ada529c2544143848208f400084431f4e050a221c443236112a618593152225050ea738241000208f423593930eaa02040a1931d229212a49658fda89534b2c850414381d20244120823d01024e4c000875529ce11ac050814309521b547fc92cb10b51b569658cb2895302049c9824100021d548a486d9014203a44a684a928124f9a254c2410002028491d80d70a0a1bb4965838c82871b6425481270e2e3ae4ae5882b105a1da43a986d5018a06b40548cad0286269236ad727229209ac49e8b028953049c98e97272292210c08f8b0304d62d8a190d02720060c7c7e642ed8efe40c2000d2cb04820bb419080a1233a409403a84ab095211ac6b68241047a3aeca538037029218bc9bf9113247a1b547e192512016405c8d78561108221248c487eb045200041d6477f88da415a36acbc320090c860508037048208f41768d110daa1dfc81590091ff20a847e28081012203a442d811501b6408c190847308de4834200902686432db45bd8b9314920c8438e96d70709216e120902b0be2402415090290abe08f47e2846b204a4b0c2509027203a332442d93528eff15ec3bf89fa9a231b5411e82411a221dfc75d4d1184823f3c9dd8d109f9f3444120944f0db1364648b8336978740647e7829d063e049ca1d8b588a1324a48b7850885db020417680a1047a090403a8bc3277618b49ba887e9787364411e803726ea22148ce8bc29b234e4c03a823d25de00dc91e93750b0a221440e892a978708f41208bc29a2302840a44cb39fee31a614e82ab197120ee39386848103028412092cb2e061b5411e8165247627ec06a80d710764dd48f293b3247a31a40e8808098d30904b81823d0b8e10dcb48908310de0824653909e9787420c84f483ba476035c06a89fb04824b2cb81823d02ca1c9c8cd81d101024dd48f242ed85da1b5606c86b5814248ea176c129048203a435a80a110761b5492c821524860bb4306946524764eccb64811f0c862f0a319d4c50c652f0ea3292590e2e515a176c6d905da094236ac83b01421b545e14bd7a3ae454c3824bc3848201d491d938701aa12f4673895fa7fe427a41dc21d02511b560508d6d13f61ad40948ca3048200dc01080d500ea128c9dd8251043a0bb46348ce7221d1ad60cb8cb3032e01d40cb82410d6a4eec25e46b58482142c65186b50daa4eec12846d5a4b24034a3246b5893a04a45e183f9047a087472582b90b4a192c305892c866733ec2398cee82cb09041998165093a000a0b2c3331786065c0b286fd0dea06fc1fc86d32b25)) (q (ReplayFast.packedGroup 6 0x1aee03395f08d5f0c2cb7d46539056219438a95c48c4b32544ac461f80061c8c8c845f782421c7c96f428b80220a2c88945eda5a21aea2bcc0031201151eb698b068a3f09240a444cd87c210d21bec48501c90dee2af85f12ae10de615786b30c490dde2fe8d4a867b0abc48e42318462008219bc90f03e608ca199c1b9244604a2191c5c727ae4d52143cf55050e3d442248dbd1e3e0ff40608e76863f157411c869d17950a1e14383a700ba0f347a98f571eaa15cc26393d51e7a0c7c1048c890b123c7c1d593ed27fd0c7e00193d50ae6085479d857925aa5bbc943916923e617a42628689211e2e7214ec47917850a1e4378dbc850b00fca6e427d93960d4c4bc427b845640ba134c27326bd08ce119823123e909261158337037a219a11ac3ff0485058e1158235067a058c0ec8021044b07bc4494037996600da102c89d12ea06fe0808990836f024c397419d80f652aa03fc3ef0869000e03f844904d2081403f80410dfa0de40db81bf06ee000c65394631eda14140ce945d033e052413e822527cd067610286fd0e0e1bd438183770482067462542259862346409e8c82840b081403f84990005081664f807e83c705eca3741658c86198203fc24900fe05940f1823d044a09ec13494751a320814681427b844a317c641837d06f2510c69d8c3506ee09a468c8d45040a1654681947721a2351c9e882ad2e8108961be8379288608940ee828504f609a4266837906f60df41bb8149194634e460e93ff18fd0a161be837928860de41be837729060a142988ca304a20d2c1a894d724210a161bc8377029234e403a41e3848602442f6833282cb01fc1248cc306fa0de4a218ceb19c630d4112828502ca3154016807b03c605bc04b87430e961eb43f7884b28ea09a466d8cdf19f20ad414e85952cf2461c14384e319f6509467741e3850a4b2c6718285044a337ca3a81e319b50a1613d886f04d2337c63b8c27027a338c37e83790dea0ddc4b18b830da614b4b6a800284f70284919407f80fe33e4142827b00fe08941238269192e187c696428580fe09246a2427b849205949b0407f8442092403f8165048501fe1348221049208941bd837d00fe091c13d80910bda0a146418d191a060ad414f8b02850b0894123837906fa0a1463f8cff0546528a142c22506f60df41bb83810c3e2c5415a8c7a80ff09241bc837b06ee31dc6718cdf10de0aa403f8c2719b604f4172923d0b5614cc0f2407f8442338c61a8561044a0c7c15a80cf050a526412187b119ee1e641fc807f19d509ee1218249986a08940ee824904f609a4120823b064613369f99480866709a46628205198d0c8e134837b06fa0ddc651946527fe316c63f8cc71a5a03f407b9158840b08941bd837d06ee081415a96c927e60aee5508ac684f7092463b8341044a077413d8cdb04d2337c437829f056a0824266427b986a0de41bb8cab28ee33bc1998cfb01a2158c8d987e9107e09ec6389427169909ee1568cdf04d30874a10424984f651d466d8341044a4b2c9018cdf27e60ad4266822502ca09ec62a8cf92406080ca3a8cdb2596337c15a823b198621bc613804503ce30d42b083970b2e0aec03c93f3005a0d0438382a119f634f4134824919ed079e0f3953c84f70594a3a8c35072e08941bd837d06ee4b2c901886f04764fccb648ca30a3e0c8c13d82b5018230a213dc22519fe331c13d8c2c8a3f0894a388c5686db0a243ce91890e921fac420877d075a147c2d8427b84f62e2a191c2251aaa345213ec37906ee51740a48d4284d30dec1bb8bb28493089412481d306f20db41bd837704d22eac191827d23161cbc3579182899b0dec1be837716062d6c1348b6285bf165c16f44418aea4b621abc8fb0b92194c8b14315854250a20c9c4cd03250b161628e6a858f14bc64f42c5a0ca0304782426183b60044a5b422792f2019450a41c9893651ca08bc117043a48ac9c98edf10de390c0609034822f21bc10e9393088236bc69a8315288e008c0068e09022e08ec6fa8079039219ec733942b17421d0c2a39189044e091498987fc839321bc10e9393088236bc08b823b1bea01e469a83151cde158c23f8ba0822f21bc2208e09043a4e4c69a8315259638dc0e48e6f277e11fc1308117142a098c13682711cb228ac5228a4f0bce17a469f411793ca045c918927d26424fe208bd363022e3212130cd35062a511c011800d10de0ea416282b31d7638520e4c21d2726090c220886f1c6e38246238d35062a511c0118011259619ec73385f704c2385406782a3020e1d743ea81c9058e4d8c18d42c7858e28520e4c67b043a4e4c1219447001e48ac965914d11620722163cc4704da39641ab86a71afd098616394b712ba068c13045f78cf6399c71b8ccb093612240d18e610bee3854a5b895d04c308ac19a835d22e209822fbc2a30bee4afc09388b31429332e33d93d31996385429882a31491399e23584750c6a17f4730444188824f5410e9393245621bc1e68a8501823b9a0e4c1c922a60c6c90e8ce5117a523a220c21d2726110478041c1838235ce1b2831a9a6b21bc9658dcd043a48ac69a8f649163087433d88b09a6b34d47c64315a5960c547c6821d259621bc6e6922b1eca34d69ea83cd1edd0c566b9821d27260c5411d8ed50d064f5410e84df00de0c6218ac3151ae5) (q (ReplayFast.packedGroup 6 0x31fc31c49478cf24a4c68394c50c611b2ea4193cc8caf03944a3430384e21c5c032830328a64f8a2d5d19b18e510b69ca826d247d0d9e602836714360d245684367869e2f12088c0f7069e0a1a05cc6cf0d8a02e46668c9f048217fc365842d129e172c1b08111081502e62ff80b90c6a16ac1b094d106cd16ae1208c3d0d9e102c33c86cb085a17fc26f84e10cb24fa44318bab218d044636786cb0bfe0a64b948110885b0d842d542cf87c610b205cc5ff06c20a545508863017208ec4a68db4817317fc1b082951542218c16786cb0d8a35d432b8531103a02e41b281d09543195c2ff83610532006c367972915412c264c5897f05ea25e232bc5ff06c21b2c36288fb10c60a5432b896792ce0fbc11d8f62954309042e5951f087210224e4c17b1e4d044600d9297022125361f18d328eb702a43ad48f1883e0f0a431c6cb0d8a14da3f8c0a127d51fb639092b88f6b094c55044c59242253a25ccedb25924f62223ce471c7d0f7e88a8c0b053a3e2a1e7c71b2baa3e1a0f1c7ed079e078c43793d527e61bca0f1c5730bce17a42eb8ca707fa11248cd884f2db615fcb12800d002a005c25c84bf098a518c1d885370df632dc235936b0f6a078c3f8844700f6165443187430e9646243f7884b07be23c4a35953d24ae091c7e048f190e63fd2431c86301823f2a431c025285603040bd8f288fe3175c3f88efd1d1a3aa474b86b1048e019c4db47f189ca001c42088c91d5e3a4c74d824722fd078e0f18d9d1b3636649ab8da883c7111c7318dc71bde157c358802b03c5111e2ca84e5088e001c8dd47b5898a12fc25c93d5123e272443187f11cda389c7098de11b961ed472f486389723a0c4a68f071d223b1c75a87b5855a1ed23f8c7f1018241623f8c0c12006419c92d8fa10f6a405a312c95d0ab90f3e2b985e9233655442bf83cf07fa2c221e7c5e70bd2466cb6d84c50a6e12fc427801500860034b1285732aa21fb41d9840b194e518c37d88f112524dac58b8625079e1fc43fa8801105a4ff485992ed2ae62a52312cb170d62218c8998eed1fe600ac1ce80d102f6189258bce4d1dd6030482347ed8ae60fbc6c787ed1613335c1044aa78ae63204b6d4a35891235624d7c215250d23e697480748f7b0e9c206476b81b6516a27ac49d0c0230cc93384c109ea14da274d17b09d11d9603393472652050230fcdb316f62db41a38b9685830b0430f876b0f7a1ca49fc87650582187c3b58b090e524fe451a87bd168e0d5403a89af01ee0a1c1ac8b25154e21bc03292771b761dd4186811f162d1ef630f82c10ed65bec1b2831122222a9c1388b428ed747b42c39454858326bc160876b165e0bcc584476b8ed60b044d7861f16120bdc1ec8aa68ed7187c39482c105b64acc3b28aa724ee2c223b2ca35168e26bc30f851d245e20a43aa91f716120d646418b24858326bc30f80671956572c5a1858700e6381430f89af00ce25945a380ed165e32acae58b430b0e01cc2a286df2916331c58b811f27061d943b587bd0ea60b049208b3b0b8e23e459282791611331e1868df89957019c415882d0ed21d4c9c74b4599a617aa5a0c2db25d122ce30a80f71785187e5a289af00ce32ac59d8cc709c222cc38b85450e7a038c553882b1066334c58b88190fc2573c5a093a30cb22c248c2861f06162d1c4508b2e995732ac663cb43168a26bc270806717ba0ecc663852316824e8c58b4cc7aabe0bec5844cab886e32aa459cb4509da0ecc4598b1700d21c5c4d784e10606468c9d18b40995732ac395919899572d145978cab2e262c22655cb2f0b8e5a446554cc590de2cf2661ccc313a20b744e04cc385e60b9c5af4cb384760962655cb0906a22d1a64bcb9329be303a641c34923a931fe3918c2698f707dca014b4d8abe2d32477cd6d11dd31de0a6832898e34774194814d1511319674390bb178611bc7c24c5f81ee0a1a62dc60d0db1000e0018d7e97af000c5eb44638006118a62bc0031a3518c600186308997000c2654c3f800630fa261c003098508de001823681c3000c0704c5580064c0a625c0032499311e0018d60986b000c84c4c338006376a618c0031d7d0636001818c985b000c6ef44bb800612ea15fc003057d1e9600187a4899f000c2674c2980063372613c00322a930860019342981b000c6c54c078006474a5e5c00326dd05b6001816c89ef000c27b48cf8006233a310c0030c41063e001818e9757000c694457d800615f25cec00322e51b3600186cc92fb000c4be4b8380063a7a336c0030cd92c660018c64958f000c6744aa180063402025c003009524ce00189328537000c14d4a9780063082505c003180d27960018b9c9393000c58c49c38006282a4b9c00313851806001860092bb000c4b948e9800623a2384c0030e111c1600187048e03000c380453b800614ea29cc0030a7114de0018536839b000c0e6450983b648ac006850892b342c4189491d90de448212ac00304aa24ca487ca970a22146c28e8c0c9203147491791f90d5122c614f8cb8853b11ec14e48678c322f0a088c01b139218d408883ec8173000c988801b01711ff61a482868fab0f8436d47b1a5ce44823bec2a3054a2f0a3aed3df27351d26007801b0df91c0e00787028e0f08440ec827a8e07006c82046fd986624ba37ac4d51af91b4e26a864d2789) (ReplayFast.packedGroup 6 0x452237c68304111046413882d0f961d4c19581a9018d0fd65358438867f0f34791432fadc217f4aec41bfa12a25d40df899a85a34dac11b8f8883f7000c9c9408183f635ec55d40598e4e082404080590dee15f2162c0032455040e2c08727129e24a432787050006168411b89150c0246b489392d51f210206001872704121a14003c933186d000e0818081000e000c10a85830b0e4fcc2248041193e087424a84a7095613f4162823b27ea0b4491e8703063f20748fa42c5a7ea48f41628fd285a3010422485d704860c7c8ae82d127ea48f486d82330c050b46168923d2196431486490cd222e1e1218fd4a71ada043406b93b3063e0cfc91e8149213d040e39585870206001c0408003042a4fcc224821d1b7e47c496394a703660b441974103800e1cac00182150b063e7c83093f3193e08746df84a7095640548f894a720be418c65b81b320020b4435882a1056a2d9a040c00100074fcc0408103042a087442d83af0b0e000c64c8cd30b06001c04d891f191e42f2040d3f30892040c00180072a29000e9f985830b0e040c66985e907f6001c42d8003096218041f783af086e0fd410e91852746153c10a80812766141c23443f587f617a400183ef08920ff410e8103000e39940038583196e161c9fa923d1b7e47c40d88c6127ce2a545508d0905f635743588e68865f4fd491e8cad071a08ec74741eba2c210fc1568f58800717a42c3810319a625741fd85830006248c4b386d683c708ec1c64103800e3cac9f98449193e0874235801903c61294249905f20ae040c1fe904e8207034470280271d5605ec081875903d64114162c3ef2a2d078e0038f2b27e6112470282151f3e087480a8019193e418483182ad03c6417c27e86b11395078e235840107ea1234755904520ae0e6c03d8acc838f0ffc82f4107817253ea004c5570c09001e9f98007074e087c2c385830bae041c4b782c50bd2179c1fe83ef03c60024653821d193e0854235849f065e104479690471d5a3e8482c9067207a009c0e344119eb210fc20880c11dd510462af8027238a21243b09161055a04f408280d1162d0cbe6e58dad1c9a39b472f8de10ab23922162c96f020e001c653821f058a401c01d84871cae08741fb803b08d6175c7bf9139228a42fc897802701a2157c156813d0b2a16b45e88104858b087c003896f1f2d041e003821f0b0e041c162849909c1041e00383fd0802450a003c0070076121c28583f707fa4d14280846f0c1a13f40838e890142001e237800708fa142c30684fd020e104422286b1065e121c0338a02865f11bc0838411088a001c10f85d7065e1e14156821d056111166269052865f041c003846f0822142c20484ff268a326430684fd043e161c2c1821d056204f428584df141251f4222952b0a0a503c1f381b10aba550c305972112c60cbc0bd8ece888b12ec9f3441188de001c083850b0c1a13f42c385830bd2179c1f784370012326c208821d088a04f426f93e728fa12ee6df923c888b3b0c06090128823161cadd800701a211bc2f781070b06142c2f485e700120fbc64d847d0c1a13f422588110ec63a24013816f00ce040a004c487088a12ea003c1070a16329c2c18007090e00ec1d884c1002217a42f384ba800f142c237860d09fa329c2c385830bae1374235800907fa0fdc64d8f27168a3dec7c08f730e561ac4464878509ca2fe44208c1905ea557c003400989ba11ac285846f0c1a13f40838ca7074e161c2c184c107de10dc64d84111e523cbc7388f250bde078c358855f0b2a13940048f23076e300a208c5830a16326c30684fd194e0e9c2c385d7018202fc7428e7f1cf6078c35888c909ca39e44208c191806001c208938c898347fc793446f8a16329c2c3846f09822f0a237c4dd020e009c28583a7043e161c101846b093e121c237880d07fa087410a8935018223cc7848efd1dda3a4c09e81e301a20114774856d0e663a6c402817d04763b5a402c4e501a2009c08187590f0e1fbc003828f100a0f6a49ac0271d5e4174825901b1f4a05ec1ce80d100f604f40e980451581203610f849f090e142c23784090b06326c89d913109ca087486180a1048251e487a446f87ee0fbc9134107843e329c540810707fa20342378dc4901b087c72d446f843e041c1fe83f70076121c72c821d0bae394c4648841101217bc3c28c6b055a387a083ca81194e087c0838dcd1cde36bc72c83ef1c9e08747b68e291cc20ab462741079502329c10f85d7126a041c10e8c9f1eda11ac7318dc71c4623240bd82ad1919041e653880d194e11bc10e8106901b2f0c4648dc510820fbc3f7880d1b85041e0bd802b01a2041c597894d167707ac3a18cbe965f00ac0bd86b10abe46dc156946f1c322c9611d8de8820f0344015817b189e041c3b0885f129a1ac45a6494d9ca20fbc72d4935994e365c6d8821d1eda367c6d482ad0f09130624f900728c624d4006800f09822532540c49f09b9282e72d86b11cb113fe1f28a8089bb161c27044c18b0e179c2e3951d0812547c5da84dc897712ec6068a0b18c2130427f4935890e0ec400885870b0624d4a4b8caf09821c8c4318da288df11bc2388bc2962f41640608efa9503161c10f91990e56326410e82150082247c91e82b094230f9c64d4a09942237b42878a8114112a867449218929b)))) (q (q (ReplayFast.packedGroup 6 0x414490590208eb340b4826886f1c0241542b1875915221ebe2b9856c8eb3196c341894120210c1e16882151f390b467fe829f019e080c15a821f1c02000c013813d05a21d643e28105060e11ac32d8c9f2981144e03a9511053904e60d381390309116e31c961517850ade15b883886af0aac1548bc286470eac6859148859b0b344378e24859b42f4762823d1f66432c7ec859706463cec80a8cf3059a42ac2b080291d8a20c48bf879d23120ffc3f5884121920eb428985b0864701740018058859b3b141fe90bc8593116c9374059a456389485583cd059242f485a85e700b21bca164c3cd25ce42d20ffc9c117262ae438d90e680ab0b2410a907f0aea015410a81ff059a5c7c16483230366070c4378133262606ec91593930b1a50d41ab80af0d1211f411d819b0a3e345a191c57500aa085498982c91e76040c26381c303661a243d785c901aa1ec40ff8133045a08bc3da87d5273e0c8c20691df16251f562ba85e9086e451c26f47b59da213623d8d313194e00fc081890b1ab629522acc7d508710956a8882731b01073612a862b223106460c581910399084e4e48ea6835f15442b640dda6722e041b79129173207b44e381210426293c9c880dd25de2e24110822b01562dccb68814d0ab206bc36e94588f0b57b43b1c075050d084e06e82128e6714c45d34213a6722e044e39129173214c49778ba704562dcc1a3944b10b903769398b8901564ce45c092ef04562dcc8948b99044207b43998531174e0d1c8758213024e05643d588c1173e473406e85291ba51cce9398b8901564ce45c092ef04562dcc8948b99044207b452796d1029a084e5c0836f138e43ac0908127035e1eac3e882128d93099c1c246a597022fd4583464b80ce26f230dd2210af11816055873e8c0715e42b645fb8e42086a2f6c0692cc106de01580f3036d16b64f2856c8b1f056499d4589a8aa49646518c1d10cd160e29b833112e515f600b92528adb163c0018588810f4f5c0434565a1e61ac4878454b9c062792168c7870f5a152c9e0418d8d0602ba081c00320fe02be2e487270006160408180af18fa1594327894f18b220ec2d0868923ca24c43bf40af8b02000c2e48709015e0c3487f85a125960b42057c5c90e1219c462c8b9d020607ec0018727015e3c0c2d0818d122915660a681af0fa20caa0c6d22b24062e0a057c5c90e12040c0fd818d0e6e3b2416885a10d1206f40da80af02b50b462e4867b02064e7c39389150c0235020c6c0030625040e2e487270ada1c242c08003020643fc2d089150c0219c462c8b9d1252088433d886f031a584c29a890f00ea319444e82d1001201a470342d195a62bc466c8a1f2e3a2b22129c16d03fd06362b680030626040e2b6830d0b02172438489290ce2316433d8b9d1f3207ec00187270afa08b408182d10ab2094c614858300ea507c0c68eb88b07327c43781830c3e08ec3db457d800615b4437830d0b02172438489290ce2316433d8b9d05b61c9c8f28c370ab248ac9018c2903062cf4925826d17ce2fbc87b89e88adb1c9c2e485650c9e13144a7883b0bf618da2b2c5810006172487f88cf057208bc6b44559a7464d2a283c999131e2674056899286a70d4c2b245059976470a280c02b02f62cea27ec4fd089238aa27ec3fd1d96030480d429d853a3d1427e83ff1ce913f627e8f1c853b3c7414e8e7509fb21bc0608dba853b3d242808f3f1e963d347a283f31e860a742ca8f3f0ac2463c9f886b11e7a13f45e1429d90921fac4378dbb0c4e214c1e6829d09fe3d02280c3fd1e8913fe2b984ec89fb19e483f84ed000625f495a44eda8be000c6a9442f8c362f0a1e7d30711790e661d984ec86f703e428d83ce80130024394919b0e5200241bd839923e206d410196fb071a0d642c685730af21334910439980121ca48cd83991e764e421ccc72904064fe4217837b0e1219ec341830d10de06e4932922b259633842c685731c2259343be8d25054e40e48ec8d8306b21484352437b8012171c101968483c719a45d58624826b47c41c681b51965002627e820310de0024284800909fa1ca48f881b503c61a22004c203061a307c27e87290012172428040098e5219ec3388683061a13f42c085d7040621bc91594472726045c006800f0022008cb63884f123a179c3848c5919c224a4658936b0732090c64581350012576448a846b0b2651ec70880691992376471d8e451bd615b41bd44fd89fa080c915959d09fd140612d823b1a7d13fe101886f08721ec227ec20310de1ca48f8838d087206cc1ac922b047649940dc8f3b24061634325887f05ae15cc2178c470f62569433c8f3689bb2de417d8be283fb4b8438885ec813b450c359914480a3000c16d8dbf08be140439384dd000621bc16d82c5041215d429884fd0c9e14144a7892900a207d40fe822d0f6a08dc04e8ce7047606520fec64f0aea000c3c8877f28320afa028c64f0aea000c0fe844100a213fa282c2db000621bc16282090b92171c2e18bf30bce0054a494501800621bc16d82c5041214c40d981b509fa339c27f85c9255e2fca27fc64f0e4e15d4001894f125208dc3c8880e89fb0b6c6df800305c9137600192028977230417244aba26e450423b8f7c894f0484aee44958d861b2429b447d92422792035c06b1b6d045601e86370a62) (q (ReplayFast.packedGroup 6 0x24dc1b29396926f24dc4cf495d869e5c4a49bc52d079e50fc3f1854510561da455f8feb2e9a4a44a048091144a03a449b494d879e5c4455f48a3944a1ee40c2460b8a224a7a0fac6490c150056006801503ea247a3ddc7bb2ea120962dd871b102d1eee86994da8d3f09cc1338b268bab0a4c2ea80e08723511c007800d00064e4c34f922b10de0e4434182430b3a08e449a85e70b8e5474890439180060e4418d45e9898237121c8c69f0722000c19388fb10490e4666b8571035e511c0078003272630542f482430c0608e419a831b07221eec18c469f800617240c688a30bd2580c34f486d90da198a49ac67118b1228e451818d00060c6a34fcd3f06351a6e34d869f12590c7e977822d063d15f617282cc878b06444fd43c387860f142a9857c926717c415286b326a524c69c593e2924706b4966490b85de57220c4d64f018257ec0c448f1972229245cb868b0e2225123b5c76b13f1081684a8204815b284c5108a17015a287246acee305811d3e17d83ce833f073c0b0874f0002067a469d64f035a4b3a28ac1ad2c9d129e28a86e3094d232e33c84ed256a15c42b78862897712ec22f48c392f214744e5444d83a61132424d211109115962b290f4917b4f94436d27f10f5219e1578f1a8efb1df46b2485b91860382424cb81068e2dca41dc2a51979204620c840a901f25f431946a180520eb2183c349060d195e3508c9c8a2f0d5428b448f891e195a37ac6f5274508960068224901b03a4605476b86ae3cca06fc1bd01bd17ee31785fa8aef15dc47844c389221daa145c01b051509be38e826e892f070c2614115892e0452402c52d212d1cd63418c4a8c5b506c7ee454988fe15222fbc2db1cb9130e0d984c288ef06cc0e18c06886311dc77f43cf901e0f3c5808a2708622b64aca81268863203c1e7880d06b2203c1e78fab08622ab43ea8afd2e060b6c4d08b010e2218b2218c3cf101e4b1440643cf879e1cd457284310bee203c1b088052a622a74513959b24e120161e78afd17ea2ab239ac4310d320f3c57e92c5155a486c907850b2e9517de8ca8bfa8863203c513843115de146c56c83cf15fa483c41491f728d910c656c880f144e0f3ca1f843115ca5d6c093869706922be440280d283f307e49c84431901e289c4d0837f079e50fc296812708be0c6c40285f708620a745798a9d13f6113c34b803d19490f3e1e78ae50e3e2684407845f0c5b2014a0443cf901e204454e83652e060b6c3538a270a7e1cd441491f70c5a2684093831919060f3c56c462dad1e18b447d47359342203c5138aef01f2175c46a88d30a7e4af441d882b0236047404980950ed21cd40a3884500ea0304a4648118d2e149cba547d1898e1f42407c80f10222bf42988b0106c6212455680a11a222be4121940104422fb2424c1270a622c049628ad927f21bc497493991a562bbc421cec9130121061a88a589077146c4654811a6c6203e572853116021c4c2a288330fc259d44d0480d944e2b9458089a1250a576a402c9a12cfe289a3f1c067133d1f763ee8851112d0bb6176905e8fab486c90747c593160bcc53e47b5887201f23d8cd8d0f5516762ce85a10e111e9e6a6887e8f4b2b3c3e98ac48ef71c242e3951c8e0b193c38247598e522294b8f894f06621e92365c7a7246d141615c84f58b0a308203fc07f087106de0db81fb1b3d06de10480030bae13d46f481d50aea386c01683971c52158428291c30b2e4df49ba88411b76462484481b689eb386c10480030bae08ec70c8e290d9617a42f386f3126638ac8e088490fd648dc02791b320d6389c02c84f505391b2e04882b08cfb193c48f463789be0b322eac5c90b8e57fa27fccab0a89131e4179400894718bc29687ec89374ad42b643298d1a09e41a5832880d7002403543778d1a1dec4664307829a4ea2182c6d500f90b4621c83e5086901fe058807e8393115c18240b98bfe02e431b407da09e01f465384a3039201f41688053890a50e42a984c7286e014c618407d83923db403e42d1860e0ddc03ecf270936000c10a821d1f3a404403e82d0822b036c08a437790de126c0018ca7205a0724245905125963cec36590111f3a415423c85d506ee01f47fe82b516bd04562fe8114894721bc548449b83923db40e4886f15220e7c9ea847584124b9a183cf6d039321bc23a849b20aa127c33c81c90de611d424d905509463c9c0e49011093e0854001807d060d072624d9055043a072224dc60d08ea126c3ac8f27093a13fa2ead2cb202200f415081db26ea3ff4001807c89ff0004206449ba09a17bc23a846b10de3804250804109323c9c828802701a2511c80882ad027a04143b0885f10f2414a23ac47520aa413424d8f27007a327c816847320a6000475392370fca1eb427f8a511ff913fe965901118864dd47ce449b88ea327c3ac42138cf2000ca81945e8393210c79393930426072223ac7b1074e21bc27f8a9080fb40444378a9106ee40b42b9886f09da15b40d28e0120aa196c33f904d0eb200a42b184730bde3c9c01e80d9274a459c63c831d04f6155c30485d52086103c03e8623055621b4810823b1f9101f603e902c86ef413c5488c89054715cc26341c983921f8c20641c986ee413433e849b0392482c9128ffd204214c41518a4908ea1ec664f902c84273a9c074821302f2) (ReplayFast.packedGroup 6 0x20b43a988270f96048438d9095250207fc03282eb26621cf406495e50582216c0bc971f258a2e9413b8b6d04424e7205cc06b0e360dfc4f480b905b60c444b8858b15d102e605c829d0e360dfc4f495cb105620a4416876923ee1d4c05d877915722ba417081211592050409f80c1057904feaf78af106ca229205dc1a9035a050403280bb157206048fd83410692142c2888ad302d62baa05cc37f13d202e4160875526722ee4ae5882b10521da48fb8141057a0d040608181029a4b1409f42bd89b23caa05cc37f13d209ac05489510f4602e45dc876481730af413585bd0e5217cc0ee88c10f5606cc05c838e857b1364423411986fe27a4b09806b0e36046415e8a490eaa287c3f187da857b0464b09807506fe27a403583a507a20b041ec871901ee1aec143830d069215a4054826b00ca0af49678bad0a160d7238cc3a507b20f44160806b0e3647ac55c46bb86fe27a407b8287053a0d2493b856995a60d7428587d487a30e9408c961300ea0dfc4f483d9258a0f441028ab90ffa2b4a1e8c86f00d61f8c032858b1bf605e46b343a58232584c03a837f13d201ac3aa83a505824b141e887190b162bc21e8c6bb0baa0d345b643a586fe27a403a87550e360e9491785d526622ae21d2c07506fe27a438c8b9715e2019493b82bd074a0a7208cd61306b201ac38d807506fe27a408c8a4900ce15145cd882b14b61fcc186856904f30ecc1e84119868201ac326837f13d21ca435d8279061a15a48dc918504ee572c41387cb0eea053463b86870dca14dc2e982c104d602a408c427980d60dfc4f483410d7609e43bac365179d09e61a0806b0e360dfc4f4814d114603dc94680d30a1609e41b28bbc84f30dfc4f480f706820b8408f8279053a1dd4188858b1e364ed457548a386ca2e5a35dc71b0cb61474917882b104e20a441987690f9647dc42686bb027e05343469595119a1f4c4809407230248e44848b5f01ea03aca1486b910b2029c64a413f96da2eb407b82e1023e04fc14e831115a51aee91788270f960c348dc8277280e1aec5b6485b9802216c5c347dba4ee13fa38cca8d01ee2e5a2c5c7e30e310e961868311159209c438c4383a4d61a12035cb9307061f6c1d2806b11462a2c4ff83650f0a0d245e6858b1b291f6e451838300661f8c4ff8d8100ea1c660328da480d7228c1d2838300661c644ff8d8100ea01cc03543a5870600cc5f58edd13fd0e0e1c18beb074a303c3ed8c112df62e4c18589ff2bfa2eea3edc3a50d4e1c621d2c38317d6228c54583d90eaa2e4c60883592b2a2f321c1c3a507051c664518c970c7201d46c08bc287070e0c60787190fb61da44ff88a31b025df21c1c8a3126e304436e89ff11462a2c1878b9300ea36045dd834f07060a1c1b08bcc926f228c54595a30fb61da44ff8067126e0c3c5c98bbb023e309249bc8a30db91c6638c88a315165a045c948a393fe228c5c9492789b20b32451c8a317d614c4608871312474c3c9f048a3839e14c4608871106c64ba4b0989ff09c20b6c607806721ee5cfca04960d181202440748bbb235a4ac45c98639113f47347cd485ba4ee56223e7c3112319198632182ef0cc11b7e2a289230ced1b7603a8d8105390e964ff82f317250e0e0a682f3069e047c13c83a507061b7436f87cf060d178e36e86e50bc51f8e004801c8f7344146c38fb883e307c49c843c3897e0f0a323cbdf040a2f0a22dc6a708b5182e13895088bab0d5462f436786ce249a2ceca0b1cad13a631286730ad910ce39483b4885709ac46a43cb967a4ffc8d2436992be4092164c57305910d6e0d291cd240a47ba025c04b08560f2a1a5c43307e610d2042c08505860812042c033058621bc04286831efa07ec1a583fb0a6a0fc42718f151d023e347ba8f6100f213a4b3c434b9fba3d62042c683015e16741a5808506b20e42042d443010a421a1a5c59d0bce24d411c800f801e511a161d3630065086e2ea8a968067086c4cf803315da0b0c565811f157e0b84a6142c3843600cc5768abf133e03f4aef871110661f849f08ae31a562b5c1ac82c306aa28949478feb28110b0e4cf821b157e00cc57695df10661f849f08ae31a562b5c1ac8519201a1e1494783ce84372bfc0198531133e2bb4512821b15c60b0c55f421b95fe0d941a581b10a6228940198aed133e2afc3c2834915ae493c92a8aab06ea02a410d88a51596069408f82e1113e4b6c57b421b80662bfc2988075133e2bb451280f9079e3fac10d829c86972bfc2988a2500662bb428d8725133e03e41c782db04360f3c18696211595086e16d8aff0a6228940198aed133e1c5c3f18b0e8067267c10d8aff069600cc4a6434b933e28941a58033079e2b8c10d8aff0c8e2afa1a5cabf039e0d2c4708ad6869700cc1e7821b15fe1854346834b2816143c6888af68067086c57f836915c600cc512852f1a2202840e7836306b645748ad8af7157e4a3c56b885b0a1e2b2c1a5907c80670da4571821b15fe05bc28e922f105220b48fb87530c162afcaca8ad706b24b14555899f0f7202a445d95ef050e2bdc04880330a423b4c9a3460b84362bfc1aa8abe86d3086c57f8711157e0d441b4930f10b90da655f82f3133d086e4b18ae3126e18bc390893b06820da41b08a2515ae053410d8af70a22228c8fc860a927714b449d893692c7))) (q (ReplayFast.packedGroup 6 0x4be0e083aa820f1d54915403b80ea191a018c1c1006207ec0978089059a00ec08384eb032201f2083c1072d0e53ea0c8c241064502ce335825a807707040c84031807607ec04481c1059a0004018923d0b9e18cc0d7952d12fa4be462b835b095d00c60fd8001007604bc044867303263a5412d82590b9a02cc0e181c500624eb20c9c86f0382022403e970728c900ee9c981fb025e1124200808903820b3412080010326028401d8213036d00ee2c2803b1256207416493fe83270b3400c905f204a3cac0be82a9014225e2097c1fb0382064c097819184820eaa097c0a1032604bc04481c1059a064416583bb048207c474a93ff06d23cac0be81c6877702240e082cd043e0b920f8c08903820b3417283fd04820f2c40e83ba825f07043d588c1240a17fc0e1812f286a10e42e5834a8323064c04481c1059a0b740c883fd047a3cec3d588c1240a17fc097943510fe1eec0188b3c832302240e082cd05ba064c33486730322188479d87ab284607c466041919e7602240e082cd05ba064c1e8886f032244721e8c1c10f5617fc3348673125a2eac0ec8dd085bb0b74522897905ce290216ec3d112fe0b744bd43d185e60b8452b43bb90de3cec0c986690ce602240e0858503b2524449694230c4a24ac1d885fd0bfe0eec20f8a7687771edc28f83ca83270b2c04481c1059a06bc2e786330a6225f4b7d8c570326099613281b7a1f22c2417d87c48327173c0d7863318ae0704b7d897d2a5a15b42ba94170596022416683fd095e08f40c981b685970fd4165856d0aea02240e082cd0c665bec1e8923c85970704044866908da19a4339800108f62eac16583ba88f7480c2c2811526ea5cdc334867307ea00f404481c1125a508c312892b0ca215dca20807527da1d441e5446d8a62503403a43f5a882520a1e8c3d129f614c4a5343d189d64ecc1e88531247506466bb935880af064402b917687a353eca2881b6874b02240d783b10926132a1c7c6ef2e5d0db60e0808905990cd62c28673038202243108c7c859318840e08c890f5606ec9b48cc0842743bc7be926302fa100489e41f1866a15e20e0c1c10722087460b41c18cf6203c33d8003038106de97c923c811319e40d78a35036e000c75b821301120db492c82c909bd02262768a35036e000c33c8575128e173c0d78c3d03e2097c21c81bd0112100c1f692db0c650db610981b700063adc33c84e10c1a0db41c78b4927d25b243218f6a871f18343208f6a86db19e426f8679036e000c75b8a35035e0b2626981b3036e000c33c88990c65084e0db82130122087c0db8003128e30f4205840d08723adc20e86790b9e0b4427681d9233d084e1098a35036e000c75b8679128e173c0d78c3d080610e421a82898386134c26f4213836e000c75b8c3d00fa0fcc7508ea3043e24120dbcc3d036e21bc33c832719a21bca0dbc86f0cf2127c2c886f311960e420bfc1370e7d015671e813d1eb9001e8ac8de8800b38840bf800500aa367c71491a5000e000c2b9856d1c3637e479d8dd5036e07a620f8438836f00b461088cf08d637a442987950511001e2b9856d0b1a179c0038208800b05fc02a867909da06bc2a9856f0c620014714417f987a0b32002c005081501569c98e1b00aa38a412080011c32189c42987e7108a05fc71386b72a8a387c1f98e2082ff0ffc7104055859a11ac10940059b3e0fbc70d856107e2389c02a85a3011a0db4aa387e5101200142ba926f0bfa17fc7118e0d1a62138c44084e8800b0fbc70d85611b3e0fc4713836d00aa05fc5d080051baa0fbc70d85611bf20fc471381b706da551c3f388450fca1e1c02a81e9059246920f4c67909da16442b3820303d209ac2d786a70c650db6236847b1c46045414e417f9b3e05fc1c740559bf20fcc6cf81b7005a15841d38de90b2e01541b68dd480ab15d402a83a50aba17fc27486ff05aa308a1d2c5750b3e166c38085ad282e46920dbc3a7036d0b2620c82c8871f08ec70c42bd81a2140201ac2cd270e5bec00581290b0a14c43dd8ca328aa04049ff80750e0a193c72595191236547401a964c849f48f48d2413f8c9e1e82005c00b027e2d9460a41ff80a20152005c13f00165a42036c9e913ba0d144c1400b801601b400185c509da5434200948100161be439186830c05002e0ff800b00064baa0ffc13f2d21002e490858100da04fc391800300e65a442e385c300160ed4127909b08024484b82836512b1060622f863682d72484380406d827e1c8c03691990bd6170c2e2800b2c6a256c64f8407001e547a036c13f0e4617ac2e185c500da002e005856c80db04fc39185eb2332000cb1a895b193e0824203806d2a3d051602a82d4827f046409f8119000635cc1c8413f800641fa08cc5e70e46000c49084c508fa02bc5ce886f0e021b443d083fb041102ee48d886281730dfc4f4961300d6046405c8a49150e0484ae5882b0ed204fc05d8a1e827f01940a240bbab96209c8fe8a490e360dfc4f4813f1736296a05cc37f13d2019cb09837f13d204640358075017203dc5c795cb1056206441391fd017604fcaf2932307660dcc188812127f602a405582c1170e4f5c2e98ba503e21b6c26c83f50ab20f542d18505049e23c209fd33924f60b040ee85bd04d617ca05dd61306fe27a408c806b00ea02e407b8b8f2b96) (q (ReplayFast.packedGroup 6 0xad48b38e0e862b38cc2208dfb0326087470c8003042a38c4044866f1c720c5421c939119460a8470780d9007a48ec08993ff0a5e436a18ac19300060a1c1568314888338c40ed922b240600340088e2d050e11042f38437109e0e443db8d1720fe02243378e39057e01347074441a4060a1c2c88193088202243418e391c320ab49188dfa888348ac2c685730f6d04fe09f84408587175c00582c300ea0212284c0650a11147e8e88921135d1426ab9882d0ea624c2238c43700450ec6481931a87033a0c763813d1b590c9e66189e917620b845bd42bd88e20af218ac4392722328a182c5610ffe212c3c142df80f603445ca94688397049c1748b58820700e4a23409d813a1592011c86f0206052c43780cd0bae045c16292cb288e00340119345072208ec0e5877b0f5d072e02391251bba0b7c7f7414b80061422081c86f00064e7c193922b0de503360e08089020601ce00180730a11014e02994cb1b4e0ec41e68ef127aa3b82029c86f0b363bdc066821500a639f46d38ec1055a052c0e5807c819b03342cd8ef6819b0ec40668ef110de369c1e68ee10ae60a8c460856c819b3a2c066886f1b4d03361d8814b1d82014c73e83051d6603340d28eee860b0ab462940cd9d82014c73e83b10ac6250432d80cc80a70ec41d3886f1b4e3bc40448ef700a64dd41d88ec11de2022477b856310de369c01e83a704120c143f4883f079a3b8415187af1182196c33f83151d66036463c829304f6147a182c86f07623bc40448ef70ac61a846d3414b9de2052c96583048297052c32d83b1074e41dc0a5865b0762087c6d380cd8f5e0332182ce7d076221bc6d3813d1d824f54066414b90de0c12029c47902963bcc02980cc860b0c146d38ef1043a1a0c03283ce860b3bc46d38ec1027a39f42cf92031de2166c6d38ec1027a39f477b85a329d23b34155807d007a3b047668381060a0ec41d3943d02962dea182c03d24925a1c18245a38f7a0ec22cfc3b1074e200a2cdc0891de10ec677881e71db239f461e8ed91dee11246d380410b36511c1d88ec112de3db423582ad027a3bcc77785ef01a204143b0885f10f23bd22cdc0270892369a209c545275e104a04fc1610da646d40d9809e870b0d141c244d78d1a135a2c5c5b90f3d0f269c887b4825b005c09683c88af3550c1b54577852e35bc50041878a8620a48fb882b0ed2019c09c8187028202f49fd4569864e5c0caa1823b22590c9e0c683270722335c11d8dce8acf48ac104415f84560d7c0af89190c0e277a2a3c22b1df227d218fc1d903da0c7a0c3d5a70352061a28fc609080d144e5bf963b16d114162a98575295914061b58149050d13b650d80f7156913ae58389ab01ee28c2269d6cf0a8d13162b996db09aa15b225ed447059912be496920288f70f7c00e4475909e08fa236c089095d10be90287ed1a990fd6341818287a3558c28940079c52386c0038d9e879706bc3d784d28777138c686851114510e3e52e928b16590cbe326832e8677019c36f4305800653bc47c9197029241e4182857a848f245c19d41e7808e329c22480012a2d0276643809c80f324a4652405580f21914a9e404780aa011c0f393911e764e7c3d74207807a333a0f3c04700aa079c2b996250b19079e10a804700aa15cc9c88703103a076413d8e950ada08f411d8d4921b221f40c9814880ab011c02a90a727aa442202ac04710de0b6c02a91f308e9015602a83d12211015610a800310de38f403e8ca300aa09041dd405585b61d541c6838b071e4522023c07d07960154023886f2242567485383d124f9011e48e83f500aa1a0c18c910107ea21bc71e8047221601541e5807d05660e4460a939304763ee476c8fe9040e091c0f343f590de082402a83cb262600340ed8055843e0f2c001821d214e0fd4974912107a201f4b938055000234ba1fac3cb00fa328c89083d18112443415682ab05423d7486c908100020364b18840c879701f41e593931db20f440608e3c87a301cc1e5d3d7048a440403e820303b2085410f8fb90e0638f4a4a878b0f320f2c11e889304b221fc12d87b9037a364a1e5c07d0777030476c437988fe0de21c1d2f1275e483a169c14904f612f20efd0e903bd05160a282d286d30bd44fb435b815209ac9674323a5760ab41508f1a862f2dcc98c8b9e83bf050c0ef8a5285ab48f418b82cc859711ac01e80750226294429880d504a20b2c16a8b490242530c16d8ce727fd0b56165846b00ea14c4128803d25ca37945288ca9185e2d84b6493ff21b90b2e23580750a62094492c870d007a294407e87cd2c965b245a491b926e22d82164c69906c23412109c69f29b1081607e842e83e34a7493b899b05e62b7a0e3c72107050716a79846b038e064c23583df03060b34b8181c525d22f6cb7d838d07162a6c29a86ef0de206cc0da81d903e24524483889b0df907c616a8d79066e47320e2d7030389071e9248074838b16440c9c107075506460c184b3017104be0119446820f0c343418191025e041c0c981a5030612cc1c880b883271a0c0c8812f1f361ca4954886f061a0c4434182db032204bc08385ed032611ac0e280091562264450a811f1b9236acae181fb006507166db8e091c1637ec6f38dfd06f208f46ce4193862217b439492a9032600247024193840a37220c8d2cb0755) (ReplayFast.packedGroup 6 0xc6c02c95a10c6e479c15d404b802600241a0800b0e564d8c1ac8fdf145225d450c868d00120f3c17d8a290e1a185450993a7201a287c2858d0d233628742e090f7102e288431683d50392441a009c013009602040058359015a00241e7971125b902b600483cf134640fc56d95f92ad62b3c09091e715e90206025801302de00241e783410e2e21bc9e5845f2e2203dcacc82cd00e20a7428594a1233a147c104404b8012012c18d407195ce099c557405995a2099c551404b8012004c16d83cf0016012cb3589a280970d6400483cf00965c444ca404b80260d64005816f009603dc97a404b80120f3c1a0851d06ed004e094836506b241ec00483cf0c2a30ac986400980b2004c0948729001249f401992a3009603dc03896fb071a41ec1ac870f261a14742ed86be80e30164009812900124a8c1868fa9023e0b6c93e804b01ee01c4019404b80b2004c09480090066584c00ec26b1425004e056805900960204070922b015e48c496580b70a62078400982050a5e0072056c1c1015d020605781c100b202b411d8080815b4e4c056804b01c248ac0578059048608bc34094470022037cb478d050d263e642678bd30e6a007206fd39324560164056804b2462090c11580e114da2dd400e889f096502de25b847a815b4b2c057404b81c248ac05780592c2607043388107071202b42b785d3016e064401e8d6d248e14ec3fb804b028902de05685d30ade02bc083838903820164962961301c248ac79a80df016e046405c83df09ee213a08cc44f18aa12da06fd613015e0c3496280ad0ba617342b78107071248ac129870307da037c9c9840681bf02b42e9812e816f02b42e98144815b02bc08383890ce207041868729258a584c070922b00b21c247cc811902964e4405b86db0aea02b461f8253032213e406f414b815e0c3408c814581c248ac4379121025f016421c4119a2d215cc9c88d2081c31a0c05740cd85360b32057c0af019a1ca409a40cd815e207402c80cd02321bfc2b780e1284624ac172807504aa0a7208cc059015e096c12f81c3097616ba070d20300b248c40dc81db00220204115823b05321daa066c059015e151c9188013019a0bdc95384bb0bee208c08c40cd815e03340da80e104bd033602c80af0a8e03343d588c10233070c0dc8c06819b02bc066825b01c30164b4240cd819a19fc057854700b216b40708257152d033606680af1c96096c12f81bd036a070c4f8857c819b02bc02c8333038612ec1b640af80b23cea056c759078a585a042cab31586240450a408183721e9a02cc7270046046402c80af0cde16042f389e51252063443782c50412020411b80cd028a15a411d92030ed6052c55a40818bce1bec344877f283225ca02cc0230bce21bc2c087270102008c2f380cd0232051439385d700b21c2491592cb288e004405688dd181a02141fa91ec815b008c0a2805903f6179c338944700220afc965812f022e48ac066886f0bae258418982c308d6114448a859328f6101202cc5e7019a21bc08c872705720ed44ab894f0f4208241f7919b0cae1694283822100b2014405687a505c22ada040c6830cde0b1437d8081041105b613189aa828b1c9c01185e702da088c05781190b0219bc43782c504121bec00481db001a00441d482bf19ce05140d981ff041615e40a4804e844701cc0b6c0230bce00243938683031a0704384893524564b2ca23801106263eec46e8c0d07ea35aa007c243001e4daa0a5c0230e4e052c2e4818d015e04640fd886f058a0824337858113ca24a4263822306fe0f5c18a96172c5616ac205852f03a205b218ac727029616042e480af13ca24a4111837f0b8619bc0fd886f058a04640c687370b1e090c1a083150ebd163e10485c90bae08bc11b873103fe276a1ebc0af07ae1362263cc3722d208dc3d843d78e4e16042e480af13ca24a40c68d7d0fae16cc11789c31229052e133800b155e0f5c437814b0bce099c2c082db0e12217449487df098e2aa21ebc37f190a0d3c1a88a130a622aba18ac66f0d0621bc38986a70b021c9c1b793fd0046558c41382c50bce014410489e50df607443438929186a094c18a858f07ae2b540c380bd267626522c7c7cb1432288c2f2858e8b87170c1a885c48b8721bc04486830b860bcc0338e2b0e3e502415795628b8b1c4c3538923279617244f282232ac6014497a45c38016268a2d7c129045616b40ed801103720a622d6d231240608ec1b6876a8b47212439997148b3f578c4e3459b974e272c45b8b668acb0dd405487808a4b16dc8e444ddaa2229d41434295852a328a220d4650f76094465188b324b1067e292819e877733c417984dc862b0eec6868afa856b1c6c16d827104e6286c86982b514fa55ccab691031056190c3f9886514ae2a4c939897f14e6019cba688251e9e0f4a15ac30f14ae2e6c4bf42958f76515410981010ff90a3e12086d9048243a40a18b96809f110410a821d0006375c6fd8e19062a38cc0448e390f5e5314717804f050e166c14782b51c1e0a5c14a801104f64522147ce19055a37ec6eb8203051e15943c68e0f0f6655222cdc21d042a343a2b2d58b052a076413d826b1605013e18a8e330f5e38bc2208003298a022471c821d1c3208546eb8203194e00047168da10aca0a3c3c787eb009e292c71a45658566))))) (q (q (q (ReplayFast.packedGroup 6 0x146c29f882923ee487c0a94175801e0d04b0f80f706761c6c03584d50bf62fc45fb812125c622ea0b5c0cd018a003c1a0803502d6587c07b833b0e362f1c9a6806a82d7003c1b089d88247019c4f780350fda00d4091815385922762091c50b2b9620a48fb80cd0a62003c1a0814d024503f601a8d4e819b14c40078341006a1a9c1b080cd14ce03f40058a7b2b9620b43a9815314361fb4285816b00ce25fa0b5ca7b06b64904518936714e5054e41688510ea620ac3f980690bbe03241e985e30ac200b4a37841081fb00240018531019a031453d87bb056a1c6c004897f17360c7c52b40cd818a003c1a08a590a62003c1a08009264e558c179800313110316062800f06ca14c41b08009068200d435380fd019a5804285927116d214fc0a6882923ee048e0c2852d00e103363438697019a14440a7836724e223fc47e8b6900d214fc9798411104e20a44168093012a1f2c40f91f70ea631dc2778185018e4904067859907ba029c5ca40fd86822964a4e40cd94b22dfa062c0350fda031400786c713c9031601a950d0a16000c1ec8531001e0d0429680c50ba610e43da92c310de090412a85e8818b328c93886a4817703e494a407194b25442007c00f006a14ca007c00f0a6200d436c9397002300244b7807500221a0c874401190de17b403e8dfd009e382c7048db707fe0de46ce400f8e4200d468281232d1e1a6434982b90d2a24540c9944702063cec008800f12e63e64ab740358e4218bc0668071011200d48a986d717ae13d434b857300120cbc6f18c9f05d900d616786290cd2218c2e880bb0382022431787b5193e00d2038c62902d601c4361843912361c02038c071001201f2038c6c30e020314367850b0c5218bc29885d100ea0a1c298862f07b201c2062c6cf032605d429880c5019a03f431481f111f617442e585b50d9e142c317860d0d4e05dc1a783490a7e20ac413876910322054400881f070e120421d8153166a2c8c58a8b2d0706543c1ea83b3263e51fc59984a71661054e21d853f104e200403a80a902a609ac14a96c917c2105c9a483b307aa51fc98f927882a702a40a9853e82ef1eec07e853f1056209c416881510021d4c241831514e629ec1c792751e9e05da18ac2f30ff505d631481f111f61744298817513120b465fa897682eb03141a7862903e223ec3678175032627ba0bac0c5069e18a40f885d10b6a142c16883d900124e02062c62903e223ec2e885b50a160314b939381138d031631481f111f6174429880c5149e04ee5fa8a2a818b18a40f888fb0ba2142c18a8b0d0a7e0dd4054882d0ea60ccc1ec8ca31702031406393650e3e05d409d91aa866700242958032862b18a40f888fb019a174419983d901f2328c18a4333819a002407c83158e360cea168c7d5135507c63618700819b07c439082d10c5e0ccc4a7832703e20b4433680cc85a318a40f8872105a2142c36b862f0666174447d9455266a18bc31488fb00d61c6c19985d128aa14c4a88833b13d10c1e90d854285a318bc31485d111f60b043ea806a859f18a40b5c8fb02d507c6317833303e22dec2988a490d322db41a2869717221444184831483e31a6431783330a6207c41688a7483e318bc29886c50ec618bc1998531059e1f2c3ec86990d8a0c1caa092f703e2000c12a42cf8c5e0b3c199c00b01710b3e34c86c50c5e14c41678306862b2484035430780ea1372167c5310c5e1a5c34c86c50d0e0b4416782db2ac50b3e03a8287062a31c416783072bca274218ac9dd01ee29a2183c277053e46e449342d186860d3c53442cf860e4eac54442c394920e145b642bf8e2e22f204fc4d5013d0aee1a684d6853711ac22d4299850a2a9a002c1c10009089600b8224850b42343d7426d80122fea041c0830025086e10d8c2c84cf0704660426384e2177a12fca711b21095e24584628447019c4b2420b8aae0b3a0f1c67303c508162a88a1083cf17d416841e1861e0c7a0e4ce271c82397c7368e130e9a37820ded7490189064665182510c2a49620c4cdb7067e3c820b6c4470e8d052e79b90c320de0a9c14e414582f62902097c4ad050a12c2094c3e11249046628d81390311041e5d389111226293c9ae8b7281c30944a328ca301bf17543dd40b7867650b2057c43903ce0e9c89040818c9a199a038d51111aa14fc38f8267105a2964076875b0ea60aa40bc8e1722d5012e915886f07221bca00ec9d50391004e00980090b21004e009839100e5004e009804b153e02bc040804b002601c400e8365158502be0258013190a02b61b18a148103012c009801d06b22aca038c04b04d600241e78013118a231c97d404b84c6004c00e927d0bae0d641b2836314562c1446c88db26ba2c4200ecc850027004c131804b06be14c400e93630026002418d8cb504da10b469b8b2302da185438695a100ca2c5454c91e718b9012e00e800b0026098c13683410012012c5188a3f147a0d6430a870d05f225dc51780652b422a645168a371f7640342878a3907325822025c01304c600240258b5700b31db44da404b8026098c02589b70aaa1da441595728097004c17c965e803b004c094836306ca41ec0048fb104e2098c6b897111365004e009804b025200cc1b1801c8097004c02580710a620d7c02c40719426099c50d405980120f3c025807108be) (ReplayFast.packedGroup 6 0x4e6306846b20d629c42618e0d1076013a09bc23b009d03be002906a818b21bc7034025804a017ca55408f86be5ad2011c9bd00460124062405181de52aa024c9bd00ce023c5c08071170a1c3c47e88ff026e1fd442893b1160e014419d87c72eaa177c1e98049005a029c05285a902de52ac0778ba0826f023c5c08071170a1c3c39d412f8aba0a3497c40c5818a2de2091c7150246215c435866482471d5c3b79347035a4ef2062c08f1702049c4de825d0a462c1c5ad92730b21023e04789bd0047019c011406f86c21a640b140518c96328c91880c50a8a008c415882716f21da43e5881f24e62ea45ad8051148a26f408f962f0282049c074806e819b0ecc107406f8a62328c5d2822124624e440f785d30e922ea405080cd0f1201ba066c69b260901be5b48531170a1a345bf85132616056421d8341065a065413b81d902b901465c08bdd07664f5c36d855907aa2dfc28890fc804703142a2882d0ea620ac3f9840f0156030c0488023170210e441283d5080e0e9c1e9402380160144522802313790146062816f0e7a02ac03780030011008e0628545105a1d4c05580c3081e209c40088fd11fe05bc2988b85019a014401193772c1642dc015811d02360672066c0c50a8a20b43a980ab018602442078b81087220941ea8409058e101a011c0c50a8a209c416875300a24ddc06188010045031638b8711024e01c45c24023805603a4011843716f205bc47e88ff0fe201445c2960b2c1a0e8438892e1034e047408d8b5b16fa209c40f94ab00f6104c20a83b30dca4e8ca3f843b09e22dfca999609031a24e2037c9bd170a4b84416875300ce031c09380e316b6291403780030025012602492e1170a55cc05ec071024d012605e8049148a26f40058b8500de2d6c1b9811f27f501be41687530b921cdc2eb88fd11fe14742df8b69045647945d281ed03ee2de4437924101860024048845f06360f1c8b0806f030102f602480ab011f11c45bc4049948a2e0402480bd0352023c09c40bd8e3655cc9178c41024e2e1407e8b7e80932e040248b85018a14741ad84ea80932e0438d80bd16d201242a240c597021c6c4de9511170a147498d95a7009205e40978b68811f06b4416875317021c6c4de933f01562de42e980a31702023c5d28877019a1bb4091408f970226f4a8880c902f20314047812386d6048a062c2db0a5a04dc22f862f018a071a09bd273094648f2066c0ab16f226f49189273019a48f2024c82d0ea6209c400883306e2053409c824517021c6c4de951108d64f0c39f86b90ef22df409b8b5b09da491406181ed024e4b5c0bc9391009209dc5bc969722fe4bc209ccb810e3626f42758ca301524f1c09b85450aca20ca05ecb810e3626f4a88813909d60dd40548c67017a2dfc288814f18820d6c0bf882682731a645c089bd2a2214b46668127060613b41b08162825f2e1428e8b81241e20a48fb88271002023ca8380bd16fd023e5c2851d1702483c4138801011e02f629092ff25fa50445bc408f97022e140b88091045614749078827103e20cc5bf930907aa04bc91880bd0d7207643838b5b1b6a023caae412f975254245bc4123937a23fc47e8b8501ea03ac0788b690a3a483c41491f72436048c2758b7f04564d44a8340f18a3a483c414884d23ee209c3e588330e220dc4a099407029a1aa434687d301261af42f888870aca03c439f4123aa62486c27540d3806a1c84ac240718a62048c03a80d300e203340078341006a1c844ad812f0016054c09c818282a7260c4fe89e900d614441844139801619c4437853103a2003c01a872107be5c24366843912d6107ca328b3c825f327c091c0d300e214c401a87210bf614b44b6800b0da254343498695125a0c4c09183af042e4b9c58c93a3187604bc47784b0824700d42988805007a360a078c0a700a9034e3418071801604e409184d900e2142c0a980cd01a6003c1a09271061251940788bb282a714c4007834107a101c62988075001e0d0401a87ed001210bc03882e5053904e609180cd001e0d0406984a300122962091c0350e421a14324864f05721b444ab8531270e01d44ad8461124e0c9c25583fb03050336298800f068200d40918009019a0dbc38f93272ac60bcc2c387ed0a16061c5274123801e0d0452c812300ce5112066c531006a1c840048139148a03342c38a7b0e360ad45cd86850c9e295a09cc00900ce003c1a080350cb61a9c0a980c50b0e05ac09c87ed0a1614fc41587f307a605d438d8b8082eb061c2a48d8882d70b341878b812bae2d6a0a9c00f0682002403380350e4203dc09c929128121d9c3b4871b23ee20ac45d853f0a161b4407e892117ed04e60078341006a1fb4285853f105620a43b491f702720502091c0d300ce0334062800b02e903c6004924509461362069c0cd018a003c069815301e20d840078341006a21bc4cb89e913b201a42fd814d13da144429f882710521f2c8fb91dd030a14b41538e6c81a7002406680c5000627bc06980fd13d9034eae588270f961c6c007836100120d0401a80d327de276406091dd053e0a9c43781d9288e38aa078c0cd018a003c1a08003024605ac4f7814d2b961c6cbaa8827105220b439e80a7014a1f2c8fb875301fa03244f680950a221a44410930b01e20e6c7a381d51729054e06680c5006a)) (q (ReplayFast.packedGroup 6 0x17fc0ae94f91a4e054a0aec0032d0e09520acc03903b6000c00882410002045c143806d0c721d5412a4117802200e4120811703b618e427d87550291045e01c81db0006090411e80110222003c0368001022e054e04182950e4a309a08bc2410022003c31a85ff0bfa08f401c8001042a349a036c1290002004403681170482003c31a85fd193e12e208bc07d07fe045a0a7c0892049045e008806d0002327cb5784b880db04e464f8117009a004411e80390482000403e80a107fe02240a7811100d9053e950814f0d6e243c546949f02fa3ebc5e7414fa0663f3419090471e5a00bc9008852822f327c0268241047a3f142cb8001050e40742b0802f10a602843f287e70fde21142d886a7022e409c48784e322f2407c09cc3f300f9045e29a83f909c645e480f4111801e045a036c86f288e0064036410f8ae62cf2008c0a10006090411e810f002204e40358091029e050c50181110172304c0de830301522bc409f82c082230044120810f0272053c0a18a03151a00045f78111172d053e08781288023043c120801102731b64094c3ff00f9004664f8001021e2f6c120903b0252004427041298002043c0948c9f09c22f6a094c10f047a090400087550252100492f8df114c5043e00180390482000405093930272043c3aa8255050e0854169410f800604e40008241047a02849c9810f0072054c112813f029e095437c850102ce4f220a9c0030002162408184e1038904e60008241047a02849c9810f0db2003c20083ff0271053e001813f04b6095410881ed247a0a72087c10f001e000c087968f029e04fc12d82550ad6084414e414f8006053c035410f800601ac087813f029f09ac160410f800609540878286827f19d410891b082731384b84413780060952094cc9f0006090436c823d0072000409480a106720a1ca238255051d04a6120800102da090436c823d00024e1419c4117a46a18d2077c397079a3b945c58fbe816b2c441358ba680e700046538073283a000c79d807d0002090c6538089081a101c6248009093a0234496858514e202d4a21939109e632c40fa40b594e2380c123407380063cec01e8ca7011208ec0ed8885016a19fc337858500021034203849d098606640398bab14e21ea49308ac6816b0004653941c80e71274538800129d24972026c00d10de3822025c12908ae140c0b48c9b016a06ec49f400d801a012c81a8ca720c1012e001805d001a0e9c0148a8520c201f404482a304ae41a482d856308e617bc1d687e50fd21eb441f81171e7600f43d7901911823e8c32d8c430c46401415588bf2051003608b800ba0c23cbc4378e09203204f4013800b1eda30f44b7905b20d24194156843109ca41241fb83ef0889002e0018f2f203221bc0449069055a2a1415190351c1204f479d8b6f009a32240689005034a416a001c00300160034943400b8006002c43785668017000c039800b0ad2004a005c00d00060c64039800b10de1cac02583592456335c3d7861b2c122cf2039c003001a0c6418d92050301012e00680030095003607780730e4e466c00186830432002491581db001a46a2039c0ef000615a403940ef8006002409b85e701de1a0c8274137858a04e44378683026e0b141044137858a000c2c0866f0d0611f462c89e51252054c691877f027e053c09b81fb0d123ae40ac853503fe08fa0acc1fb0b02279449480030cde1a0c23e8c5902a6348c3bf813f0d123ae4044814f026e21bc004865b08d6127429781d1242e094c1598a85206e06242af83231ffe216442f87ad0fd630e44298ffa82a716044f289290cde3164341847d026e1c9c0fd800317561684203840b0fae1bd426c852f03a215e411a414f83f621bc2c087270006180448a82c5029e19bc34189e51756082449485a1081612141be87d7092e339a0a7c2c5027304dc437800300122cf209bc5812d4e1c9c42796db0afe003400b864d0a6e24a409b8601097e119c09c8493288e1a1209cc86f288e082209bc57f2db621bc2c08c81053211ba08ac573035e13a2053c0a7018d03be2e48072803f0eec678836913cd001e7148e21000e386c09b801f022a387c077829d005638840038e1b0abe08a402783fb1c4e4ccc0bd946f164904de1fe8d9e822b388400383ef1c3503be0038e1b194e0b32003ce29003e03bc713847902a6367c01680ef1c4e214c3f388450fd220fc09c803d074e001c2b0933310e623248c7854d0bae08ec70f87390c3a013c04682a50cb6383406c956d1e76531431d891f052d03be09c8001022a387c2ca80ef074e367c0038005246e38ac3f38845230e04da08ac139022a12741664115874e04e407783f9000a38ac6cf92370fd220fc0038a711c1a24cc09b40ef81de04e42b083970922036c0a98d9f022a38ac0a782cd1c3e1654538945b1c1a013c0eb85f10d6645f48e4840f076e0f0c70e4153800204e208ac115027103be1d380ee829f0fc47104139874e007c0a7804f027208ec003414f853a386c1bc8d9f02730a7470d80051c5611fc8d987e90fce20fc422833d0482013a003c007003f001471540079b3e37a470d91bd1c4e007c14e8139003e37a470d8d9f237a165c0168561246e4f4491680070fca1f9c0a691890e8a54f413580a90eed007e6cf8de90b2e386c23f91b327a21f948c4801f2a79) (q (ReplayFast.packedGroup 6 0x2e32192c92f04a10736342862b039a488a106c3e1008d03469398116812f14c408b840f009a019c10680d12c2608d4087833b049a1f1c074802b014a025a106c0670a62045c207804d0e365d54ae584ff06761f1c0d480a9014a209c16d80e9005602443e58097041a2ffc5ab81cf07161a8c5d28341024e2f64110829f0649083638d84ff05b61d440268117081e14c4033871b09fe1f1cbaa80a5067603a401580972b9620ac3c980a916720c7c0ee833d041a2b9a19ec53124e62edc1708022812f024403e816f14b20d040d1809707e21d0c3f7948910de37fa19ccab506a62852001c0030b45041e0018106815f000c057433380060cca197c0030b3506460018190865b000c807432780061102190c0030b3d0c7e00183c8862f000c18b42cb80060b2a109c00304250b4e00182d28173000c05c406b800601aa18dc0030db900ce001803280ff000c03f41e78006079a18ac0030f09037600180dc8627000c2ac42ed80061b5216fc00325cd0b5600193ec859f000c79d42c780061eea100c00304010b1600190a8856b000c9ff42b380065312152c00322910a5e0018608852b000c887425180060942147c0032e4d0a360018d1c84db000c99741b9800606e2133c00324c9096e001928084b3000c4be42578006099a12ac0031911094e0018c1c8493000c5d94247800609b211fc0031fd508f60019230846b000c44a422980065b22112c00328a9087e0018ca28433000c5a4421780065192108c00324b1082600185ce83ff000cac541fb80061cb20f8c003149d07be0018b6283db000c5b941e9800627820ebc003166907560018b0c83a7000c4d941d180062e220c6c00317c106260018a7a830b000c4e34181800628120bfc00313a505de001898882eb000c5fb417180062d4a0b6c003175d05ae0018b2682d3000c5d34167800628ea0b1c00314c105760018b1c82b3000c4764153800623aa0a7c003122104fe00189128273000c4f741118006283a087c00317f9040e0018bc081c3000c5aa40d18006306a05ac003173d009e001804d004e3ab475280b5187a3abc41b880b0ff20f6c20787b4816b3aac013c0b5004e013406882bd020630f4070410382f6412c2af86b1194251bc80f823b1f8d034605a8041208e01ec82f8c9f187a11ac833800301a20e74a238f3b202e3e841568c6281c30af482240b590de381c6ce82bd1bfd027670586b11c0d026e9158044810335b491d81d107da107429c4045801a21bc040804506450206437800d008a43a4040809b03120ab4547409b800608ec1208f3b0f5e3a541518c89188a27943048407000607a2040c00310de0114874823b06822f6c8278019167a15cc3d78e950b1a0ae47258081111623a403582c113d21c2c3ee86c8810324b42bb85a508324612022c003043a403c087858c801b0034437804500064b9c81b4045800621bc0068bc3043a085480d829f1972418c03e90370f5e10e4151841f0cfe19bc16b854b152d00365e180412456511c10a801121d2406c11d829f197200341f7807c801b1124705800d1fa2165c7d2804503a63abc0138fd3209606941cd905d05be10fc1fd8d628093000c2c84039974a045a018c089271100461208017002208f49dd8031007208540ed4047800610e200bc0030092040c050809b002e02749c9801108d608f401c82410002087c10a82d3027e1d541c59325010606d48a4829d000e009c040804721823eb47eb88530b2e1f94088918918de53ac1fc90b88103000c0008081069610e2024c1030142005c04e9393047a0904000821f009e012486f8081111901261208001050e4e4c11e8011013a005c0508103043e013c013846b016a011c7f3937d079a09cc87285731d2a1ebc66a80df009102d60008287043e013c0138215040611ac1f98081016a3f847da90d72b72435205acbc910a651ec3f283cd04d6462487188311fc5020600185731d2a3354070406d9eee3c3c7b795b91e2d00be1358b208053000c05a40178252013404e801108d608f41208001002e0a1c7e2901d0b2e00bc088814f0285005e050809b013a4e4c008823d007209040008139080600a423684890bfa5aec3aa8149293e01b42a78469002e15ea036c003290a020401083c10f6900a6026846b096a12dc0a1802900da153c26a815280db013498e806d1925054e00184b7096a10e450680b10401027604e83fd00f9045e00187b4813b000c2249393002208f401c82410002027424f8117174a10e40a9862b042a21fa0a9c13f29f609247f2821103da5c1c91e81e52139045e04e8011093e4e4c01c8241022e1d54a7d9451288e000c1c581b31f7a45241664117800600040ac409d8006100408b9393002200e4120800102a60ff404d80a102ba328c3aa809d2e4e049c5d3825d1621057624380df09be239c1e540df80061d5412880df28c90566651825128ca175405087ba82a71004120800101420ff489f90ef1efa44f48a082af1925045e9c98203002208f401c824100022e9409f8225288e08541fe831f10fe09ec40e825b04b2154c1fb86f12a3a045c24c8c7d05a9045e67a81491fce43b487295b91f6d00a678985971e4204440148da4822315848df885280db35943be886719710046050800300da004411e80390482000408b828702b2003c08886350bfa) (ReplayFast.packedGroup 6 0x219409396150cc5018e10e92e880c302840e78363270a00f40d0405f805211ac28585190a1a018c030805e80c7143428c802908d6000c011806314a629348f1869701a606da031c003004614c46c280a1264e0d041bc83d507c220945c64061ae961a5c2988a4c80bf294c6888d8480ab4e6c09340438b7a4e0201dcbf5000500a628d80290faa000a014c0030a36483c41987e100be00a45328022805300ec02f8029024e000c28d920f105a1d4c41387cb0e360a6c9628043061a0c44004804d00aa03e458796212b3221c41a68b5880ab272c4dd8891111e26e44c8814d069a501499b890100ba0a0404a8054808705bc2358029024e00ec03a92c505361ca402f80030a36483c41491f7104e1f2c1d5829d068203e407980ff06ce0244448888f029a501499b8901269e09dc02a81352e3e010c1d4403b8052049c001851b241e20a48fb846b053600ec588405f80be018403180230052049c001851b241e20cc3f0816f061209cc134827d11a60b9c43881e116cd018e16d80610052049c001851b241e20a48fb92c507560d04031809196ee02ec4e5406380c64ce4014812705b60eac1a092c50006146c90788270f961c6c048961f137226ec4df8373029a1a34a0285bb056d0246014812705b60eac1a092c50006146c907882923ee05bc38d8ba504421f4c4dd836702320e0a031c029024e0b6c1d58341258a018403180911585018e014812700120b6c1d5936700c50246001851b241e20a48fb816f25ea0dbc55940638a36000c30589bf00ca234a030c029024e0a6c0148127001e0d04001851b0612008a02fc029024e000c28d920f10661f8402f829b001e008c10f834125ed017e01481270006146c907882923ee11ac5889673004600ee01d8a9f00be01944d2405f8006146c9078029024e11ac41491f72ce6008c01d800911a6269202ec061014d00ee0b7875506b223544668b048053000c28d920f0076008c014805f0cb620b44288897196900ee014805f05b6196c001816f08d65bec31c8bf500762c42014c06300be0b6c02e80030a36483c414884d0052008cb7d80908053000c031805f0052034432d93272532072c1a080b5845607a2014c06300be0b6c02e865b0006146c9078829109a05bc235827300465bec31c8091007600a2048d339258a2d9c15d8b5880c7017c16d80030a36483c414884d00c608f400996fb258a09c456182bb1565018e001851b016a018c04886170cb902d62dc938080c7000c28d920f00be018c414884d02de0aec19c8ab3258a486c54f40918006146c907805f00c6231c462865d0a36183c52f85252701018e32d882d10a2000c46b82632a5e19742dc85b70c26183c30b8891111e472202fc0030eba017c02e800304e2018c1478991267226e2031c71b2bee0dea02fc00323c6008a02ec0030a36483c415886502de1c6c02e955905b6196c23580032df65a3431c803b13950176001802305d2478a001c003004601741b2805f02d1017602e80030046018c0938717012207a40c282212ae6209c05a81dd020e07c4974853105b6088c0b4410785da07549629339272207b40f781d106e2053408f8604816b55cc41391fd0f8207bc99c81d50152092a048c063024e017411f818480c7000c0118755053600cc0c2806510de013c03180a903aa4b14b09828c80c7000c011829b02d206143aa83330ea620b4970405d8006008c0b981690122047402f875500ba049a02fc14f027e0d641b181ed223607c202ec003004605cc02f810700ba0c54190405d8006008c0b98169012204740c2805f020e07c402e80c129ee565c05a813d2d6a09dc3e181ef0616004432f405f8006008c0b98169012204740c2957310561efc4198711029e04fc0b792e905b60c2cb0381ef064201ac1b9811f2a6a02fc031805f033e55a43c080cf016a055caa9411d829e04fc0198013258a07b488d81f106c606144378065009d024600180230682046c09380910309046e3aa80088123019cab9882d0ea6209c40f882b0ed20d040b981690006008c0a7813f06420c54146816f25d2073c16d960b028e06b408e811b01d2030c048802b0346066c2858161033a0c5a18ac1e9258a004c185838d0dde5464145823183b208c20b9c00300465bec14d853105b6049c0c281f10e2e55cc415882d10661da43a9831502e64cf40a381ad02f2030a0b9c0bf00ca00cc18581ef121605cc35c43158a6207c40018023030a0a6c0938365062a0e1406094f7265a02d21c2c00300460d9406ec86f009d000e0c2837f1dba00cc06e80ed0006558a06ec71f06fe0b6c12480dd03aa087c176c0a90499000e1a0800305da07a211fc033047e14221c1c33b13750de6294816106f2068a1bec24d13950de6281968908150dde0f892f1148d0dbe0a68bbe869f0d04007429b86ca003a01dc46b0cb65854353865d053609c401d429b88d601d432d829b0a3258549418bf50c86235499c834e86d321bc1138e0a86cf26ec07c8a42869f57944dc427f843a01220f4c011048505b62de826b04fd02ce95280b282c709ac1a74103820e07a40b681632b2a040a0f4c2e102ee0444aca81e886b709ac1a7835b05c226a44db959512ed0d6e0148b0b115628aa1a7c02f16062c6c40d8a2c86970a94166434586c20d640c8433f848a0a9219ec1690d1e)))) (q (q (ReplayFast.packedGroup 6 0x77418187c119b24ce45b3851d1fa9018e28580151492144428e8b9100c62e5a042c2db00be07a411080390a1601bc9628003010a16d48a988c30326049c1818cd92672000cab9882b10ca198c03385dd0d620cba042c2db00be00e4285806f00061c6c042829b023602d627f88c2810b017c0f4822f044200e4285808501ea1b64672831903ee44aa042c12705b600e4285805f00de4b14001871b11860c0cab98cd910564ce43b4973f2812220c0a2406fac264fe4974836300c21bc49cc8ec92709018e34b974a80bf000c042805f00de254c02f80850a62000c0118273002a1c6c53282c301a2128c0e586ad00c502461ea83e106ed0216001802304e6017c026803923c64c9c1a086b701a207a45b3822b05ce079202fc003004609cc01c850b0e360214048816f2ce61444038805f174621c44688b8d25fe0ee41b580dc812302140388023000600e438d809101a6143c56180b5261e2992069c0390046000c1398abd01da02d617e942c8123008c00182730122017c001827312f20bf40764091aa66008c05a8091019f008c9938002816b478c0014095802a000cb398511172e03f45c840858046000c139845f01d9017e19c8ac28073000c01c802306120d0490788330fc2033c07980b50046000c8f4826f03c900e607980cf00be03e404280090e52193cb8f8393061a49ec03e81b5039a33f402380390626174c11b408581f24b1407980cf01fe26440698ac3156623144638003241e20a48fb8085142a0254466834d01d603c207fc12701f24b14079805f0006483c4168851105221348fb8827048a09c4181952f0dd216d439b89cb112226ec049884312f103e61bf80cf0006005455c80b9024e0c0c4f440f3819e005400180f304b62ae407c829b024e0c0c44e40f9802a000c011908b06120d3c17f40f3819e000c90788330fc203ccb7d8023061229941a0800f08bd03ce067805f0006483c41987e105b6299401192c506ca07a4909822f03664eec895826118f5033e02f80032672008c13980d080bf005402f8b5f019e2d9c079829b2df60c6407ac365242606d4bad8693120d03ce02f8003241e20cc3f080cf16ce14c4520802304e60c243568341016a2d62067c003241e017c47b88330fc220a442691f7104e091438d89b9019e049c2738023258a2d64346861101e6290404986a928261f4c31f863d0f3d03ce00a8b5f01a74ba49fc86f122ca4e648bb8980819f000c907805f019e20cc3f080d314821dc401182730142057c2ad8b5881a7000c907805f019e23dc47a882923ee59cc01192c50eaa2d641a088cd01d602ea067c8330fc220b43a98003156209c44dc830300ca1de413781272482028c0118b5d258a584c2e98b590f2209d4520405f8006017c011827306121fec1a082e705d2049c007834103d208ac0f2405f80be033c069829b06325bea069c003241e20b43a98ac304e2034c5c688712481034e00192c516ee483c413881f03f20f5498c83e11745033e02f8875258a000c9078827103e20b40678a4301a6291c0fc83d507c24c6452640d3942a09c43a982272481033e02f92c50006483c4168753104e207c1228015019e2acc0698b6b01561de44dd40d383f20f541f0930916e1033e9078829109a47dc41387cb0e361a343549413119a1f4ca03834d230248e404a80cf2a7a0a0c3ce879b0ec220fc08280510c45017e167805e8177483c41491f701e203d446640938f961c6c354868d280e504ca0a834d0fa6184491c85f10b15017e0498003241e209c02f80bb024d017e1b986430f82017a049c1dd012602ee39483110269024e0ee83730006483c41381270c86014402fd391258a0054001871b137622744df85bb282a20e44e5869106ca3394b6e89c480a3194c907402ba80e233406786a9005603c2014c5a70b52483c414884d23ee209c40f880114de541c34589e3261200ac0758093247219542f788590fde202441a872f290e112c1de950e802b017c01d800300a2008c90788330fc200540148cb514c900a601480bb06be02d205dc029017614c400a812700be000c0288023241e20cc3f0827314ca0ba40688b670dc2072a05dc01500a2008c02f823d08be1fea00ac0290a62017c00180510046483c41987e100760c24532801516220d1c58289a504de0b9c54f8b030682193c16d80a785160266a8c823103d1005602f800300a2008c90788330fc22994184834104e600a4298865b002a03440f4822b03ca025c173834716b1005602f800300a2008c90788330fc229941848341005214c42358015012347a417e81e4802b0b6c4fa822b05ca1bdc14580150132097c0ca82cf04a900a602f800300a2008c90788330fc200ec0148a2b061209cc532834100c6003c13e82dd04de034450a4063800609cc09382ff05d228540688a4080a3017c001802900c6483c4168753115e22b4235807512f2024409380a7142a0024113886f00ba1de40648da5014a4f3c02840a780c600a401d8a2b258a290c04881270536294c346897900be000c907882b0fe61da43aa9339068229049d0811f2dca019c23f83d2812300a4031897900be000c907882b10ca00ec5158303142a4ce45208fd5107a0bbc0b281dd14a618348f08ce480c714c497482db2c26049c00180630122272c1818ac28123000c02f920f1056) (q (ReplayFast.packedGroup 6 0x8c015801f0c3211ac0bb95cb007220aca888865003a25ec01d91cd23720b6c331403b86ba3654293848e804700ac00f846b0076010c41987e100a24734011898d02ee2284a8892c505a1008e32d8619005611ac31c803b008620ac432801d009a008a028c619008620ac432846b0cb618e40158cb9053e198a026c1330cb203a423584e109a245040238421009a063c29480e51f3501362358c9f101900ee32d86190076008c171816510d220bc021d5cb2bbe0442011c17f13ae00e46958023139d00ee235965280571864235802b0076010c43d882b1066205443287e10902007421d804d0cb601444509653139d0146b2989d6809b196c015846b09b6186431c8bc300ea00ec43d882b102a120421d871710260e9c6a88197003e0152021c619007621ec4158865003a01440bf802b102a120421d846b0cb618e45e1807500860664b298051007611ac32d802b0c72186426d804d0301014630c803b10f620ac432801d00a234ac0308023939a2fd401140618076186443d882b102a120421d8717102611ac32d802b0c722f0c03a801f0086065c2708055874e45443e49141005a0fc489a83050e9632fa028c619007621ec4158815090210ec432801d08d6196c0158639178601d44eb80430332594c26d8a07009b0afc16d81c48087453cb2984da807711ac30c865b005618e45e180750a161464088803900c227ca01cc2f523c500ae00f865b0056142c286853102ee261c34b974b12fe06dc8f1402b8cb6186400f87170a7a20ac40a848110ca0074298843b08d601d44bd965309b626147c5843d0a4e261a00fc65b003e11ac080816f00ea13847be401f803e011a011d2c5134d007e30c81010a36229c4158815090210ec235865b02de01d45e186392b7a21b494182f90c7619040118495003e174c0ff80830cb9008e2708f8a803f125420f947f133a1abc4f5401d85c6059200ac6992eb5000e00f802b017a007c00a801d0056087c0118003264e19741a0860d2775007e001802b0046007cb39801d162202a410f8062803f0074015821f0006014400f804d00aa00e401d804308be1adc32d80971395015600f802b004600744d2803905fa2a7a028c01d0056087c01180030e3628ac52989530d92052402186b70a160e542f092fd10aa201c048401f803e00e600e802b043e03b4011401f807200ec1a0801e807700ac067401f85b6005400e802b0046007c65a8b11134a0d1c1738b0516060284b2c864f0212026200fc01d0056087c001804301520074015821f00061c6c00f824d03c9007e2858015003a00ac10f80030e360284b2c80e9016e0284b2c810b05b61154b598379011e527c1ea83e922ce333c110932b03e6472c00f4015803a00ac10f8023002a000c38d82c100762e5cb39895314921b241a0861f0086142c6c2938514e2023a01dc003003a005416085bd0056087c02a802b00460054001800f0a620d045248095061100ae0288365005600ec054800304d6018e38d837c80a300ec00181e9044248544a887a2807700ac00e800316220a6c1b28127134a0c0cab98a9f10561abc4328b0300a219842858c5a8057000c01d806302da00aa031c063007500ae001803b00561c6c8f58a1480c7000cb098363024e07a411092150f4620bcab9403b803a00ac0098015058200ec51592e906c614bc0e08142807700ac28e922f105a1d4c00e8a9f0006004c03e804d002a21bc4d2806522ea031492083f107f637fc3658dfc80570074001871b0056049cb09875506820d6401d88d911b626945158b050a3a053405d80eb2519017e13585bd255500ae00e800300be4ba403195732d1a209c41487cb23ee01bc13588d911b62c0c515851d010a2c141a6802a80df000c0319573105221348fb882700be5a34974801d007214745fa88db160601bc0498b05010b0d641c686ef014d01be00186e92735018e00e800317ea269202fc6a7003a000c185805f051e26e4026864300c6209c90788c31a2250b2031c003003a26942de83750e3620e4355830680bf007400a800300be2fd4160405f85b6000c38d805f00722f544c0405f8006147412e8051803a000c0288b028073007409d8002803b000c01c850b00be01bc0428365003a018c28e809d26720c4452081270a46230a04ec0390a16017c03780630a3a021400e8003015a09c402686b103820da2031c05f010a007416d83650072142c03780030e36018c56182710169018e01c850b00be01bc042836514a64b145bb814d06e2007416d80030e364ce41888b67024e230c08f95730f82038cab4882703ba05ec39f9391017e0cf200ec05f010a0d9401c850b00de018c04e8a530a222e8c00e933901a22d9c093968d1395007602f808506ca027401c850b00de000c5618271003a049c18189ca803b01f45618a530a222e8c031850b0e5221bc461887123e237e40d982eb16ce339c106801c813b017c04283650072142c03780630006147406980ad04e2013406e81270e5221bc461822723e237e404e81b505d618ac5209119240e488a06ec03900be000c28e808501a602b41b2850b00de0c0c46140d38072142c02f806f072a1474042836500c64ce452080d1024e5a3446140d1a7ee06c40da916d120d021601c805f0a1601bc03192c5000607a411080852df60eac68588c3024e) (ReplayFast.packedGroup 6 0x19bc4b7801108122eac26a8f6d008202242da8057272254e433e80830ea201f4158800300a6040c01780c10b39020e03e807f8006094410c8213056a1bac1144057858a1c0c05985f906d500fe33f866f12de00442048bab00820cb404482cf000208ec0468087009a19f49da83ec806f1ebc0d782890401000616792cb0002424c6538449006e15b415981af0ae200fc8b394cf05b20d7c86d403f80065a2426592f9007e510431b90630542400201fc0af27220d2a01bcca70002510472580032126071c15c9689283e00fc22480af272201fc06c810901ae4ecc0fa805707de10d40da920327ee468401b4057841612ba000d6890f5e0a649c89441000249842b9941f025a0b7c01f8ca700060434b0992cb057213240fa892d07c6169411d8037810a00da000d2cb0ae6507c3d7812d007e5a2414c80b1294e020c000823b03164c0402b4083a882329c3d780032c26424c0e3968905324e4432d91cb010a050c04b80830221021615a82cc80ff01fc857408397ea26dc4d5808186a24c9a039c0e106a2075a037d6c5084e1084203406584724dacb8589e5035d017e9ba800100be128424e8061081a015420580652596122c044886f007a03a4023820d07ca106c9c883e300261ad48fa94a72476020426f80cb07b2064c32d854b068208ec03780071d1242b2037c003020600bc1ad82a11e1a1ac40e4908501de12a2017c02f05c22fd44db4065a6ea000402f84a1093a0184206805508164b2c97481090a62122c01e80e9008e0f9420d939107c647d435a8325042e086415a83a280bf4dd4032807525d2018401e811301aa5134a17800300be4e4423a4065a6ea29c4001800100c201d46f2806509c20c4402f806b993e0b549c8881d10f90196004920906310186030849d14e20cb404494e9006e000a030c86f059e00f4653800100e6015408b840b07c60f94030820d065a022426f80650ea2529c00196fb151e40dc48682a11d1237da032c86f059e00f4653800100e6015408b840b07c60f9403084d908d60cb48fa841d063e03a4032816f22ee016c8ae834104763a741248a590e360cec5fa89aa80cb329c0008073022e102c1f1820d0101018609886b501b6008202fc2250596085a02ec361277500b602a840c80530124038805f00de00b40148a7917f227b403295f1000500a6014810f046a00b40378dc10a82062441491f70272145c0014029805211ac11a802d00de37042a0882d10a21d4c413881f10561fcc024800900be017446880950bbe01a41e9923701261f94a5c930880bb017c030805f010600b453f823500de37042a0882d0092002442888d1076608d45f286db07aa178c4a24029846a00b40378dc10a8220b43a9804900be00a453f8bef00ba27ca014c02d00de08d46e08541105a0124004885110522134014817514f22fa42f1808480c301a45ee4029846a00b40378dc10092002402f80290a820624416875301220252014c235005a01bc6e08541104e207c984839b105a1d4c41491f710561da402480090cb6017c030806b13d2250c03285170ef245d40d6814102f200a449e4061846a00b40378dc10a82209c40f930907aa20b43a980490012017c02e8139266254244f389ab0db60ecc0308bdc80bb002403288d30a2a0cca016c16f00de0124004805f005a09b46ab95cb00d220ac41697550fe61d4c42880a507a602546f985de805b05bc03782350092002402f853d105620b43f988190ea6214404c817517f225244a5808f00d2234402e809515065d545ee83d30dd216e4052802d17424db4a558743024a0efa04cc2350a7a20b43a9816f0092002402f8093012b01a40644093846a14f4416875310561fcc024800900be024c08780690d164904063818d014606a4054882103ae0f542e982790869024e11a80490012017c048ca830b6e16ec29e882d10a2178c41587f300d25d541e981a9014a20849b691a728cd023e2d485de80df01840374083846a043c8f58b3880df023c11a804900121cf40418545105a1d4c06380a3012206245398bdd0ba601ba048c0490012023c0b0831f022e01f42948313262e0e7ca22408f810608d40248009011e045c2a29305105a1be43a980c701460334266408f831228c40549754810708d402480090e7a15144168753018e02a40418be516720f8406686da810714740248009046a15144168753018e02a4051805f0e7a020c107806f876601ba042c9690005020e2da8c91031a174c0eb406f80920024266811680c301a402fc05f00c1018e30a8002804b06a40a88155037a0094baa4061848e00cc38d845d0e7a2b74019806108ba0ecc5ee803280c31c6c02f8247079e01c4573899725c2093441381a90152207c55286db27ae0c4c1ea886115c1017e32d804880ab20440234051855a22c2026c76b0005010e00188d70e9d00eeaca80028057257400140239082000a00ec61908d6196c015801d004600ec2328043009a0604b2b95ca809b186400e80230076196c235802b08ca1dcc021c29f0a6218e465c403b8046196c235801d09b600ac07485310c72060c25583fb18c9008e00e802b003e1c5c30c846b02ee261401c95cb2a221dcc41782f91d7a06fc99c805f12ed007600f861908d6196c01d802302ee572c4158865003a594c4bd40238a62008a01dc0230a62))) (q (ReplayFast.packedGroup 6 0xf64038402782d6009c0408b22804f001400c8311004e1d445174027804e05ac28e920f105247dc4d493b901ee06a40d3876d0ec9009e002801906820d543e78a2e80472c545918b330fa2237a00fc00b16ad004e0028019002632d43578cac8027007c0098717002a26ac29884eb2811004e00981710e3626d4b318002803f007c1bf8211136a1c7c65a84fe803f14c400f802b12ed007e38f95730602478c41985310fc2059cb408002803b00540058b3901c200e40014015801600544db800b002a1c5c00280192ae620ac00e830b00062224590401d801600549748a3f000603dc17d801a802b1c5c1b281e9000614c4110801d12ee007c160932d1362310441387cb004600544d4402386924c2a00ec005003214c400186af195a1c5cb3195fd1459002e00280190016007401181cf136a4ba41b182db0616000c58f811f29860b040cf8b4f2802209c3e588df11c22ca2011c01d136a2cdc0b8928523c50076011801d004e074c0eb83010445009e00e8023196a1d7200ec0230016009c001801d05f61d7200ec1cf000a006400e82c125d20c2c4d395a111c226a2013c1d300060bec11140238016001400c8023004e4ba400181d3061657f40ae402780461a9c0eb800300e65c4a011d5cb1056219400586a7004606440118cb50cc5008e00186151682198a005c00b147a018c4bb93b705f6000a005c0230016009c1a981d6804f002c0119673166e1474001835507621b949cd400b8006008c28e8027241e565441491f700162ca41ac89b50a2e17545a794a72d69002e1aa851d2e22185440d800b003e26c416083590a42409a011c0030046009e01481708047000c1aa851d0e22483c41588271052219442680230d821af42ec86e30dce455c02c40238c2a0162009c53114790016101800500d20062005d595135100160118019004e0d941ac83630006001417b89b712ee00ec4d4400590de000c00980052406002a014d71103a5009e013801310de013c014803f1b6e05e40198d9c807f004c43780611c0900ce027817d0252381a014c0230032059c4bb8303032628f2013c02303d2004c0b780a12c2621bc9158d9d238e37f40138ba108d613847024027814236740e7807700f637fca2188e10d4622a4a268206804700a400c80231dba074a011c0190052000c1788e5480370b3402f829c8033263c019801300320f3c021812280330064019871b00260a6c557801b142600ec5518359131e21bc3e38067067605e4027401b85362abc0098751131e0b6c1114019802600a40388023155d003672587290866255c2ab85a507ce52a41f884ad1aa202e2005c0450003002c16780010892327c0209447001a183425284930022006c9c386730cd218ac001922b125a0cd440e8bab040a090c7e98341004e4ba41ac8257059a040c00c816306b60b8414f93e71c26030475a401980324f9c7ac829f2005009e0058041193e00342498011003648ac19a86730cd218ac4968bab059e511c2528fd3103a00041b68011056a415c0138f2a8037004464f800d094a00040058041288e15b43d783a5256a14c412c96fb04ca18da006cc9f00220004006823b2cb24eec0209447009a1124167800321d2006c0c982d3009e0a1c0608d1f0cbd006e915800b0082511c167856d056600dc13d833706950036000800b08920104a238c9f059e006c246803f002211640f4800323b2012c3d7856d0ae2014c006807d055a1e5c6db83ef0981014e0018295054a0d64848404b80061614025805117860a8479c404b834a59046e883eb0cf900fe0058041097900861538eb0803700040058c9f096210046a084492a2d002e19680890002002c2b682b30006006c0108037008e052a01bc57108ee141200dcc9f011201747b6896f281e0b3c020827b065a002c001801101120004010801b008e1024a5d81e906b20d7c1a28251058e14748a24021801606bc15987af1eda0a2401b83ef2451006e874807d06b20cc40fd86028017327c7b6804112de0cb40088089059e0004224803f07de011c20793910096002c18e82c9000648ac2a5808d083e49842e5842305225c3c010805b0366548c9fb801b068208ec017937921c100be02b80028037021c001400b8006000404480411eda00fc1f78c9f008e014c041896f0892012c167939109aa19bc33f846b065a004491582030946021421a85b5011a0a4c00d8065005e002c0068c51055a3c8c7858f251e5a1134794402f80fe1d44047802f00ce001a017c10305c200bc0b182ad00da1ac41c080c11b95023e9f381ea811b23046e895230476021e06f81de810b06d40e182d70435020e073844280a7327c01f804707de19fc7b6896f065a00440448001089215cc20f812d12e6000c03e80531786014427e405380a60a74153906d20ea3ac415e907080a701441508db9018239ca01fc66f0cfe01044b7832d00220224000844908122eac0ed892d000600fc142842500a501f6191800c807f1124167832d0082076c001867f0cde25bc64f801108122eac496858509463db40448001007e1a74097854b04f607d416282912a7210a4010805b0366548c9fb807d00af085c12882b52ebe0b1a01fc67f0cde25bc008840917560cb40448001089224b4001803f00a723a479b82b0807f1124167832d193e128c01f81e90cfe) (q (ReplayFast.packedGroup 6 0x34004800310de00143d791a52c9a0aa43db400d800e002e002800a80130224003c21d0006001c004800110de00143d791a506ae1eda003c21d000d0026196800310de001400082150f5e0024892800d19da0aac157829c801b00143d78001008a21bc892856d056608ec00e805b006e052a004c0050ada1ebc0d782b30002076400381e9009a00dc19b81a50512011c27092c10401001e00280030002011410a82b304760074003835906c20d7c0274007842a0014159823b003a15b40018001008a06bc008886f006e4be419f8015053900160038005001200040dc8267011215742b98cc4800f001c01e800503b5001e00180050012026a002c21d001a004c00682cd001a21bc003829d0002004410a800303b20224022800f00ae005c0208023000200ac02184c5000a08ec6a48024801f003443780070002004400780178182344a007c0030002004410a82a304aa00b400b83ab001e009c297802e802f08541518255000600440008585001a21bc0378089005a063c00b80590635005e251812d005e0d641498015800e0084479401381d2006a006c013001a0b3c02b400d80261d541ac834105361dc4001886f047607640008585042a49ec00a800d0c1a19a400b80e9247627ec03a8d5f2862114c03c803100ba040a00bc01300061d541ac82150ee221bc11d927b0536005400682570002005c708829f2c99005e00980030ee21d54437823b042a49ec14d83590482005400685850002005c203803503c5005e10a927b00021d54120835905361dc402a850b0faa040a006c00106b21ca44ab83b51c960ae454b85a5002e27ec00693ac802f0144000964d18ea3cda00ad27b0002017c044804504d6040a009c001003e003c0098017042a076401181e9002a006402580472926477c012c07500c1004e00f800303d20884012803b04921d04009402583b20854007801710de07a4000864f123e095490287ab0466546404581b31796095c031868500be1364b9280530089007e000803f0476090410a81d90072007c038836b00820094023887c807f21bc11d8241042a076401f8bf5049100fe3278255240a19f43d58dd12a3206ec0d9812b1796018c5d5858307ca00fa031c0010de219fc0f393ac804303040104061826e0b4c143402f848a00ba002c06b00090176122835a80b709141a24059848a10aa02bc0b30009014e12280de809f0914193404b863e0012021c2d5000901063818004807f0914162403b848a0ad201cd02f000900d612282968067091414a402b9d2a0012014c8850009009e1228252804b20740024023a722001200fcba50009007643f8004803308bc0024015845a0012009c5bd12a9002e12c849a800b0074012800b03ae1c6c0028341135600a459c802306be28c4275851d251a06a40d381ab267e061c126400b803e001600986a70046002c0028019002a193c18780a6802b004c005800500321d5400980030e2200944d58b9b1629004e01280151672003c0094015800a00643aa8014803f0d6400f4025804a0076009801c804b0094015802700060d441844027800600ac1a8850f004e14c401180250e3a248c45a89b12d6626b2015c02706fe14c412889b7005603b2013c033006a00e4013850f0a2228fa013c033006a00e4012803b147e28e428c82c126b657ac0138c6d146d00ee019803500720094b39851b16a20b049ad95eb004e31b45a54039804a00cc01a837f09a60c2201ac035059100ce1bf8071004500ae1798002804f00945199673167d00961bf802501c201c4012801301c100960e987131246000a011c01f004e008c59c80250686000a012c01f00462ce41288a588047009c011802502a605640154025803e009c019803b1461008e00f82350046007c00181d71246074a011c02700460b0428c8025068e0c22012c023058214649078829109a009c346801f00065dac45c4023803a007c01380050032572c41588270f7e1f2c40f8033014214bc001976b004a00fc01180391666143c98591dd2632088413b83d5223e339a01cd1cf08aa24b2011c003003e009c0118b15056a00e201fc01f004e001400c82db061e008c58a8039813e5b0459840258006007c013803311ca238cae588270f9605bc002801900720c3c58a89ab004a0ca201cc0030a5e028400f80270066239447195cb104e1f2c0b7868d000a00644d58025065250141958b1504ee088432795192676339c05581bb0366447c59683e502b500ce1a39326803f009c0198038803b007400f4039807226dc00a9613007625da01cc29b002900ce01980050032005401f803906821d5201fc00500320f640704039802a00cc14d80150e36001400c83110a8a019c97493f7105228fc0d9800323ee22ec07b961f16a219dc16086d302422d2a00ac0150026007a019c033039e001400c93f7001500ce01380330e1e1a3400280190072002c3aa93f700060d040d98d2b0582572c4158827105a1da43e58753007e135451b80672892048433b829f055a03ecb08940503fa165c0d49193018500fe01380031a560b04002801900160c4434682cd05c228b467388470002183474c850b281500e601d80268067001400c815302b2002c18892e90057446c0b3402782d6009c59480151646084c00182f50eb9009e0148b2b004e000a014c0050032) (ReplayFast.packedGroup 3 0x500920014005856d0aea082408a8009000e0704b7d800100be21bc00180af167a469401980228017001c96580010012001c02f803d000a002c001886f0f5e1edc8d293bb14a231a2005c0092df600144d781af05660004003805f06c2533c43787af25f2093a004c00700be0014004886f000600043d7827f0936002c8d28c690f6d002e002856d04fe0acc00481e9000e00f401b833722cd00261678009000e017c01e800510de000c11d800b0052003400082b304fe4694ad8805b0542533c708400d90de0024003805f00022cf2004c0050f5d001e00080070382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38249 : (runProg 6 (evenMask 217) (s38249,get4 s38249 0) p38249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h116 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u48 (R u36 (R u8 Z2048 8) 36) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38249 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7496 u44 44) u88 88),(R u1 Z4 1)⟩,⟨(R Z969 u81 81),(R Z5040 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1968 102),Z5817,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),(R (R Z6799 u40 40) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R Z7590 u40 40),(R u65 Z221 65)⟩,⟨Z1247,Z5166,Z1247,Z1247⟩,⟨(R Z2159 u44 44),Z6124,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u116 Z3115 116),(R Z6896 u44 44),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z478,(R Z4380 u90 90),(R Z7734 u40 40),Z478⟩,⟨Z1413,Z5312,Z1413,Z1413⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R (R Z7029 u44 44) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4913 u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1617,(R Z5539 u90 90),Z1617,Z1617⟩,⟨(R u116 Z2678 116),Z6672,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3463,(R (R Z7156 u40 40) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3735,(R (R Z7515 u40 40) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨Z2988,(R Z6822 u40 40),Z2988,Z2988⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4104 u76 76),Z7639,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1292,Z5209,Z1292,Z1292⟩,⟨Z2177,(R Z6238 u88 88),Z2177,Z2177⟩,⟨(R u127 Z3165 127),(R Z6949 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4424,(R (R Z7777 u40 40) u44 44),(R u15 Z519 15)⟩,⟨Z1464,Z5442,Z1464,Z1464⟩,⟨(R u102 Z2379 102),Z6460,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3291 127),(R Z7085 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R Z4935 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6720,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R Z7316 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3810,(R Z7538 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5102 u90 90),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2089,(R Z6010 u44 44),Z2089,Z2089⟩,⟨(R u63 Z3024 63),Z6844,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u8 Z365 8),Z4184,(R (R Z7671 u40 40) u118 118),(R u8 Z365 8)⟩,⟨Z1364,(R Z5233 u90 90),Z1364,Z1364⟩,⟨Z2218,Z6292,Z2218,Z2218⟩,⟨Z3203,(R Z6975 u40 40),Z3203,Z3203⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4524,(R (R Z7826 u40 40) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1500,Z5488,Z1500,Z1500⟩,⟨(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48),(R Z6516 u44 44),(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48)⟩,⟨Z3328,Z7109,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4972 u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5651,Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z6739,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,Z7387,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3849,(R (R (R Z7559 u44 44) u88 88) u118 118),(R u8 Z147 8)⟩,⟨Z1187,Z5124,Z1187,Z1187⟩,⟨Z2130,Z6060,Z2130,Z2130⟩,⟨(R Z3094 u44 44),(R Z6872 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4324,Z7696,(R u65 Z449 65)⟩,⟨Z1397,Z5263,Z1397,Z1397⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6356 u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3234 63),(R Z7002 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4664,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),(R Z5515 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2547 49),(R Z6584 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7132 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z935,(R Z4999 u76 76),Z935,Z935⟩,⟨(R u102 Z1899 102),Z5729,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2883 u40 40),Z6775,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3619,Z7434,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R Z7501 u88 88),(R u1 Z15 1)⟩,⟨Z978,(R Z5049 u76 76),Z978,Z978⟩,⟨(R (R u102 Z1974 102) u118 118),Z5840,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2958 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),Z7596,(R u65 Z233 65)⟩,⟨Z1260,Z5173,Z1260,Z1260⟩,⟨Z2165,Z6136,Z2165,Z2165⟩,⟨(R u63 Z3125 63),Z6920,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z492,(R Z4395 u90 90),(R (R Z7749 u40 40) u44 44),Z492⟩,⟨Z1420,(R Z5424 u90 90),Z1420,Z1420⟩,⟨Z2347,Z6412,Z2347,Z2347⟩,⟨(R u127 Z3263 127),(R Z7036 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4918 u76 76),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1644,(R Z5563 u90 90),Z1644,Z1644⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6685 u44 44),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R Z7520 u88 88) u118 118),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z5072,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,Z5978,Z2019,Z2019⟩,⟨Z2992,(R Z6827 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4124,Z7646,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1300,Z5217,Z1300,Z1300⟩,⟨Z2181,Z6248,Z2181,Z2181⟩,⟨Z3182,(R Z6953 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R (R Z7789 u44 44) u118 118),(R u15 Z531 15)⟩,⟨Z1470,Z5452,Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R Z6474 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3297 127),(R Z7089 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4954 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1726 36),(R Z5586 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2764,Z6725,Z2764,Z2764⟩,⟨Z3547,Z7333,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R (R Z7544 u88 88) u118 118),(R u1 Z100 1)⟩,⟨Z1142,(R Z5108 u90 90),Z1142,Z1142⟩,⟨Z2105,(R Z6024 u118 118),Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6852,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4200 u90 90),(R Z7678 u44 44),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨Z2235,Z6304,Z2235,Z2235⟩,⟨Z3215,(R Z6980 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z618,Z4533,(R Z7833 u44 44),Z618⟩,⟨Z1506,Z5496,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6532,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,(R Z7113 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4977 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),Z5661,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6743 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3585,(R (R Z7404 u40 40) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u36 (R u8 Z160 8) 36),Z3863,(R (R Z7566 u88 88) u118 118),(R u36 (R u8 Z160 8) 36)⟩,⟨Z1191,Z5131,Z1191,Z1191⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R u116 Z3099 116),(R Z6877 u44 44),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z459,Z4348,(R Z7703 u118 118),Z459⟩,⟨Z1401,Z5292,Z1401,Z1401⟩,⟨Z2312,(R Z6364 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3241 63),Z7008,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4688,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1546 86),(R Z5521 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2607 49),(R Z6604 u40 40),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3434,(R Z7138 u40 40),Z3434,Z3434⟩⟩,⟨⟨Z940,(R Z5005 u76 76),Z940,Z940⟩,⟨(R u102 Z1906 102),Z5733,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 Z2902 116),Z6781,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3637,(R Z7446 u40 40),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R (R Z7505 u40 40) u88 88),(R u65 Z21 65)⟩,⟨(R u82 Z998 82),(R Z5056 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1989,Z5851,Z1989,Z1989⟩,⟨Z2976,(R Z6813 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z247,(R (R Z4067 u76 76) u90 90),(R Z7617 u40 40),Z247⟩,⟨Z1280,Z5181,Z1280,Z1280⟩,⟨Z2169,(R Z6150 u44 44),Z2169,Z2169⟩,⟨(R u63 Z3140 63),Z6928,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4409 u90 90),Z7755,(R (R Z508 u76 76) u90 90)⟩,⟨Z1438,(R Z5430 u90 90),Z1438,Z1438⟩,⟨(R u48 Z2352 48),Z6434,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7067,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z709,(R (R Z4923 u76 76) u90 90),Z709,Z709⟩,⟨(R Z1656 u88 88),(R Z5567 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),Z6698,(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,⟨Z3506,Z7169,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R (R Z7526 u44 44) u88 88),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),Z5091,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,Z5986,Z2027,Z2027⟩,⟨(R Z3012 u114 114),(R Z6832 u40 40),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4136 u90 90),Z7651,(R u79 Z341 79)⟩,⟨(R Z1310 u18 18),(R Z5222 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2185,Z6256,Z2185,Z2185⟩,⟨Z3194,Z6959,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R Z7802 u40 40),(R u79 Z556 79)⟩,⟨Z1480,Z5458,Z1480,Z1480⟩,⟨Z2393,Z6490,Z2393,Z2393⟩,⟨Z3318,(R Z7094 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4961 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5601,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6730,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3557,(R Z7338 u44 44),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R (R Z7548 u40 40) u88 88),(R u65 Z126 65)⟩,⟨Z1155,(R Z5113 u90 90),Z1155,Z1155⟩,⟨Z2112,Z6038,Z2112,Z2112⟩,⟨(R u127 Z3056 127),Z6862,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4232,Z7684,(R u1 Z415 1)⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨(R Z3224 u118 118),(R Z6987 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4548,(R (R Z7848 u44 44) u118 118),(R u15 Z630 15)⟩,⟨Z1513,Z5502,Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R Z6552 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,Z7118,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4984 u76 76),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z5700,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨(R u127 Z2850 127),(R Z6765 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3595,(R Z7410 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3874,Z7572,(R (R Z190 u72 72) u100 100)⟩,⟨(R u8 Z1201 8),Z5137,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2143,Z6106,Z2143,Z2143⟩,⟨(R u116 Z3106 116),(R Z6887 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z465,Z4364,(R Z7714 u40 40),Z465⟩,⟨Z1405,Z5297,Z1405,Z1405⟩,⟨(R Z2321 u47 47),(R Z6380 u88 88),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 Z3250 127),(R (R Z7017 u40 40) u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,Z4728,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5527 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6636 u40 40) u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3451,Z7144,Z3451,Z3451⟩⟩,⟨⟨Z950,(R Z5010 u76 76),Z950,Z950⟩,⟨(R u102 Z1952 102),Z5740,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2921 49),(R Z6788 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3652,Z7457,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R (R Z7510 u88 88) u118 118),(R u65 Z27 65)⟩,⟨(R u116 Z1006 116),Z5061,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2004,Z5868,Z2004,Z2004⟩,⟨Z2981,Z6818,Z2981,Z2981⟩⟩,⟨⟨(R u86 Z281 86),(R Z4080 u76 76),Z7633,(R u86 Z281 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5190,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2173,(R Z6164 u118 118),Z2173,Z2173⟩,⟨(R u127 Z3154 127),(R Z6941 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4415 u90 90),(R Z7762 u44 44),Z512⟩,⟨(R (R Z1444 u76 76) u90 90),Z5437,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u48 Z2360 48),Z6450,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3271 63),Z7081,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z716,(R Z4929 u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5574 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6715,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7308 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3771,(R (R Z7532 u40 40) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u81 81),Z5097,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z5996,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R (R Z3017 u90 90) u114 114),Z6838,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R Z349 u72 72),Z4160,(R Z7660 u40 40),(R Z349 u72 72)⟩,⟨Z1350,(R Z5228 u90 90),Z1350,Z1350⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨Z3198,Z6971,Z3198,Z3198⟩⟩,⟨⟨Z568,Z4496,(R Z7819 u40 40),Z568⟩,⟨Z1495,Z5463,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6500,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7102 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4966 u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1772 36),Z5632,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u63 Z2811 63),Z6735,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3563,(R Z7355 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R Z7553 u88 88),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),Z5119,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2119,Z6052,Z2119,Z2119⟩,⟨(R u127 Z3063 127),(R (R Z6867 u40 40) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4313 u90 90),(R Z7690 u40 40),(R u65 Z440 65)⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6346,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3228 u118 118),(R Z6994 u40 40),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4632,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1528 86),(R Z5509 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2535 113),Z6566,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7124,Z3412,Z3412⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z4991 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1886,Z5707,Z1886,Z1886⟩,⟨Z2863,Z6769,Z2863,Z2863⟩,⟨Z3614,(R Z7429 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,(R Z7581 u40 40),(R u1 Z200 1)⟩,⟨Z1236,Z5143,Z1236,Z1236⟩,⟨Z2153,(R Z6116 u88 88),Z2153,Z2153⟩,⟨(R u116 Z3111 116),Z6892,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z472,(R Z4372 u90 90),(R Z7726 u44 44),Z472⟩,⟨Z1409,Z5305,Z1409,Z1409⟩,⟨Z2329,(R (R Z6394 u88 88) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R Z7022 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R (R Z4907 u76 76) u90 90),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5534 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6654 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩,⟨⟨(R Z964 u81 81),(R Z5035 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1959 102),Z5746,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2940 113),(R Z6794 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3665,(R Z7490 u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R Z7497 u88 88),(R u1 Z6 1)⟩,⟨Z970,(R Z5041 u76 76),Z970,Z970⟩,⟨(R (R u102 Z1971 102) u118 118),Z5831,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6800 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3918 u90 90),(R Z7592 u44 44),(R u65 Z225 65)⟩,⟨Z1248,Z5170,Z1248,Z1248⟩,⟨(R Z2162 u44 44),Z6126,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u116 Z3117 116),Z6897,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z481,(R Z4389 u90 90),(R Z7736 u44 44),Z481⟩,⟨Z1414,(R Z5418 u90 90),Z1414,Z1414⟩,⟨Z2343,Z6406,Z2343,Z2343⟩,⟨(R u127 Z3259 127),(R Z7030 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4914 u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1629 u16 16),(R Z5540 u90 90),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2680 116),(R Z6674 u44 44),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3465,(R Z7157 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7516 u88 88),Z35⟩,⟨Z1037,Z5068,Z1037,Z1037⟩,⟨Z2013,Z5968,Z2013,Z2013⟩,⟨Z2989,Z6823,Z2989,Z2989⟩⟩,⟨⟨Z300,(R Z4112 u76 76),(R Z7641 u118 118),Z300⟩,⟨Z1294,Z5210,Z1294,Z1294⟩,⟨Z2178,Z6242,Z2178,Z2178⟩,⟨(R u127 Z3166 127),(R Z6950 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4428,(R (R Z7780 u40 40) u118 118),(R u15 Z524 15)⟩,⟨Z1465,Z5443,Z1465,Z1465⟩,⟨Z2380,Z6464,Z2380,Z2380⟩,⟨(R u127 Z3292 127),(R Z7086 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z722,(R Z4936 u76 76),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6721,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R (R Z7318 u88 88) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R (R Z7539 u40 40) u88 88),Z88⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5103 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2090,(R Z6012 u44 44),Z2090,Z2090⟩,⟨(R u63 Z3025 63),(R Z6846 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4188,(R Z7672 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1366,(R Z5234 u90 90),Z1366,Z1366⟩,⟨Z2219,(R Z6294 u88 88),Z2219,Z2219⟩,⟨Z3209,Z6976,Z3209,Z3209⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4525,(R (R Z7828 u40 40) u118 118),(R (R Z588 u16 16) u44 44)⟩,⟨Z1501,Z5491,Z1501,Z1501⟩,⟨(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48),Z6518,(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48)⟩,⟨Z3372,Z7110,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4973 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),Z5652,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z6740,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,(R Z7399 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3854,(R (R Z7560 u44 44) u88 88),(R u8 Z152 8)⟩,⟨(R u8 Z1188 8),Z5125,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z2131,Z6062,Z2131,Z2131⟩,⟨(R (R Z3095 u44 44) u52 52),Z6873,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z4325,Z7697,(R u65 Z450 65)⟩,⟨Z1398,Z5265,Z1398,Z1398⟩,⟨Z2295,(R Z6358 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z7004 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4672,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),(R Z5518 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z7133,Z3420,Z3420⟩⟩,⟨⟨Z936,(R Z5000 u76 76),Z936,Z936⟩,⟨(R u102 Z1900 102),Z5730,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z6777 u118 118),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,⟨Z3620,Z7435,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,(R Z7502 u88 88),(R u1 Z18 1)⟩,⟨Z987,(R Z5050 u76 76),Z987,Z987⟩,⟨(R (R u102 Z1975 102) u118 118),Z5842,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2961,(R Z6805 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R Z4056 u76 76),(R Z7600 u44 44),(R u65 Z237 65)⟩,⟨Z1273,Z5175,Z1273,Z1273⟩,⟨Z2166,Z6140,Z2166,Z2166⟩,⟨(R u63 Z3127 63),(R Z6925 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z503,(R Z4396 u90 90),(R (R Z7752 u40 40) u118 118),Z503⟩,⟨Z1425,(R Z5426 u90 90),Z1425,Z1425⟩,⟨Z2348,Z6416,Z2348,Z2348⟩,⟨Z3264,(R Z7054 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z4919 u76 76),Z703,Z703⟩,⟨(R Z1653 u88 88),(R Z5564 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R Z2695 u114 114) 116),(R Z6686 u44 44),(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3501,(R Z7163 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7521 u88 88),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),(R Z5088 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,Z5980,Z2022,Z2022⟩,⟨Z2994,Z6828,Z2994,Z2994⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4132,(R Z7647 u44 44),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1301,Z5219,Z1301,Z1301⟩,⟨Z2182,Z6250,Z2182,Z2182⟩,⟨Z3185,(R (R Z6954 u44 44) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R Z7790 u44 44),(R u79 Z550 79)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨Z2384,(R Z6476 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3299 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4955 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u36 Z1728 36),Z5587,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R Z2775 u22 22),(R Z6726 u44 44),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3551,Z7335,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R Z7545 u88 88),(R u1 Z104 1)⟩,⟨Z1150,(R Z5109 u90 90),Z1150,Z1150⟩,⟨Z2107,Z6028,Z2107,Z2107⟩,⟨(R u127 Z3049 127),(R Z6858 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4208,(R (R Z7680 u44 44) u118 118),Z406⟩,⟨Z1376,Z5244,Z1376,Z1376⟩,⟨Z2236,Z6306,Z2236,Z2236⟩,⟨Z3216,Z6981,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z619 15),Z4535,(R Z7836 u44 44),(R u15 Z619 15)⟩,⟨Z1507,Z5498,Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z6536,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z7114,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4978 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,(R Z7405 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3864,Z7567,(R u36 Z161 36)⟩,⟨(R u8 Z1192 8),Z5133,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2136,(R Z6094 u118 118),Z2136,Z2136⟩,⟨Z3100,(R Z6879 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z460,Z4357,Z7704,Z460⟩,⟨Z1402,Z5293,Z1402,Z1402⟩,⟨Z2313,(R Z6370 u88 88),Z2313,Z2313⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7012,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4704,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1549 u90 90),(R Z5524 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2609 49),(R Z6610 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3436,(R Z7140 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z941,(R Z5006 u76 76),Z941,Z941⟩,⟨(R u102 Z1907 102),Z5735,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6783,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3639,(R Z7448 u44 44),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7506 u88 88),(R u65 Z23 65)⟩,⟨(R u82 Z999 82),Z5058,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5852,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2977,Z6814,Z2977,Z2977⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4068 u76 76) u90 90),(R Z7626 u44 44),(R u8 Z249 8)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5184,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2170,(R Z6152 u44 44),Z2170,Z2170⟩,⟨(R u127 Z3151 127),Z6931,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4411 u90 90),Z7758,(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5431,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2354,Z6436,Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z7068 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,(R Z4924 u76 76),Z710,Z710⟩,⟨(R Z1657 u88 88),(R Z5569 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6700,Z2700,Z2700⟩,⟨Z3510,(R Z7172 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7527 u88 88),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),Z5094,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,Z5988,Z2028,Z2028⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6834 u44 44),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R Z7653 u40 40),(R u79 Z343 79)⟩,⟨Z1341,(R Z5223 u90 90),Z1341,Z1341⟩,⟨Z2186,Z6262,Z2186,Z2186⟩,⟨Z3195,(R Z6964 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4472,Z7807,(R u79 Z557 79)⟩,⟨Z1482,Z5459,Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6492,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3319,Z7095,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),(R Z4963 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),Z6732,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3559,(R Z7341 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R (R Z7550 u40 40) u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z1167,(R Z5114 u90 90),Z1167,Z1167⟩,⟨Z2113,Z6042,Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R Z6863 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4245,(R Z7687 u118 118),(R u1 Z426 1)⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨Z2241,(R Z6330 u44 44),Z2241,Z2241⟩,⟨(R Z3225 u118 118),Z6988,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z631 15),Z4552,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1516,Z5506,Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6556,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7119,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z5701,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨(R u127 Z2852 127),Z6766,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3596,Z7422,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3875,(R Z7573 u44 44),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u8 Z1202 8),Z5140,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2144,Z6108,Z2144,Z2144⟩,⟨(R u116 Z3108 116),Z6888,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z466,Z4368,(R (R Z7716 u40 40) u118 118),Z466⟩,⟨Z1406,Z5301,Z1406,Z1406⟩,⟨Z2326,(R (R Z6382 u44 44) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z7018 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z677,Z4732,Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6640 u40 40),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3452,(R Z7145 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z951,(R Z5011 u76 76),Z951,Z951⟩,⟨(R u102 Z1954 102),Z5741,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2927 49),Z6789,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3654,Z7467,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7511 u88 88),(R u65 Z28 65)⟩,⟨(R u82 Z1010 82),Z5062,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2006,Z5872,Z2006,Z2006⟩,⟨Z2984,Z6819,Z2984,Z2984⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4092 u76 76),Z7634,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1287 u81 81),Z5191,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2174,Z6166,Z2174,Z2174⟩,⟨(R u127 Z3162 127),Z6945,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4416 u90 90),(R Z7764 u118 118),(R u15 Z513 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5438,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u48 Z2361 48),Z6452,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7082 u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z718,(R Z4930 u76 76),Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5575 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6716,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,(R Z7310 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R (R Z7534 u44 44) u88 88),(R u65 Z68 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5099,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨Z3018,Z6839,Z3018,Z3018⟩⟩,⟨⟨(R u8 Z354 8),Z4168,(R Z7662 u44 44),(R u8 Z354 8)⟩,⟨Z1356,(R Z5229 u90 90),Z1356,Z1356⟩,⟨(R (R Z2212 u44 44) u47 47),Z6280,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3199,Z6972,Z3199,Z3199⟩⟩,⟨⟨Z573,Z4504,(R Z7822 u40 40),Z573⟩,⟨Z1496,Z5481,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6502,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7106,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4967 u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5635,Z1783,Z1783⟩,⟨(R u63 Z2814 63),Z6736,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3566,(R Z7357 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3845,(R (R Z7555 u88 88) u118 118),Z139⟩,⟨(R Z1177 u88 88),Z5120,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,Z6054,Z2121,Z2121⟩,⟨Z3071,(R Z6868 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4315 u90 90),(R Z7692 u44 44),(R u65 Z441 65)⟩,⟨Z1394,Z5257,Z1394,Z1394⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6350 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3229 u118 118),Z6995,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R Z5510 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6568,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,Z7127,Z3413,Z3413⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z4994 u76 76),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1892 u38 38),Z5725,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2874,(R Z6772 u40 40),Z2874,Z2874⟩,⟨Z3616,Z7430,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,(R Z7583 u44 44),(R u1 Z201 1)⟩,⟨Z1238,Z5145,Z1238,Z1238⟩,⟨Z2154,Z6118,Z2154,Z2154⟩,⟨(R u116 Z3112 116),Z6893,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z473,(R Z4376 u90 90),(R Z7728 u118 118),Z473⟩,⟨Z1410,Z5306,Z1410,Z1410⟩,⟨Z2331,(R Z6398 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3255 127),Z7023,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R Z4908 u76 76),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5535 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6656 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7152 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R Z965 u81 81),(R Z5036 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1961 102),Z5750,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2943 113),(R Z6795 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3666,(R Z7491 u88 88),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R (R Z7499 u88 88) u118 118),(R u1 Z8 1)⟩,⟨Z975,(R Z5044 u76 76),Z975,Z975⟩,⟨(R u102 Z1972 102),Z5837,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2955 113),(R (R Z6801 u44 44) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3922,Z7593,(R u65 Z226 65)⟩,⟨Z1256,Z5171,Z1256,Z1256⟩,⟨Z2163,Z6128,Z2163,Z2163⟩,⟨Z3120,(R Z6899 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z483,(R Z4391 u90 90),(R Z7741 u40 40),Z483⟩,⟨Z1416,(R Z5419 u90 90),Z1416,Z1416⟩,⟨Z2344,Z6408,Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R Z7032 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4915 u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1630 u16 16),(R Z5541 u90 90),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u116 Z2682 116),(R Z6676 u44 44),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3467,(R Z7158 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R Z7517 u44 44) u88 88),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),Z5070,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2015,Z5972,Z2015,Z2015⟩,⟨Z2990,(R Z6824 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R Z4116 u76 76),Z7642,(R u15 (R u8 Z302 8) 15)⟩,⟨Z1295,Z5211,Z1295,Z1295⟩,⟨Z2179,Z6244,Z2179,Z2179⟩,⟨Z3175,(R Z6951 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z525 15),Z4440,(R Z7781 u40 40),(R u15 Z525 15)⟩,⟨Z1468,Z5447,Z1468,Z1468⟩,⟨Z2381,(R Z6468 u40 40),Z2381,Z2381⟩,⟨(R u127 Z3294 127),(R Z7087 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R (R Z4952 u76 76) u90 90),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5584 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),Z6723,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3545,(R Z7319 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R Z7541 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z1129,(R Z5104 u90 90),Z1129,Z1129⟩,⟨Z2096,Z6016,Z2096,Z2096⟩,⟨(R u63 Z3036 63),Z6847,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4197 u90 90),(R Z7673 u44 44),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨Z2223,Z6298,Z2223,Z2223⟩,⟨Z3210,(R Z6977 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4528,(R Z7829 u40 40),(R (R Z590 u16 16) u44 44)⟩,⟨Z1503,Z5492,Z1503,Z1503⟩,⟨(R u48 (R (R (R (R Z2479 u16 16) u40 40) u44 44) u47 47) 48),(R Z6526 u118 118),(R u48 (R (R (R (R Z2479 u16 16) u40 40) u44 44) u47 47) 48),(R u48 (R (R (R (R Z2479 u16 16) u40 40) u44 44) u47 47) 48)⟩,⟨Z3375,(R Z7111 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4974 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),Z5656,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6741 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3581,(R Z7400 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3860,(R (R Z7562 u88 88) u118 118),(R u8 Z158 8)⟩,⟨Z1189,Z5126,Z1189,Z1189⟩,⟨Z2133,Z6068,Z2133,Z2133⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6874 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z4327,(R Z7698 u40 40),(R u65 Z452 65)⟩,⟨Z1399,Z5266,Z1399,Z1399⟩,⟨Z2300,(R Z6360 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7005,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4676,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),(R Z5519 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2567 u18 18) u52 52),(R Z6596 u118 118),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,⟨Z3432,(R Z7135 u118 118),Z3432,Z3432⟩⟩,⟨⟨Z937,(R Z5001 u76 76),Z937,Z937⟩,⟨(R u102 Z1901 102),Z5731,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2885 u40 40) u52 52),Z6778,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,⟨Z3632,Z7436,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R Z7503 u88 88),(R u65 Z19 65)⟩,⟨(R (R Z993 u18 18) u52 52),(R Z5054 u76 76),(R (R Z993 u18 18) u52 52),(R (R Z993 u18 18) u52 52)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5846,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2965,Z6806,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4064 u76 76),(R Z7603 u118 118),(R u65 Z239 65)⟩,⟨Z1274,Z5177,Z1274,Z1274⟩,⟨Z2167,(R Z6144 u40 40),Z2167,Z2167⟩,⟨(R u63 Z3128 63),Z6926,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4400 u90 90),(R Z7753 u40 40),(R (R Z506 u76 76) u90 90)⟩,⟨Z1427,(R Z5428 u90 90),Z1427,Z1427⟩,⟨(R u48 Z2349 48),(R Z6430 u44 44),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3265 63),Z7056,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4920 u76 76),Z704,Z704⟩,⟨(R Z1654 u88 88),(R Z5565 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),(R Z6688 u44 44),(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3503,(R (R Z7165 u44 44) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R (R Z7524 u40 40) u88 88),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),Z5089,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,Z5982,Z2024,Z2024⟩,⟨Z2997,Z6829,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),(R Z4133 u90 90),Z7648,(R u15 Z320 15)⟩,⟨Z1304,Z5220,Z1304,Z1304⟩,⟨Z2183,Z6252,Z2183,Z2183⟩,⟨Z3188,(R Z6955 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R Z7792 u118 118),(R u79 Z551 79)⟩,⟨Z1473,Z5456,Z1473,Z1473⟩,⟨(R u102 Z2391 102),(R Z6486 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3316 u112 112),(R Z7091 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4958 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),Z5591,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6727,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3553,(R Z7336 u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R (R Z7546 u40 40) u88 88),(R u65 Z117 65)⟩,⟨Z1153,(R Z5110 u90 90),Z1153,Z1153⟩,⟨Z2108,Z6030,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z6859,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4212,(R Z7681 u44 44),(R u1 Z408 1)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨Z2237,Z6310,Z2237,Z2237⟩,⟨Z3219,(R Z6985 u40 40),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),Z4536,Z7839,(R u15 Z621 15)⟩,⟨Z1510,Z5500,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6544 u40 40),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z7116 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),(R Z4979 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1822 36),Z5690,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2847 127),(R Z6746 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3591,(R Z7407 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3866,Z7570,(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1199 8),Z5135,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2141,Z6098,Z2141,Z2141⟩,⟨Z3101,Z6880,Z3101,Z3101⟩⟩,⟨⟨Z462,Z4359,(R Z7705 u40 40),Z462⟩,⟨Z1403,Z5295,Z1403,Z1403⟩,⟨(R Z2318 u47 47),(R (R Z6376 u40 40) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3248 127),Z7015,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z4708,Z669,Z669⟩,⟨Z1553,(R Z5525 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z7141,Z3437,Z3437⟩⟩,⟨⟨Z948,(R Z5007 u76 76),Z948,Z948⟩,⟨Z1923,Z5736,Z1923,Z1923⟩,⟨Z2912,(R Z6786 u40 40),Z2912,Z2912⟩,⟨Z3641,Z7449,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7507 u44 44) u88 88),(R u65 Z24 65)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R Z5059 u90 90),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5856,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2978,(R Z6816 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z258 8),(R Z4072 u76 76),Z7629,(R u8 Z258 8)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5185,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2171,Z6156,Z2171,Z2171⟩,⟨(R u127 Z3152 127),Z6934,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4412 u90 90),(R Z7759 u44 44),(R Z510 u90 90)⟩,⟨(R Z1442 u90 90),Z5432,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2355,(R Z6442 u118 118),Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R Z7077 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z713,(R Z4925 u76 76),Z713,Z713⟩,⟨Z1659,(R Z5570 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6710 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7295,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3765,(R (R Z7529 u88 88) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1063,Z5095,Z1063,Z1063⟩,⟨Z2029,Z5990,Z2029,Z2029⟩,⟨(R (R Z3015 u90 90) u114 114),Z6835,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z344 79),Z4144,(R Z7655 u44 44),(R u79 Z344 79)⟩,⟨Z1343,(R Z5224 u90 90),Z1343,Z1343⟩,⟨Z2187,(R Z6274 u44 44),Z2187,Z2187⟩,⟨Z3196,Z6967,Z3196,Z3196⟩⟩,⟨⟨(R Z562 u76 76),Z4484,(R Z7811 u44 44),(R Z562 u76 76)⟩,⟨Z1491,Z5461,Z1491,Z1491⟩,⟨(R Z2397 u112 112),Z6494,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4964 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),Z5606,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2806,Z6733,Z2806,Z2806⟩,⟨Z3560,Z7343,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R (R Z7551 u40 40) u88 88),(R u65 Z128 65)⟩,⟨Z1168,Z5115,Z1168,Z1168⟩,⟨Z2115,(R Z6046 u88 88),Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R (R Z6864 u40 40) u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,Z7688,(R u65 Z434 65)⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨Z2271,(R Z6332 u44 44),Z2271,Z2271⟩,⟨Z3226,(R Z6990 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z632 15),Z4624,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z6562 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7121 u40 40),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨Z2855,Z6767,Z2855,Z2855⟩,⟨Z3601,Z7426,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3878,Z7574,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1204 u22 22),Z5141,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2145,Z6110,Z2145,Z2145⟩,⟨Z3109,Z6889,Z3109,Z3109⟩⟩,⟨⟨Z470,(R Z4369 u90 90),(R Z7717 u40 40),Z470⟩,⟨Z1407,Z5302,Z1407,Z1407⟩,⟨Z2327,(R (R Z6384 u44 44) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R (R Z7020 u40 40) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z679,(R Z4904 u76 76),Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5530 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6648 u40 40) u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3454,(R Z7147 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z960,(R Z5031 u76 76),Z960,Z960⟩,⟨(R u102 Z1955 102),Z5742,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2929 49),(R Z6791 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3656,Z7478,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7512 u88 88),(R u65 Z30 65)⟩,⟨(R u116 (R u82 Z1011 82) 116),Z5065,(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z2007,Z5956,Z2007,Z2007⟩,⟨Z2986,Z6820,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z290 86),(R Z4096 u76 76),(R Z7636 u40 40),(R u86 Z290 86)⟩,⟨Z1289,Z5192,Z1289,Z1289⟩,⟨Z2175,Z6168,Z2175,Z2175⟩,⟨(R u127 Z3163 127),(R Z6947 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4419 u90 90),Z7765,(R u15 Z517 15)⟩,⟨Z1447,Z5440,Z1447,Z1447⟩,⟨(R u48 Z2364 48),Z6454,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3273 63),(R Z7083 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4931 u76 76),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5576 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6717 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,(R (R Z7313 u40 40) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3774,(R Z7535 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5100,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2084,(R Z6004 u40 40),Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R Z6841 u40 40),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u8 Z356 8),Z4172,(R (R Z7668 u40 40) u44 44),(R u8 Z356 8)⟩,⟨Z1357,(R Z5230 u90 90),Z1357,Z1357⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6286 u118 118),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3200,Z6973,Z3200,Z3200⟩⟩,⟨⟨Z579,Z4508,(R (R Z7823 u40 40) u44 44),Z579⟩,⟨Z1497,Z5486,Z1497,Z1497⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6510,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4968 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,Z5637,Z1785,Z1785⟩,⟨(R u63 Z2815 63),Z6737,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R Z7365 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7556 u88 88),Z141⟩,⟨(R Z1179 u88 88),Z5121,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,Z6056,Z2125,Z2125⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6869 u44 44),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4316 u90 90),Z7693,(R u65 Z446 65)⟩,⟨Z1395,Z5260,Z1395,Z1395⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6352 u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3232 63),(R Z6996 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4648,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,(R Z5513 u90 90),Z1530,Z1530⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6580,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3415,(R Z7130 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z917,(R Z4995 u76 76),Z917,Z917⟩,⟨(R Z1894 u38 38),Z5726,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6773,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3617,(R Z7432 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3882,Z7584,(R u1 Z206 1)⟩,⟨Z1241,Z5146,Z1241,Z1241⟩,⟨Z2155,Z6120,Z2155,Z2155⟩,⟨Z3113,(R Z6894 u40 40),Z3113,Z3113⟩⟩,⟨⟨Z475,(R Z4377 u90 90),Z7729,Z475⟩,⟨Z1411,Z5310,Z1411,Z1411⟩,⟨Z2338,(R Z6400 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z7026,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R Z4909 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6660,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R (R Z7153 u40 40) u44 44),Z3460,Z3460⟩⟩,⟨⟨(R Z966 u81 81),(R Z5037 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1963 102),Z5751,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2946 113),(R Z6796 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3668,(R (R Z7494 u40 40) u88 88),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7500 u88 88),(R u1 Z12 1)⟩,⟨Z976,(R Z5046 u76 76),Z976,Z976⟩,⟨(R (R u102 Z1973 102) u118 118),Z5838,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6802 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3930,(R Z7595 u118 118),(R u65 Z232 65)⟩,⟨Z1259,Z5172,Z1259,Z1259⟩,⟨Z2164,Z6132,Z2164,Z2164⟩,⟨Z3124,Z6900,Z3124,Z3124⟩⟩,⟨⟨Z484,(R Z4392 u90 90),(R Z7743 u44 44),Z484⟩,⟨Z1418,(R Z5420 u90 90),Z1418,Z1418⟩,⟨Z2345,Z6410,Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7033,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4916 u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1631 u16 16),(R Z5559 u90 90),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u116 Z2691 116),(R (R Z6682 u44 44) u118 118),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7518 u88 88),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),Z5071,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R Z5974 u88 88),Z2016,Z2016⟩,⟨Z2991,Z6825,Z2991,Z2991⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R Z4120 u76 76),(R Z7645 u40 40),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1298,Z5215,Z1298,Z1298⟩,⟨Z2180,Z6246,Z2180,Z2180⟩,⟨Z3177,(R (R Z6952 u40 40) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z529 15),Z4444,(R Z7782 u44 44),(R u15 Z529 15)⟩,⟨Z1469,Z5451,Z1469,Z1469⟩,⟨(R u102 Z2382 102),Z6472,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3295 127),(R (R Z7088 u40 40) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4953 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z5585 u90 90),Z1712,Z1712⟩,⟨Z2755,(R Z6724 u40 40),Z2755,Z2755⟩,⟨Z3546,Z7331,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R Z7542 u88 88),(R u1 Z92 1)⟩,⟨Z1130,(R Z5107 u90 90),Z1130,Z1130⟩,⟨Z2104,(R Z6022 u118 118),Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z6851 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4199 u90 90),Z7677,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1371,Z5236,Z1371,Z1371⟩,⟨Z2224,Z6302,Z2224,Z2224⟩,⟨Z3213,Z6978,Z3213,Z3213⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4532,(R (R Z7832 u40 40) u118 118),(R (R Z591 u16 16) u44 44)⟩,⟨Z1504,Z5493,Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6530,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4976 u76 76) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z5660,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),Z6742,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3582,(R Z7403 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u36 (R u8 Z159 8) 36),Z3861,(R Z7563 u88 88),(R u36 (R u8 Z159 8) 36)⟩,⟨(R u8 Z1190 8),Z5127,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2134,(R Z6082 u44 44),Z2134,Z2134⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z6876 u44 44) u118 118),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z455,Z4328,(R Z7700 u44 44),Z455⟩,⟨Z1400,Z5267,Z1400,Z1400⟩,⟨Z2304,(R Z6362 u88 88),Z2304,Z2304⟩,⟨(R u63 Z3240 63),(R Z7007 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,(R Z5520 u90 90),Z1542,Z1542⟩,⟨Z2594,Z6600,Z2594,Z2594⟩,⟨Z3433,Z7136,Z3433,Z3433⟩⟩,⟨⟨Z938,(R Z5004 u76 76),Z938,Z938⟩,⟨(R u102 Z1905 102),Z5732,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2891 116),(R Z6779 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3635,(R Z7437 u40 40),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R Z7504 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z996 u18 18) u52 52),(R Z5055 u76 76),(R (R Z996 u18 18) u52 52),(R (R Z996 u18 18) u52 52)⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨Z2968,Z6807,Z2968,Z2968⟩⟩,⟨⟨Z244,(R (R Z4065 u76 76) u90 90),Z7604,Z244⟩,⟨Z1277,Z5178,Z1277,Z1277⟩,⟨Z2168,Z6148,Z2168,Z2168⟩,⟨(R u63 Z3136 63),(R Z6927 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4404 u90 90),(R Z7754 u44 44),(R Z507 u76 76)⟩,⟨Z1429,(R Z5429 u90 90),Z1429,Z1429⟩,⟨(R u48 Z2351 48),(R Z6432 u44 44),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3266 63),(R Z7066 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z707,(R Z4922 u76 76),Z707,Z707⟩,⟨Z1655,(R Z5566 u90 90),Z1655,Z1655⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),(R Z6696 u118 118),(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,⟨Z3505,(R Z7166 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7525 u88 88),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),Z5090,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,Z5984,Z2025,Z2025⟩,⟨Z3003,Z6830,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),(R Z4135 u90 90),(R Z7650 u118 118),(R u79 Z340 79)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨Z2184,Z6254,Z2184,Z2184⟩,⟨Z3191,(R Z6958 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z555 79),Z4464,(R Z7799 u40 40),(R u79 Z555 79)⟩,⟨Z1479,Z5457,Z1479,Z1479⟩,⟨(R u102 Z2392 102),(R Z6488 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3317,(R (R Z7093 u88 88) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z4959 u76 76),(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨(R u102 Z1756 102),Z5595,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6729 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3555,Z7337,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R (R (R Z7547 u40 40) u44 44) u88 88),(R u65 Z118 65)⟩,⟨Z1154,(R Z5112 u90 90),Z1154,Z1154⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R Z6861 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R Z7683 u118 118),(R u1 Z414 1)⟩,⟨Z1382,Z5246,Z1382,Z1382⟩,⟨Z2238,Z6316,Z2238,Z2238⟩,⟨Z3222,Z6986,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),Z4544,(R Z7845 u44 44),(R u15 Z622 15)⟩,⟨Z1512,Z5501,Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,Z7117,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z787 79),(R Z4980 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z5692,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52)⟩,⟨(R u127 Z2849 127),Z6747,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3593,(R (R Z7409 u88 88) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3868,(R Z7571 u40 40),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1200,Z5136,Z1200,Z1200⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨(R u116 Z3105 116),(R Z6883 u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z463,Z4360,(R (R Z7713 u40 40) u44 44),Z463⟩,⟨Z1404,Z5296,Z1404,Z1404⟩,⟨(R Z2319 u47 47),(R Z6378 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3249 127),(R Z7016 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5526 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6634 u40 40) u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3439,(R Z7143 u118 118),Z3439,Z3439⟩⟩,⟨⟨Z949,(R Z5009 u76 76),Z949,Z949⟩,⟨(R u102 Z1951 102),Z5737,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2920 49),Z6787,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3642,(R Z7454 u40 40),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7508 u88 88),(R u65 Z25 65)⟩,⟨(R u116 Z1005 116),Z5060,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5862,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2979,Z6817,Z2979,Z2979⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4076 u76 76),(R Z7632 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5186,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2172,(R Z6162 u118 118),Z2172,Z2172⟩,⟨(R u127 Z3153 127),Z6940,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4413 u90 90),(R (R Z7761 u44 44) u118 118),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5436,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7080 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z715,(R Z4926 u76 76),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5571 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6713,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,(R Z7307 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R Z7530 u88 88),(R u65 Z66 65)⟩,⟨Z1064,Z5096,Z1064,Z1064⟩,⟨(R u102 Z2059 102),Z5992,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6837 u118 118),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z346 79),Z4148,Z7656,(R u79 Z346 79)⟩,⟨Z1345,(R Z5227 u90 90),Z1345,Z1345⟩,⟨Z2188,(R Z6276 u44 44),Z2188,Z2188⟩,⟨Z3197,Z6970,Z3197,Z3197⟩⟩,⟨⟨Z567,Z4488,(R (R Z7818 u40 40) u44 44),Z567⟩,⟨Z1494,Z5462,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R Z7100 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z4965 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1771 36),Z5607,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u63 Z2808 63),(R Z6734 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3561,(R Z7346 u40 40),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R (R Z7552 u44 44) u88 88),(R u65 Z129 65)⟩,⟨Z1171,Z5116,Z1171,Z1171⟩,⟨Z2116,Z6050,Z2116,Z2116⟩,⟨(R u127 Z3062 127),(R Z6865 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4252,Z7689,(R u65 Z437 65)⟩,⟨Z1392,Z5255,Z1392,Z1392⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6342 u118 118),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R Z3227 u118 118),Z6991,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z633 15),Z4628,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1526 u22 22),Z5508,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2534 113),(R Z6564 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7123 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z5706,Z1885,Z1885⟩,⟨Z2859,Z6768,Z2859,Z2859⟩,⟨Z3613,(R Z7427 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7577,Z194⟩,⟨Z1235,Z5142,Z1235,Z1235⟩,⟨Z2146,(R Z6114 u88 88),Z2146,Z2146⟩,⟨Z3110,Z6890,Z3110,Z3110⟩⟩,⟨⟨Z471,(R Z4371 u90 90),(R Z7723 u44 44),Z471⟩,⟨Z1408,Z5304,Z1408,Z1408⟩,⟨Z2328,(R Z6386 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R Z7021 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z680,(R Z4906 u76 76),Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5531 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6652 u40 40),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z7150 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z961,(R Z5034 u76 76),Z961,Z961⟩,⟨(R u102 Z1957 102),Z5744,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),(R Z6793 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,(R Z7489 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7514 u88 88),(R u65 Z32 65)⟩,⟨(R u116 (R u82 Z1012 82) 116),Z5066,(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z2009,Z5960,Z2009,Z2009⟩,⟨Z2987,Z6821,Z2987,Z2987⟩⟩,⟨⟨(R u102 Z291 102),(R Z4100 u76 76),(R Z7638 u44 44),(R u102 Z291 102)⟩,⟨Z1291,(R Z5208 u90 90),Z1291,Z1291⟩,⟨Z2176,Z6234,Z2176,Z2176⟩,⟨(R u127 Z3164 127),(R Z6948 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4420 u90 90),(R Z7771 u44 44),(R u15 Z518 15)⟩,⟨Z1452,Z5441,Z1452,Z1452⟩,⟨Z2367,Z6456,Z2367,Z2367⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7084 u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z720,(R Z4934 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6719,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R (R Z7315 u44 44) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R (R Z7537 u88 88) u118 118),(R u65 Z70 65)⟩,⟨(R u86 Z1110 86),Z5101,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2087,Z6008,Z2087,Z2087⟩,⟨(R u63 Z3023 63),(R Z6843 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u8 Z359 8),Z4180,(R Z7669 u40 40),(R u8 Z359 8)⟩,⟨Z1362,(R Z5232 u90 90),Z1362,Z1362⟩,⟨Z2217,Z6290,Z2217,Z2217⟩,⟨Z3201,Z6974,Z3201,Z3201⟩⟩,⟨⟨(R Z586 u16 16),Z4512,(R (R (R Z7825 u40 40) u44 44) u118 118),(R Z586 u16 16)⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨(R u48 (R (R (R (R Z2476 u16 16) u40 40) u44 44) u47 47) 48),(R Z6514 u44 44),(R u48 (R (R (R (R Z2476 u16 16) u40 40) u44 44) u47 47) 48),(R u48 (R (R (R (R Z2476 u16 16) u40 40) u44 44) u47 47) 48)⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4971 u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨(R u63 Z2824 63),Z6738,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3575,Z7366,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3848,(R (R Z7557 u44 44) u88 88),(R u8 Z146 8)⟩,⟨(R Z1180 u88 88),Z5122,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2128,Z6058,Z2128,Z2128⟩,⟨(R Z3093 u52 52),Z6870,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,(R Z7695 u118 118),(R u65 Z447 65)⟩,⟨Z1396,Z5261,Z1396,Z1396⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6354 u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3233 63),(R Z6999 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4652,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),(R Z5514 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2546 49),(R Z6582 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩,⟨⟨Z922,(R Z4997 u76 76),Z922,Z922⟩,⟨(R Z1896 u38 38),Z5727,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z6774 u44 44),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,⟨Z3618,Z7433,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3885,Z7587,(R u1 Z213 1)⟩,⟨Z1242,Z5147,Z1242,Z1242⟩,⟨Z2156,Z6122,Z2156,Z2156⟩,⟨(R u116 Z3114 116),Z6895,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z477,(R Z4379 u90 90),Z7733,Z477⟩,⟨Z1412,Z5311,Z1412,Z1412⟩,⟨Z2340,Z6402,Z2340,Z2340⟩,⟨(R u127 Z3257 127),(R Z7027 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R Z4910 u76 76),Z691,Z691⟩,⟨Z1606,(R Z5537 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R Z6668 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R Z7154 u40 40),Z3462,Z3462⟩⟩,⟨⟨(R Z967 u81 81),(R Z5039 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1965 102),Z5752,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2947 113),(R Z6798 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3670,(R Z7495 u88 88),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38249 ok38249)
