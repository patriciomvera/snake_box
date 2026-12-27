import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 91264834207782) (lf 57349)) (node (lf 270359) (lf 8855301925681393827856) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 909801897895477256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140753663541484) (lf 1062964968028889170) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13745036271621) (lf 3539325) (lf 12348882992) (lf 13745036271621)) (node (lf 8486322024707362447522) (lf 102265050841116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1089990970752647314) (lf 105013293416468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114248065300118170422165562) (lf 846751502105542664) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 13892968591) (lf 119859855032410) (lf 12348883012) (lf 13892968591)) (node (lf 133602945163411) (lf 11275272288) (lf 133602945163411) (lf 133602945163411)) (node (lf 12987084341976450695200) (lf 1004411579963850794) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 738671705970737172) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 131952334995542) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1080963973644025910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 134155385372788) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 747687703466000420) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3178845) (lf 91266444984358) (lf 1335431)) (node (lf 1826967) (lf 927827290380009496) (lf 1826967) (lf 1826967)) (node (lf 15772246155) (lf 1004393985764278284) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 5460866824533992112136) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 13087408144) (lf 129749620391984) (lf 5033271307)) (node (lf 58827026554891) (lf 8855274910680699322396) (lf 58827026554891) (lf 58827026554891)) (node (lf 1794139) (lf 1004406082002976804) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 666609713886167052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 82209907429036952849072140) (lf 13825761358) (lf 1062952873400762428) (lf 82209907429036952849072140)) (node (lf 1387172460931465252) (lf 113261912113206) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1925351) (lf 12818350128) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 801722100888240148) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107127819) (lf 138551552344184) (lf 6107127819) (lf 6107127819)) (node (lf 105565801365660) (lf 1080969471739166784) (lf 105565801365660) (lf 105565801365660)) (node (lf 13429788193594314408036) (lf 111057050353732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178801) (lf 828760198977306660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 1062942977795948586) (lf 2483200005)) (node (lf 12953329821) (lf 704536) (lf 12953329821) (lf 12953329821)) (node (lf 61028331806791) (lf 76972189941772) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936103172250681444) (lf 666607518621007880) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 105564055535640) (lf 134148204068912) (lf 1155085)) (node (lf 61026184060971) (lf 8855419025868775440412) (lf 61026184060971) (lf 61026184060971)) (node (lf 9224371956933029675162) (lf 105014367158308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 801717702841729036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3422773267) (lf 983107) (lf 1098981670956892220) (lf 3422773267)) (node (lf 135801968418983) (lf 12885688384) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 129757338239024) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 801722104512135188) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 702640712478588944) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 1080983764853325914) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 134153237332036) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 101166076461092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 1098971775352242218) (lf 4764852231)) (node (lf 125355601207458) (lf 1135026961187029016) (lf 125355601207458) (lf 125355601207458)) (node (lf 1513262256791076880) (lf 765693306889125908) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 135805928259766) (lf 101164196954120) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 702640716170477700) (lf 878297595318222876) (lf 1098976173398556722) (lf 702640716170477700)) (node (lf 62126769446959) (lf 1376352) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832853149) (lf 1004413778718703654) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 1098979473544347660) (lf 1007711) (lf 1007711))) (node (node (lf 1946329107) (lf 102265520914490) (lf 134148204068944) (lf 1946329107)) (node (lf 67623924949035) (lf 131956025983066) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986798631) (lf 1098983324385181746) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 81370840334356) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 102264245534736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 111057654505546) (lf 62129856946257) (lf 62129856946257)) (node (lf 3162439) (lf 909817290051633188) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3293521) (lf 1098969576328527910) (lf 548869)) (node (lf 188431) (lf 9298086833846011674640) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 990896930509520904) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181843692) (lf 120959097700444) (lf 17181843692) (lf 17181843692))) (node (node (lf 1188963496839159812) (lf 3441023) (lf 891816085010481200) (lf 1188963496839159812)) (node (lf 101716168335525) (lf 119857237147676) (lf 101716168335525) (lf 101716168335525)) (node (lf 16443482323) (lf 1062972117538930708) (lf 16443482323) (lf 16443482323)) (node (lf 16980598971) (lf 9002857859474782650376) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175854093) (lf 11678277678) (lf 120958627840080) (lf 26939175854093)) (node (lf 1089973376418857106) (lf 138549740404856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 876645) (lf 1004423674591936554) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 738671707312914452) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330320810210796666888) (lf 119859854442586) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311931) (lf 864793391090106426) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040960235) (lf 1004413780195098684) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 765702101975515172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3375457) (lf 990883183661285414) (lf 1597579)) (node (lf 1318945) (lf 1134992876326060056) (lf 1318945) (lf 1318945)) (node (lf 14832722061) (lf 76972189679628) (lf 14832722061) (lf 14832722061)) (node (lf 16846315731) (lf 630578719186059272) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033385995) (lf 927831143100301328) (lf 111056043720752) (lf 5033385995)) (node (lf 90068884532267569981440010) (lf 864776896805077020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 67626206978123) (lf 891817740586237988) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 666609716033650700) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720655664502898824) (lf 14631067738) (lf 909830485801779260) (lf 720655664502898824)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 122608834625584) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 891794094777827348) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 864770297587499024) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198940) (lf 8855419053356566134862) (lf 138551150198940) (lf 138551150198940)) (node (lf 1639378441399517284) (lf 6375997508) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326257) (lf 801730898994544676) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 846777896424407082) (lf 10000343173)) (node (lf 303139) (lf 983064) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 105012756545548) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 6567779555349635563528) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 13087014936) (lf 990893085037396018) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 85769960816668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057755) (lf 1062972118612672548) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 76971183046668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 107214061436974) (lf 120952453726276) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 13825130574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 134155384815664) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 101165002522644) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 702640714760290320) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197728441) (lf 9298239996915272777818) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194347) (lf 1004413780866187334) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 846766895268331556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 97861903990832) (lf 9597689991)) (node (lf 1368103) (lf 131949449314328) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 1004400583371014164) (lf 63228026216531) (lf 63228026216531)) (node (lf 1693423836756623476) (lf 990866690986606600) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5301739535) (lf 85769960316956) (lf 1062947375842918450) (lf 5301739535)) (node (lf 1369155863667154990) (lf 864786797241565230) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16980353181) (lf 122606687420454) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 9002857861673805905932) (lf 2105591) (lf 2105591))) (node (node (lf 1946329093) (lf 105564055715904) (lf 1946329093) (lf 1946329093)) (node (lf 94905178124558541550665770) (lf 983136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781959) (lf 122608164470844) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 81370840432660) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682637) (lf 119856431841296) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221259480481796) (lf 74773166424072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 1099000918181838922) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 1062939679261327396) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 101166210383910) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 79172891050000) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 122604674154504) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 129755190755432) (lf 7852679219) (lf 7852679219))) (node (node (lf 92918464454789) (lf 11275624515) (lf 990895278289027120) (lf 92918464454789)) (node (lf 828755251310133384) (lf 138548935098396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 2007189) (lf 1004396186398179364) (lf 2007189) (lf 2007189)) (node (lf 16846250171) (lf 990866690986868744) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175837705) (lf 12214362166) (lf 120958627938396) (lf 26939175837705)) (node (lf 7852236851) (lf 113261375242286) (lf 7852236851) (lf 7852236851)) (node (lf 843811) (lf 1099000916034355242) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 9002749779680795328532) (lf 8658034801) (lf 8658034801))) (node (node (lf 1261025489527668744) (lf 131952334995552) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4362575901) (lf 1080966173204283450) (lf 4362575901) (lf 4362575901)) (node (lf 16040943819) (lf 105015977771068) (lf 16040943819) (lf 16040943819)) (node (lf 3195179) (lf 90164517273636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1098969576328986662) (lf 1089541)) (node (lf 6509830173) (lf 131952670539800) (lf 6509830173) (lf 6509830173)) (node (lf 14765605004) (lf 122607895674892) (lf 14765605004) (lf 14765605004)) (node (lf 2007157) (lf 9002641686692668473352) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 1080953530431176720) (lf 6979977264) (lf 11476770955)) (node (lf 837765199679471754) (lf 927827291588378652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033349713947) (lf 1004413778584485924) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 6936714439023520940044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87970662170760) (lf 786499) (lf 1062952873400860732) (lf 87970662170760)) (node (lf 11437512784544503578646) (lf 12482953274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990819) (lf 115455096930352) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 81370840170516) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 79172890460176) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 1080977168320561230) (lf 516151) (lf 516151)) (node (lf 16980484331) (lf 120952655151172) (lf 16980484331) (lf 16980484331)) (node (lf 3408183) (lf 9002812838871671652388) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 846770195413827626) (lf 11074183301)) (node (lf 1351843) (lf 927847081589604376) (lf 1351843) (lf 1351843)) (node (lf 1071978770998050958) (lf 1062926485121916940) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 9002749773083725561864) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094371930116) (lf 138549404860440) (lf 8117414167024857743410) (lf 1206980094371930116)) (node (lf 131403384971407) (lf 1134992876326813724) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846489067610) (lf 1004396186532397094) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513900345000124) (lf 1098955282677366796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 1062964968028782660) (lf 14161207443)) (node (lf 105565532897448) (lf 13825409102) (lf 105565532897448) (lf 105565532897448)) (node (lf 134156258156708) (lf 105015306387506) (lf 134156258156708) (lf 134156258156708)) (node (lf 3490065) (lf 846758098370002964) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 864783497096069136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 138546787582048) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 9002857874867945439268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 1098976173398310960) (lf 11208351879)) (node (lf 100617059377319) (lf 927833892684677148) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668972421186) (lf 122605479165972) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 801715507442368520) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 1135014318951071772) (lf 103366441697340) (lf 9731956875)) (node (lf 1466419) (lf 113260972736590) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 860285396771553322) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 990868890010124300) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 113260637192270) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 16912449656) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642343) (lf 122609103994954) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 8707854076080038838292) (lf 3408159) (lf 3408159))) (node (node (lf 121508719730837) (lf 138548129792016) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 105015709597704) (lf 47834057990151) (lf 47834057990151)) (node (lf 70926084186161) (lf 122610311200848) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244363) (lf 9003001990056021557284) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 846767996390572070) (lf 1335429)) (node (lf 1269903) (lf 1134986279257047056) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 1004384090159480844) (lf 15772278987) (lf 15772278987)) (node (lf 8255332403) (lf 134148204068959) (lf 8255332403) (lf 8255332403))) (node (node (lf 756683911430455428) (lf 92369916657680) (lf 108856349327408) (lf 756683911430455428)) (node (lf 101166412513416) (lf 8855256896282189807644) (lf 101166412513416) (lf 101166412513416)) (node (lf 47834326425623) (lf 1004400584444756004) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889558125) (lf 1062924286098735112) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 26940249612297) (lf 12885426211) (lf 1099008063799459948) (lf 26940249612297)) (node (lf 4093943829) (lf 11677925422) (lf 4093943829) (lf 4093943829)) (node (lf 1925349) (lf 14966784048) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 747678906567671828) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 138551552344160) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 105559559422016) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772246187) (lf 108864469516356) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 990882084149395492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 846770192460939306) (lf 4630585349)) (node (lf 4362346513) (lf 12214255640) (lf 4362346513) (lf 4362346513)) (node (lf 15839494284) (lf 122604942295052) (lf 15839494284) (lf 15839494284)) (node (lf 68727597867109) (lf 828743704423596040) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 1335320) (lf 120953259130928) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 85768350122012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 122606553006116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 8117306059743079727116) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1812111379) (lf 16107044931) (lf 990895279094595644) (lf 1812111379)) (node (lf 135802102669491) (lf 12483231802) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852597349) (lf 12818645040) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 6936777493816350752788) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 6420169578360718196752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 131948912312406) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 14966128708) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 909828290805055524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1062942977796112426) (lf 1543577607)) (node (lf 1351717) (lf 1080977167783411736) (lf 1351717) (lf 1351717)) (node (lf 53331750412305) (lf 1099000914021089292) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798647) (lf 6936741458422261956616) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321394720901) (lf 10469269532) (lf 1098976173398458418) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 12886278208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810651) (lf 122607895887910) (lf 1810651) (lf 1810651)) (node (lf 1056891) (lf 101164465553420) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 927843788759089210) (lf 1099008059235991620) (lf 7748434236364146507923)) (node (lf 12886417576) (lf 16107044950) (lf 12886417576) (lf 12886417576)) (node (lf 7047274567) (lf 1004418177570586674) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 846758100785922068) (lf 3375385) (lf 3375385))) (node (node (lf 103914386186389) (lf 92368641392656) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 122608834625599) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 1098968476817063972) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3244411) (lf 111063023042608) (lf 13356032135)) (node (lf 127005875314855) (lf 1080956280015552540) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222074355730) (lf 81370236452884) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332443) (lf 101164197216264) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222795) (lf 1597608) (lf 1098981675520393276) (lf 11745222795)) (node (lf 32439284424723) (lf 131952670539862) (lf 32439284424723) (lf 32439284424723)) (node (lf 1827023) (lf 1004406082405629994) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 990868890815528972) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 113260637388878) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 95665565466670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1621361844068098150) (lf 122610311954524) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522847) (lf 747687701318516772) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939732) (lf 837748703581650960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 105012487815176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 111225898279995991999184976) (lf 134148203995216) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440975) (lf 101166210220070) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 990883183661023270) (lf 90117)) (node (lf 270351) (lf 864770301345923088) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 1004413776705437704) (lf 1630345) (lf 1630345)) (node (lf 16175186156) (lf 1062972121699680338) (lf 16175186156) (lf 16175186156))) (node (node (lf 9739988966106397196292) (lf 3359103) (lf 129754720993328) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 105563585773596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810643) (lf 81370840555540) (lf 1810643) (lf 1810643)) (node (lf 16980599027) (lf 8117414143935113560072) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 11275624544) (lf 129754720993348) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 138549740404832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106390194929471084095471648) (lf 93464864358442) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1827007) (lf 6567779561946705330196) (lf 1827007) (lf 1827007))) (node (node (lf 100065692762246) (lf 131954482479190) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548349) (lf 1135007169977778230) (lf 1548349) (lf 1548349)) (node (lf 7315742763) (lf 105015977476156) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 765702099828031524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3244381) (lf 1062940778772856870) (lf 1597575)) (node (lf 1564815) (lf 981870486713761816) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 860280996711710732) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 6272523563778688778248) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 878301992559493136) (lf 134148203774000) (lf 2885804043)) (node (lf 10994736881380318601250) (lf 837755300651417628) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51133398278219) (lf 105014366863396) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 828743704692031500) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 82209907429036952849072136) (lf 13826023502) (lf 1098981670956597308) (lf 82209907429036952849072136)) (node (lf 1387172460931465236) (lf 12214517814) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1990887) (lf 6375899184) (lf 1990887) (lf 1990887)) (node (lf 141304157569216) (lf 101165002260500) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 6107389979) (lf 702640708586242064) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550138) (lf 981897974504931406) (lf 138551351550138) (lf 138551351550138)) (node (lf 13429788193594314408036) (lf 122609103093828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211569) (lf 6936777502612443775012) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 1098971775351783466) (lf 4630683653)) (node (lf 12953329809) (lf 14630469656) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 122604942393356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549875) (lf 8707529810309797806088) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944059559947) (lf 113260637044760) (lf 1099008059235991600) (lf 15944059559947)) (node (lf 26941189316623) (lf 981870488727535644) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029609626) (lf 90166933577764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 101164465389580) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5570256915) (lf 1597560) (lf 108857020432452) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 134148203733040) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 9002812830075578630164) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521685) (lf 8043483056850111528976) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288176160) (lf 119854821277786) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584211023) (lf 134148203995204) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 1062950678135930916) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 101167015542832) (lf 2617434119)) (node (lf 1026913085091496068) (lf 131948912312344) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513271052884099088) (lf 1004396185324437524) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528440393833) (lf 846751500763267080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1171471) (lf 89620667432988) (lf 990889781536456754) (lf 1171471)) (node (lf 62125695688721) (lf 16107503728) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103053766813) (lf 122606687223846) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 846753700323491852) (lf 974959) (lf 974959))) (node (node (lf 15944596496389) (lf 1080966176089964602) (lf 1099008059235991632) (lf 15944596496389)) (node (lf 67623924949019) (lf 14630715482) (lf 67623924949019) (lf 67623924949019)) (node (lf 6912794663) (lf 1098976173398679602) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 1062930883168206868) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638229) (lf 105562780467216) (lf 103914654638229) (lf 103914654638229)) (node (lf 178127595151426) (lf 738665112055087112) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129856946225) (lf 122609103339594) (lf 62129856946225) (lf 62129856946225)) (node (lf 3211591) (lf 945846087204864036) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3162451) (lf 6936777503711955402790) (lf 90119)) (node (lf 86441664369572614215221262) (lf 1134986279256768528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 1004423672310235144) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 122610311299164) (lf 1990771) (lf 1990771))) (node (node (lf 92918464454791) (lf 3473791) (lf 909830483788398640) (lf 92918464454791)) (node (lf 92919941079177) (lf 10469769244) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443400341) (lf 1098959680724262932) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 74772159954952) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361898509) (lf 13087653934) (lf 12348883024) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 100067235512366) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 105014769811498) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 7305649324896429572116) (lf 8658067569) (lf 8658067569))) (node (node (lf 1261025489527685140) (lf 1080983768276009050) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4094124061) (lf 9298023806540972556346) (lf 4094124061) (lf 4094124061)) (node (lf 16846266603) (lf 103360469008444) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 801730896981262372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1062940778772955174) (lf 1335443)) (node (lf 2214830105) (lf 1376280) (lf 2214830105) (lf 2214830105)) (node (lf 15906463885) (lf 122604942131212) (lf 15906463885) (lf 15906463885)) (node (lf 16846315699) (lf 8117197971152999383048) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 89619862044688) (lf 1098989367538040880) (lf 5033517067)) (node (lf 102816082649227) (lf 8855301932278463594524) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133398212635) (lf 1004411579561197604) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 666609717644263436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 9002920938456868274236) (lf 720655664502898824)) (node (lf 65424633258023) (lf 12214796342) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925315) (lf 111057050353712) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 909808493555744788) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 927820693310210064) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550108) (lf 981897976518230094) (lf 138551351550108) (lf 138551351550108)) (node (lf 1639378441600868452) (lf 14965932100) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391797) (lf 8117369123332002562084) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 101166478819370) (lf 11074084997)) (node (lf 319523) (lf 16912449560) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 76972794044428) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147507) (lf 828752500516749320) (lf 8121147507) (lf 8121147507))) (node (node (lf 1206973497100812292) (lf 131952334995480) (lf 101167015985202) (lf 1206973497100812292)) (node (lf 91277957943850287122137102) (lf 1134992876326617116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 1098983323445657636) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 990868890009862156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013707411) (lf 927841589735833654) (lf 6979977284) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 119860592590926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443613413) (lf 105015709941810) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 101165002719252) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 9297861653864642740240) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 1135026961187274842) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194343) (lf 108858027147334) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 8117414159328276348964) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 990889780730806320) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1135039055815114776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033618214931) (lf 1004406080929234964) (lf 50033618214931) (lf 50033618214931)) (node (lf 1693419988264583272) (lf 74773770403848) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5301723147) (lf 89620667629596) (lf 1098976173398753330) (lf 5301723147)) (node (lf 1369155862660497424) (lf 1080959579355742254) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16980353181) (lf 1062972118746890278) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 76971183210508) (lf 2105583) (lf 2105583))) (node (node (lf 10182728842672787832836) (lf 105564055797824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 16912449632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 12819300420) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1062930883168305172) (lf 3490077) (lf 3490077))) (node (node (lf 121508719763613) (lf 9664462864) (lf 121508719763613) (lf 121508719763613)) (node (lf 1459221259480481796) (lf 122604673695752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722695761) (lf 115455096930384) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342663) (lf 1098968476817162276) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 846767993974652966) (lf 1106053)) (node (lf 1564833) (lf 1134986279256850448) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 1062972116733624328) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896979) (lf 129749620686943) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731907717) (lf 1335363) (lf 103361072824368) (lf 9731907717)) (node (lf 101166412513444) (lf 783712103512260636) (lf 101166412513444) (lf 101166412513444)) (node (lf 16443482261) (lf 105014366699556) (lf 16443482261) (lf 16443482261)) (node (lf 16846119099) (lf 74773770665992) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361882121) (lf 13087719478) (lf 1098999267706437724) (lf 44531361882121)) (node (lf 3422855189) (lf 11677646894) (lf 3422855189) (lf 3422855189)) (node (lf 942187) (lf 105015306240048) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 747678905225494548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 131954482479200) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 927847082797678656) (lf 8389140541) (lf 8389140541)) (node (lf 16040943787) (lf 122608163815484) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 891802890870849572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3514795) (lf 9003074048749571244070) (lf 872488965)) (node (lf 2214797329) (lf 11275272216) (lf 2214797329) (lf 2214797329)) (node (lf 15839346828) (lf 1004406080392364044) (lf 15839346828) (lf 15839346828)) (node (lf 68727597867123) (lf 6051198663690790535176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624254603) (lf 89619862323216) (lf 129749620490288) (lf 13624254603)) (node (lf 1053944579064422562) (lf 8855364982673246896156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 67626072694811) (lf 90165322702884) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 738667309266403340) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87970662154376) (lf 1597536) (lf 1098981670956695612) (lf 87970662154376)) (node (lf 11437512784544503480342) (lf 119859250413626) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8929278100447367282850) (lf 122609640030256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 1062930883168043028) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 1134986279256260624) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 9298239990318203011150) (lf 516143) (lf 516143)) (node (lf 139104396091621) (lf 122610311200836) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 846777896021753892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 738671712145571973) (lf 3342701) (lf 9002857878166480322602) (lf 738671712145571973)) (node (lf 1368227) (lf 105559559241752) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 1062972117002059788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896983) (lf 6936723444023752441864) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321394720907) (lf 138551552344088) (lf 846774593460338738) (lf 86321394720907)) (node (lf 131403384938639) (lf 11678318638) (lf 131403384938639) (lf 131403384938639)) (node (lf 1567305453124927516) (lf 122606686961702) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513899808129212) (lf 828760197366693900) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 1062970465587003460) (lf 12013756563)) (node (lf 12886417590) (lf 138552290541646) (lf 12886417590) (lf 12886417590)) (node (lf 1892455) (lf 122607492431922) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 7305757411287486660628) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 927833891879370768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 1135039055815180400) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 122608834904134) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 90165322743844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 103366441533488) (lf 13355835527)) (node (lf 96218610196615) (lf 92369446420508) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470404365078690807826) (lf 1004411578487455764) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615731) (lf 9002812823478508863496) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956871) (lf 1376291) (lf 990895284463304764) (lf 9731956871)) (node (lf 3959873587) (lf 1080977171541786702) (lf 3959873587) (lf 3959873587)) (node (lf 778327) (lf 105015709876266) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 76972793921548) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 113262784675918) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 819750796135940142) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642341) (lf 12819300432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440927) (lf 1062930883168501780) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730829) (lf 819734303461523472) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687883271) (lf 122607895642120) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129722499121) (lf 6980100176) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260747) (lf 1062939679261524004) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 8707709970787567370278) (lf 1597573)) (node (lf 1564827) (lf 92369445945368) (lf 1564827) (lf 1564827)) (node (lf 13893197963) (lf 860277698176778252) (lf 13893197963) (lf 13893197963)) (node (lf 7718199347) (lf 134155384815720) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 9663963152) (lf 5369266224) (lf 1138699)) (node (lf 101166412497032) (lf 819740902141902876) (lf 101166412497032) (lf 101166412497032)) (node (lf 12617996332616565440534) (lf 105015709827108) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926889558109) (lf 1098953083654569992) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 44533509398537) (lf 12886237248) (lf 103359462277180) (lf 44533509398537)) (node (lf 7852236837) (lf 138550143057966) (lf 7852236837) (lf 7852236837)) (node (lf 1990885) (lf 105015977410608) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 828755799856988180) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 131952335061104) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 1080969471202164800) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941613) (lf 108858027065412) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 90166933192740) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 93463052156970) (lf 1409392645)) (node (lf 6509830161) (lf 12482723864) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 891789698409218060) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 6936642379230459625480) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624369291) (lf 1597464) (lf 1062970465587003440) (lf 13624369291)) (node (lf 1433647) (lf 85769960734748) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 945846088077295652) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 747674509326467084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 16107724912) (lf 8707854098070271393852) (lf 3422724115)) (node (lf 101717107859607) (lf 138550948364346) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 6980100144) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 801722102096216084) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 8053850198) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 129755190755396) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 101166076264484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 1098971775351947306) (lf 2617319431)) (node (lf 1315106069256880132) (lf 113257751363608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843434513) (lf 860277698713649172) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 765686710423339016) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940485) (lf 10940022812) (lf 9002902918560800620594) (lf 9731940485)) (node (lf 1071961176664227982) (lf 13825802318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 1004406082137194534) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 101164465651724) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 102265520832570) (lf 108858631127110) (lf 1220629)) (node (lf 1531963) (lf 983126) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 105015306682418) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 8707709960891962720276) (lf 3408153) (lf 3408153))) (node (node (lf 103914386186381) (lf 1134999474738790416) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 14966128703) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 111057050402890) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 891802891542118436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 12348686384) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 92369446699036) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309248211) (lf 122605479264276) (lf 16309248211) (lf 16309248211)) (node (lf 8255332411) (lf 1098979473275912200) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706443) (lf 95668787241006) (lf 108863999754308) (lf 13892706443)) (node (lf 63225878470707) (lf 138549740404822) (lf 63225878470707) (lf 63225878470707)) (node (lf 70925010313297) (lf 105014769516586) (lf 70925010313297) (lf 70925010313297)) (node (lf 2023647) (lf 1062926485121990668) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 1135020368882270286) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 1135002771931267118) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1621361844068098148) (lf 12819300456) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3178789) (lf 6567788577942053109796) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939724) (lf 7600923328666862616592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 74773166587912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 111225898279995991998988336) (lf 1004423677276291154) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3457359) (lf 846767993437683750) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 91266444820518) (lf 155653)) (node (lf 221207) (lf 9298023783451228373008) (lf 221207) (lf 221207)) (node (lf 1622152) (lf 74773166686216) (lf 1622152) (lf 1622152)) (node (lf 140753663541484) (lf 1098993765584724050) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1188959098322862084) (lf 3383707) (lf 134152767569968) (lf 1188959098322862084)) (node (lf 8486322021408760414342) (lf 113260167282716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2007251) (lf 122605479460884) (lf 2007251) (lf 2007251)) (node (lf 16980599019) (lf 846751503716155400) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 131952670957680) (lf 134152767569988) (lf 1187857)) (node (lf 1089973376620322978) (lf 131952670605424) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12987084341976450596896) (lf 990896932791222314) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 828752501322055700) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13745439023113) (lf 10939727958) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575931) (lf 1080963974181027894) (lf 4362575931) (lf 4362575931)) (node (lf 8255266891) (lf 122608163520572) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 6567806592340562624548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3277149) (lf 1098969576328691750) (lf 1204363)) (node (lf 1826959) (lf 85768349646872) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 1004396184787566604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 828739306377019400) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033287691) (lf 837759150552727568) (lf 108857020432432) (lf 5033287691)) (node (lf 10994736874783047434250) (lf 9297996768450533867548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 67626206978131) (lf 90166329376804) (lf 67626206978131) (lf 67626206978131)) (node (lf 68726792364093) (lf 6936642381429482881036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 79724190736521) (lf 1335382) (lf 891816087292264508) (lf 79724190736521)) (node (lf 1387172460931350548) (lf 119858981978166) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1892547) (lf 14965833776) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 846758097833033748) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957988797898440714) (lf 92368640606224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1135012671898730652) (lf 113256140816462) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1639371844329750628) (lf 5369266239) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244337) (lf 801730898189238308) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 6936777505910978658346) (lf 4630814725)) (node (lf 105563922071696) (lf 786456) (lf 105563922071696) (lf 105563922071696)) (node (lf 100949364644900102929432590) (lf 1004418175020449804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549861) (lf 9002677715489687502856) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944059559941) (lf 113262784528408) (lf 846777896961278002) (lf 15944059559941)) (node (lf 25841409253391) (lf 9298140883638609985564) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956382669815962) (lf 122606553202724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 846753699786522636) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570453523) (lf 16912769148) (lf 1062958370958917700) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 12885884992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 134153237332016) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 846777894948012052) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 702640713149677584) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705503264) (lf 1135026961187078234) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7584210991) (lf 134155384815684) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 1098979475154960420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 846774590507466800) (lf 4764917767)) (node (lf 1026913085091496068) (lf 8053850136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396716473473078771728) (lf 81368088707092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926621122665) (lf 74771354484744) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973579) (lf 107212853477404) (lf 8707854092572713254962) (lf 1140973579)) (node (lf 62126769446929) (lf 1376376) (lf 62126769446929) (lf 62126769446929)) (node (lf 2072797) (lf 1004418176765280294) (lf 2072797) (lf 2072797)) (node (lf 115457138689183988937637950) (lf 846753701128798220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946361877) (lf 102265521111098) (lf 1062970465587101788) (lf 1946361877)) (node (lf 67623924883483) (lf 138553095848026) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040911047) (lf 1099000916571226162) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 1098959680724041748) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 113259361976336) (lf 121506840682645) (lf 121506840682645)) (node (lf 178125514752004) (lf 1004392885984198664) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129856913489) (lf 1062972121162809418) (lf 62129856913489) (lf 62129856913489)) (node (lf 3227975) (lf 990882084149657636) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3227987) (lf 801731998506172454) (lf 155655)) (node (lf 1319067) (lf 981863890047156240) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 105012488110088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255348851) (lf 1062972122370768988) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731907719) (lf 3506559) (lf 103359462211632) (lf 9731907719)) (node (lf 101716168335497) (lf 131951865233436) (lf 101716168335497) (lf 101716168335497)) (node (lf 2007261) (lf 1099000914557960212) (lf 2007261) (lf 2007261)) (node (lf 16846315707) (lf 1062924286098440200) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854089) (lf 12214255651) (lf 129754720993360) (lf 26939175854089)) (node (lf 4094058533) (lf 102266258800686) (lf 4094058533) (lf 4094058533)) (node (lf 942183) (lf 122606955855914) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 738671708118220820) (lf 8658067553) (lf 8658067553))) (node (node (lf 1261021641035644936) (lf 119859854639194) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8389107771) (lf 1080966172667281466) (lf 8389107771) (lf 8389107771)) (node (lf 15906726091) (lf 1004418178241675324) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 101166076002340) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1098969576328790054) (lf 1597587)) (node (lf 2214830097) (lf 119858042454040) (lf 2214830097) (lf 2214830097)) (node (lf 15906611341) (lf 1004400582834143244) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 630578721601978376) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 981874338628845584) (lf 115454224498736) (lf 9597722763)) (node (lf 129205167055019) (lf 864776898415689756) (lf 129205167055019) (lf 129205167055019)) (node (lf 67626206978075) (lf 909832139095752740) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672121417788) (lf 738667307924226060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 79724123619464) (lf 786467) (lf 990895278289190972) (lf 79724123619464)) (node (lf 11437260579116744491030) (lf 138550679928886) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1925283) (lf 122609103093808) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 81369229557780) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 79171279847440) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 113257751511118) (lf 532543) (lf 532543)) (node (lf 139104396091627) (lf 115455096930372) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 801730900605157412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 101166478917674) (lf 10000375941)) (node (lf 352291) (lf 100062001020952) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 122604942589964) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 6936714436824497684488) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206980094371930122) (lf 131954482479128) (lf 1098979476094484530) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 1080949680529866780) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 1098968476817285156) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 76972793659404) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 100066497577014) (lf 129749620490308) (lf 14161191059)) (node (lf 106115288719529) (lf 13825212494) (lf 106115288719529) (lf 106115288719529)) (node (lf 15906676901) (lf 122607895986226) (lf 15906676901) (lf 15906676901)) (node (lf 3408145) (lf 1062950677062189076) (lf 3408145) (lf 3408145))) (node (node (lf 85835946946058649289785356) (lf 11275468816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151800) (lf 131949449314400) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194319) (lf 122608834707526) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 846766896878944292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 97863514603568) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 138546787581976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 105013293121556) (lf 63227757748243) (lf 63227757748243)) (node (lf 1693423836756623464) (lf 1062924286098276360) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5301723143) (lf 85769960579100) (lf 9003074055346641010738) (lf 5301723143)) (node (lf 11216124835161333678096) (lf 1080969474960392256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1826911) (lf 1099000915765919782) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 990868890010025996) (lf 2105567) (lf 2105567))) (node (node (lf 10537312403) (lf 1080969474624847936) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 16107110512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 14966784068) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1098959680724140052) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 131951059927056) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 860285394489851912) (lf 1630279) (lf 1630279)) (node (lf 62129722695729) (lf 122609640030288) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162443) (lf 990882084955062308) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 846767994779959334) (lf 1138821)) (node (lf 1826977) (lf 1080943083460100112) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1098953083654496264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 129757338239080) (lf 7986896947) (lf 7986896947))) (node (node (lf 11342520453) (lf 10939531331) (lf 1062952873400696880) (lf 11342520453)) (node (lf 92919873962120) (lf 783712105122873372) (lf 92919873962120) (lf 92919873962120)) (node (lf 134155184259220) (lf 90166329212964) (lf 134155184259220) (lf 134155184259220)) (node (lf 2072701) (lf 1062924286098538504) (lf 2072701) (lf 2072701))) (node (node (lf 26940249612301) (lf 12483584058) (lf 129754720993384) (lf 26940249612301)) (node (lf 7852154917) (lf 11677728814) (lf 7852154917) (lf 7852154917)) (node (lf 106994141370981130044981282) (lf 122607492284464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 828753600833699860) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946378259) (lf 10939727968) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 8855365002464456196160) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 1062972120223285308) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 909817289648767012) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 801734195516145706) (lf 1409359877)) (node (lf 4362346521) (lf 138549740404760) (lf 4362346521) (lf 4362346521)) (node (lf 129757137682572) (lf 105012756250636) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121131123) (lf 666607514862911496) (lf 8121131123) (lf 8121131123))) (node (node (lf 11476787339) (lf 107212852920344) (lf 134148203872304) (lf 11476787339)) (node (lf 1053937981793255562) (lf 927827293198991388) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626072629275) (lf 105014366961700) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180253) (lf 7305649320498383061004) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1204243) (lf 16107044899) (lf 8117513251714218213436) (lf 1204243)) (node (lf 101717107957927) (lf 12483035194) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 120959097602096) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 1098959680723877908) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 756690508969115664) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 119853210615894) (lf 1581247) (lf 1581247)) (node (lf 16175177957) (lf 12818645060) (lf 16175177957) (lf 16175177957)) (node (lf 3473719) (lf 101166076166180) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3285391) (lf 93463857627178) (lf 1105927)) (node (lf 1400995) (lf 981897974504865816) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1098983321835044876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 8707610875103090622472) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731940491) (lf 92369446002716) (lf 9002857882564526833714) (lf 9731940491)) (node (lf 855780147877691534) (lf 12215189558) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567320846287716380) (lf 1004400584578973734) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9335178535360133824700) (lf 801717706465624076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161240211) (lf 100066497855542) (lf 129749620686916) (lf 14161240211)) (node (lf 12416630952) (lf 14630469718) (lf 12416630952) (lf 12416630952)) (node (lf 7449944167) (lf 1004411580500721714) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 7453331363877431509012) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 92368641196048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 122606552866852) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 90166933356580) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 12348588080) (lf 11208417415)) (node (lf 127005338443943) (lf 981877088213221404) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512451469747699730) (lf 909808494965243924) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 846777894142705672) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 1376419) (lf 103366441893948) (lf 11745239183)) (node (lf 3691405331) (lf 113260972933198) (lf 3691405331) (lf 3691405331)) (node (lf 778319) (lf 122607895920682) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1062926485121794060) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 1080977167783411747) (lf 1677910035) (lf 1677910035)) (node (lf 103916399583387) (lf 837765194645454894) (lf 103916399583387) (lf 103916399583387)) (node (lf 1621357445551800420) (lf 122609640865874) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473695) (lf 1098959680724336660) (lf 3473695) (lf 3473695))) (node (node (lf 6936696433977169445004) (lf 9297978747454954586128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504854511682) (lf 860290892048072712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084153393) (lf 14966128720) (lf 70926084153393) (lf 70926084153393)) (node (lf 3293515) (lf 1098968476817358884) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 9002857875967457067046) (lf 1138823)) (node (lf 1826971) (lf 10469212184) (lf 1826971) (lf 1826971)) (node (lf 15772377291) (lf 738667311078342668) (lf 15772377291) (lf 15772377291)) (node (lf 16577896691) (lf 1099008064269221996) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812045835) (lf 10939924496) (lf 120952453627952) (lf 1812045835)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 122607895871524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492573) (lf 9003074032256896827400) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 82208726765350394861289480) (lf 12885450816) (lf 990895278289092668) (lf 82208726765350394861289480)) (node (lf 7852236821) (lf 102266795671606) (lf 7852236821) (lf 7852236821)) (node (lf 1876163) (lf 103360468844592) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 6936741465019331723284) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959644179) (lf 131954482544752) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 105561170116672) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930667) (lf 122608834625604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 1062939679261065252) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 93463857463338) (lf 2483134469)) (node (lf 6510092321) (lf 12885426200) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 1004411577950584844) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131109) (lf 666607516205088776) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624500363) (lf 100066497314840) (lf 1098999263142838320) (lf 13624500363)) (node (lf 26941189349415) (lf 1134992876326535196) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675210) (lf 1004418176631062564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 765688909446594572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570207763) (lf 983075) (lf 9003002003250161090620) (lf 5570207763)) (node (lf 135802102669479) (lf 113262583201856) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 14966128688) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 7305712375291212873748) (lf 3293449) (lf 3293449))) (node (node (lf 51129237069845) (lf 6862891436130552741904) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 138546787385430) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 129749620613188) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 945857087824085028) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 990885382684540970) (lf 4764803079)) (node (lf 125905424130181) (lf 119853210615832) (lf 125905424130181) (lf 125905424130181)) (node (lf 62128917192721) (lf 1004392886789505044) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 8707628889501600137224) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537279629) (lf 10469531676) (lf 97863514849330) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 1376342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 122606687125542) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 990893082487259148) (lf 1007735) (lf 1007735))) (node (node (lf 15944596496403) (lf 981886984287633466) (lf 1062958370958999622) (lf 15944596496403)) (node (lf 33539064487979) (lf 16912449622) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927751) (lf 122607492726834) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 9002857866071852417044) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230797) (lf 95667175669776) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 860264503768612872) (lf 1630403) (lf 1630403)) (node (lf 1974385) (lf 945866978798223434) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 8117459195324550135844) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3391869) (lf 115461069619248) (lf 1122313)) (node (lf 127005875364007) (lf 95667980976156) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569875) (lf 1004418175557320724) (lf 14698569875) (lf 14698569875)) (node (lf 8255266875) (lf 846751501300236296) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222791) (lf 105564391891008) (lf 12348686404) (lf 11745222791)) (node (lf 102816619585683) (lf 119858042503258) (lf 102816619585683) (lf 102816619585683)) (node (lf 12987084341976450695248) (lf 93464864260138) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023615) (lf 1098955282677825548) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 10939531350) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 1080959576134516782) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 14966784104) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 828753601907441700) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 864770299064221712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 122604673859592) (lf 15503843527) (lf 15503843527)) (node (lf 111225898279995991730552880) (lf 115455701016658) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490127) (lf 91264028901414) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 1062940778772693030) (lf 286725)) (node (lf 221199) (lf 927820696129224720) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1004418174752014344) (lf 1663051) (lf 1663051)) (node (lf 17181843694) (lf 1099000918718709842) (lf 17181843694) (lf 17181843694))) (node (node (lf 1188963496369373188) (lf 3408255) (lf 103358656905264) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 10469687324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728661) (lf 1062930883168428052) (lf 1728661) (lf 1728661)) (node (lf 16980599003) (lf 8707709954294892953608) (lf 16980599003) (lf 16980599003))) (node (node (lf 9346855575561) (lf 11275624568) (lf 108863999836230) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 1135039058768003184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843877) (lf 990885382885965866) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 6936714443421567451156) (lf 2105473) (lf 2105473))) (node (node (lf 18143619751945) (lf 119857706958938) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 8855301948771138011194) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 6936741473815424745508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8117477210822571278374) (lf 1335435)) (node (lf 8191210140627507527822) (lf 1080949679992307736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611403) (lf 105012756086796) (lf 15906611403) (lf 15906611403)) (node (lf 16577880243) (lf 6936606350433440595976) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 864780748316999696) (lf 1098987168514752560) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 864776896133988380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278171) (lf 122606552907812) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 666609715228344332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88520417976457) (lf 1597526) (lf 8117477222917199183932) (lf 88520417976457)) (node (lf 1499191) (lf 12214599734) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 108858027065392) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 81368424251412) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 9663873040) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 981897974907617358) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1639378441600868458) (lf 12818448452) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309873) (lf 7305712384087305895972) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 801734197529428010) (lf 9463472261)) (node (lf 1335331) (lf 16107044888) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 1004423672578670604) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 738665108900970504) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887580933094851559428) (lf 10939531288) (lf 101167015690290) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 1080949679992864796) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 1062954526426628132) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 76970377740300) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 16913031292) (lf 1062960569982206020) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 134148203995184) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 101165002424340) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557171361) (lf 1080983765390327898) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449731119) (lf 909835982755938374) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 846766894463025188) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 97861098684464) (lf 4765048839)) (node (lf 125355399856260) (lf 138546787385368) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 122605479002132) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515496) (lf 74772159791112) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154255887) (lf 1080953531236483100) (lf 9003001997752602951730) (lf 3154255887)) (node (lf 1369129474381430800) (lf 16912810108) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1810589) (lf 1004423674323501094) (lf 1810589) (lf 1810589)) (node (lf 2105595) (lf 846753702739410956) (lf 2105595) (lf 2105595))) (node (node (lf 1677893637) (lf 1135014320964337722) (lf 1099008059235991656) (lf 1677893637)) (node (lf 94902964506261946789871642) (lf 16107044960) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911015) (lf 105015978426428) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9002902902068126203924) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638221) (lf 9664380944) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 1004393985495842824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856913457) (lf 1098989367538212938) (lf 62129856913457) (lf 62129856913457)) (node (lf 3260743) (lf 90166933454884) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 846777896155971622) (lf 155659)) (node (lf 1319063) (lf 9298140877041540218896) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 74773770788872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 11342520455) (lf 3539327) (lf 945859281344233520) (lf 11342520455)) (node (lf 101716168319113) (lf 10469965852) (lf 101716168319113) (lf 101716168319113)) (node (lf 1810581) (lf 1004393987374891044) (lf 1810581) (lf 1810581)) (node (lf 16846250203) (lf 1098953083654275080) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143082815497) (lf 12215148598) (lf 134152767570000) (lf 18143082815497)) (node (lf 4094058517) (lf 105564793733166) (lf 4094058517) (lf 4094058517)) (node (lf 843843) (lf 1098983323848310826) (lf 843843) (lf 843843)) (node (lf 8658067521) (lf 738671709728833556) (lf 8658067521) (lf 8658067521))) (node (node (lf 1261025489527685128) (lf 1135026965952036954) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68723570860061) (lf 1135009369001033786) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 1004423675799896124) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 846766893926055972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 1062940778773151782) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 11275075608) (lf 4362346525) (lf 4362346525)) (node (lf 15839494346) (lf 105015709630476) (lf 15839494346) (lf 15839494346)) (node (lf 9224480056519836713138) (lf 8707493781512778776584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 89619862126608) (lf 120952453726256) (lf 10403029131)) (node (lf 129204361715851) (lf 9298023790048298139676) (lf 129204361715851) (lf 129204361715851)) (node (lf 67626072694859) (lf 909817291058266148) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 828752500785184780) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87970662170764) (lf 1335392) (lf 103361072988220) (lf 87970662170764)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1990851) (lf 115454224359472) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 990873288056373268) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 1080943082922508304) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1135020364117311566) (lf 516155) (lf 516155)) (node (lf 16175177963) (lf 122609640030276) (lf 16175177963) (lf 16175177963)) (node (lf 3359031) (lf 8707664933691781955620) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3260781) (lf 846770192997908522) (lf 11074117765)) (node (lf 417827) (lf 102261024309272) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 1062954524816015372) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 738665111048454152) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206980094170578948) (lf 10939727896) (lf 846774591849726002) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 9298239962830412316700) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 1099000915631702052) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 1062926485121531916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 100066497658934) (lf 134148203872324) (lf 12013723795)) (node (lf 105565532897448) (lf 131955220676686) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443547813) (lf 1004406082942500914) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 1098979474081218580) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 783718703803252752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445602264933595545760) (lf 1135039055815114848) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194287) (lf 1004418178912763974) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 8707709969688055742500) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 1062947375842476080) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 11275567132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 63228026183699) (lf 81370236354580) (lf 63228026183699) (lf 63228026183699)) (node (lf 1693423836756607080) (lf 1098953083654111240) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5301985295) (lf 1134992876326117404) (lf 103366441599036) (lf 5301985295)) (node (lf 1369155863667154960) (lf 113260972654670) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 794719) (lf 122606955397162) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 1062926485121695756) (lf 2105535) (lf 2105535))) (node (node (lf 10537312389) (lf 105564055994432) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 138554572243056) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108016365720617126) (lf 122608835559494) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359007) (lf 990873288862040084) (lf 3359007) (lf 3359007))) (node (node (lf 121506572181645) (lf 9664659472) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 1004400582565707784) (lf 56630687948871) (lf 56630687948871)) (node (lf 70926084186193) (lf 120952655151184) (lf 70926084186193) (lf 70926084186193)) (node (lf 3195211) (lf 8707854084876131860516) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 8117414160427787976742) (lf 1204357)) (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 1099000913752653832) (lf 14698537163) (lf 14698537163)) (node (lf 8255332435) (lf 134153237332072) (lf 8255332435) (lf 8255332435))) (node (node (lf 11342585993) (lf 734172510832263184) (lf 1098981670956531760) (lf 11342585993)) (node (lf 828755251310133384) (lf 819740900531290140) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 65426781003847) (lf 122606552743972) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732019293) (lf 1098953083654373384) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 44533509398541) (lf 13087752250) (lf 134152767570024) (lf 44533509398541)) (node (lf 7852154901) (lf 131953073193006) (lf 7852154901) (lf 7852154901)) (node (lf 1892581) (lf 12819300400) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 6936723450620822208532) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378251) (lf 13087211616) (lf 1946378251) (lf 1946378251)) (node (lf 8389107741) (lf 981890277923536960) (lf 8389107741) (lf 8389107741)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 90165322580004) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 101166478655530) (lf 2483101701)) (node (lf 6509830169) (lf 11677319192) (lf 6509830169) (lf 6509830169)) (node (lf 129757137682572) (lf 76972189843468) (lf 129757137682572) (lf 129757137682572)) (node (lf 8389566579) (lf 6567707497755597504520) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624270987) (lf 11275624472) (lf 1062964968028782640) (lf 13624270987)) (node (lf 1053944578863022218) (lf 9298086840443081441308) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357961242) (lf 90166329475108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 738667310071709708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1543675923) (lf 16107462768) (lf 9002956967253887303740) (lf 1543675923)) (node (lf 101717107957911) (lf 131953878499386) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315726437) (lf 122610311200816) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 828760197903564820) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 85771570872336) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1080983764853276758) (lf 1564859) (lf 1564859)) (node (lf 16980517101) (lf 6980100164) (lf 16980517101) (lf 16980517101)) (node (lf 3506487) (lf 891813892295540772) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 93465468239914) (lf 1006706695)) (node (lf 1466531) (lf 113256140750872) (lf 1466531) (lf 1466531)) (node (lf 62128917192783) (lf 1098955282677751820) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 9002758780282980319240) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537246859) (lf 107213659275292) (lf 1062947375842623538) (lf 10537246859)) (node (lf 1071961176664260774) (lf 12483625018) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567320846489067548) (lf 105015709843494) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445872510601273245884) (lf 846777894411141132) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 134148204068932) (lf 14161436819)) (node (lf 105565532897448) (lf 786518) (lf 105565532897448) (lf 105565532897448)) (node (lf 7986815079) (lf 1004413779524010034) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 846758099175309332) (lf 3326229) (lf 3326229))) (node (node (lf 86322065875085) (lf 1080956279210246160) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 122606687084582) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 1062939679261229092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 108863999754288) (lf 13355901063)) (node (lf 100616656707719) (lf 92369446502428) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512453668770955282) (lf 1004413777510744084) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 101164197117960) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 1376323) (lf 1062952878501363772) (lf 13892722831)) (node (lf 7717969971) (lf 11275075670) (lf 7717969971) (lf 7717969971)) (node (lf 1827035) (lf 860290894329774122) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 1098955282677628940) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 1080977171206242382) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393259) (lf 9297996778346138517550) (lf 138001394393259) (lf 138001394393259)) (node (lf 1621361843598311524) (lf 120959098355804) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490079) (lf 9003074038853966594068) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 837748701971038224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512300269574) (lf 1004406080123928584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454063665) (lf 129749620613200) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359055) (lf 801731996492890150) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 91264834371622) (lf 1204359)) (node (lf 1237135) (lf 864776894657298456) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 1004392886252634124) (lf 14698504331) (lf 14698504331)) (node (lf 16846332147) (lf 1099008066416705644) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 9664225296) (lf 6979878960) (lf 2885787659)) (node (lf 58827831894059) (lf 837755299040804892) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248573974) (lf 860290893927120932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 6051198665889813790732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907356971112272592904) (lf 13087801408) (lf 103361072889916) (lf 82209907356971112272592904)) (node (lf 7852040213) (lf 105565330604086) (lf 7852040213) (lf 7852040213)) (node (lf 1876131) (lf 122608163455024) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 765693305077186580) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959644171) (lf 1135039060579942512) (lf 3959644171) (lf 3959644171)) (node (lf 139101174472861) (lf 1135012667535917120) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930661) (lf 111063492804676) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522863) (lf 1098968476816900132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 93465468076074) (lf 4630618117)) (node (lf 10805813393) (lf 13825064984) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806795) (lf 1004413776973873164) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389566565) (lf 8117233999950018412552) (lf 8389566565) (lf 8389566565))) (node (node (lf 7453250302387237781643) (lf 102265520603160) (lf 129749620686896) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 981870487116922908) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191345281055680184474) (lf 1004423674189283364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 8707628891700623392780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570224147) (lf 1335416) (lf 1062952873401057340) (lf 5570224147)) (node (lf 100617327796375) (lf 12885606464) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 129749620351024) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 801722102901522452) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 7600761199080276983824) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806208975238779502624) (lf 1135039055815114838) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7584211051) (lf 129757338239044) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 990893084097871908) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 3506545) (lf 1062942977796407338) (lf 2617368583)) (node (lf 92370051022980) (lf 119854821228568) (lf 92370051022980) (lf 92370051022980)) (node (lf 1513271053890756686) (lf 1004393986301149204) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 13087506460) (lf 1062947375842721842) (lf 10537246853)) (node (lf 35737416622097) (lf 14631108698) (lf 35737416622097) (lf 35737416622097)) (node (lf 16980353243) (lf 1004411579695415334) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 101164465848332) (lf 1007727) (lf 1007727))) (node (node (lf 1677893651) (lf 981891933633462330) (lf 129749620686928) (lf 1677893651)) (node (lf 32439015923739) (lf 14630518874) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798663) (lf 1062972119552196658) (lf 7986798663) (lf 7986798663)) (node (lf 3473689) (lf 81369229721620) (lf 3473689) (lf 3473689))) (node (node (lf 121508719730843) (lf 100065222246416) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 1004379691844468744) (lf 1663171) (lf 1663171)) (node (lf 62129856946281) (lf 990902975072010314) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 9002902910864219226148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 120958627840048) (lf 13745036271623)) (node (lf 6715398561535624495238) (lf 100066027552796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309182611) (lf 1004423673115541524) (lf 16309182611) (lf 16309182611)) (node (lf 8255135803) (lf 7453331357280361742344) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 11275624534) (lf 120958627840068) (lf 13892706439)) (node (lf 133603213631667) (lf 131952670539872) (lf 133603213631667) (lf 133603213631667)) (node (lf 12986944728738600452128) (lf 122606955561002) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958111) (lf 9003074034455920082956) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 13087014998) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 100062001283126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8255283307) (lf 129757338861676) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 6936723459416915230756) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615890572) (lf 864770299735310352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 1004411577682149384) (lf 13893165191) (lf 13893165191)) (node (lf 140753663541484) (lf 122609640210514) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539279) (lf 891803990382477350) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p35584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa12143c253050d0ade12a82b68607095c181430784ae0c1a240c3e1090109fe129827e86870ee41a1434787720d1a8c4c3b723110c2e12b830a860b095c182430984ae0c2215cc255057110061ee8400879b0ed41e643cf876a0f3a1e5c3b50795131627b84c4898313dc26044bf89ee12fa261c4f709854a661ee9298a55b1534911526b84aa49aa919c54f246549161209244a3f7095c8fd52ab809249f40b852a98b9e181a953c13100e20a0a952c18b254720b43aec86f0eb90b6613f82850ace0b623b8c77104154a8602183eaa53f148c32348179066205a3d9c86f0f650a06038822684cb09fc14080130a2e0992432c7dd10c94a7612083d0a5371c141698226a53301e42b68400a52f03f407c802ea52b14940118282a12313bc38d85009e5f3cbc84881c51d954a4e118883503a21db63e9876ca50b08f49425291939a0b94571528f8d120dea282c4ef0a094a362e585c90a654a2e0d3802e9c7f20b4436c86f10d938869458e3f0392072c7104e3f9c7e0714715528b9c76389c0e38e82a51301b40248098a50f1ba437886cca3fb1c748fe92790a654a16277871b0a0248241e1437d876e0df2941c04b250301b404c47978f8a1e5a93fd27924f549f600f8098a4f701b414252798ad6159c38252778d120df293ac583049a478a8fec71d23f949ce422873d904e1cf2938d0a7215610f485a461581ce0b2a2b0c5610c2a0cac28a826d0e6e20f21bfc3b706fd49be1db868906fd49b60d581faa4d7166405e82b6a4d31c2431d86aa85b70eec16d5267876a09041e5426784a2153c13352658a7615da931c5d70ba614ca930c24d013e0a9a1f4c53b07d1497e1288289068e0a1a712ce251cc2044c7614e25822e046c712525d80a205c292dc70b0d550f9e01f83e6a4b30edc30f862306f5494e12892528e4f15042c183d5049a027c01f87268fbb209c3ee52578a9e191a92ac04f04bd494e0278266a4a3152c3638646a49f1f7c3abc7c50ead46362b6918ca49b1bdc37986f104fa0d2c10f82dca4971c7c36952498b8a0ecc17180e70591491e07a812ea48b0e7c921c71f07a1490638783c0a47f13bc38b845d0a0548f612183d0a4770f541f3c54107cd48e604f91eca46f468c3bd523587ba13e4200413381560a92096c133042204b2919c25100a20992918c15709010cc61d88330a45f00e41f38083245b1cec3eb5205875a4812915c03907cd48a61ee807302021002913c33523194896017918f06020d1a911c04f04c548863e38799910a1e6290fc82b243b21fc3b3521b8d0a1a0c29952198486485e07a8130a42b16442ed426384a2098a141c25305054636129918c87a70ed41e95213840e0482908c68709c61b4a907c3dd048604c403980f7080148360cd84b888a313e40808450a4171a2c23d84c0a4131f3c418c8331061481e1218130a40b08f41e25203809a46b401752018cfe068c1b551ff876e1a448fec5c90e0947ee3168157060d07fe07a8243025107f60fe820d03fd478e28a91e30b5147e62b1806707f547de12d91f5810a1df439dc8770e7547ce38e86cca3e3204c4428758a3df1a7c2d451ed8066044c06551eb8fc21f52399c3e30fba1ccc8f4c78104b50f8e1ea83e2a3cf09642a851e58a2a478e4248875106d47862f685a4a3bf17ac8eec5810b490fae1ea83eaa3b7160c2d251d98bda15d28ebc0e103ae078411351d586ea089a8e9c3e70b5247463ec884d90ce21328e7c1e7024e03823c7c1db044d1c9e153878f0e4e47363ea83eaa397147c28d836f06111fb63f688750fa947262a2804307d5471e315869306114716118820b0a021dbc4428828a3870f6c307813d08ed1d5642a8754a383033c3f688750e8146fe0bd864f031e46f633691bb8ec220cc43851b98b9a18128dbc211041e0b6c37c8348a36b173c16d51b3876205e432883330cda1ebc4428868a3631a1c26045ab816203822d3c5ab0a12169a304d1ad02e1180e30186eb0c1146be2c085a8a03743dc144901aa35b05240a38226a3570944144825e88a3176422846d787760b6236ac6d50dce1b5a8c1c257230546a627c84508f1b153c8ab47378e6e1e323f4c8270fd146668cc878ea34f21d43f647e18e4e1f82003c0070002156c13551a58fc221d441f51a390ea1e3a8d0c7e30fdd466e2c1919a901f001c001858305491cbe397880e80130024000919f8ab20fe2420c5770e571cac420519d8aee143432047e38e561f8a8cdc8490b51466643a8848a32f16a42d2870b0bf91e1e43b8786a32b15348aa42d587760b523fac7330fe91e463c388770f211e1643a87848f27219c3c9519384a2099a8c8c82f0e9f21743a7518f830205fc01743d1876a0f428c6c0790509462e27b841708a146261cc824107a1461e3dd888510f50f0e1d683c28123052c183408b8116024401751858bee17cc88a51838296188c1835181841e085c0fd517f842208640fd517da2260c6c7df517b866a0d4a12dc24904b545e6129852305fe0a1a8bbc6ef0dce06ac1be51739f1e0c5483250c5a2e643128bac14b005e14bc1845173a2e60c4418d8fa0a2e73f1418690cca2e33e3418d9084a18b3ecc862831521f145be8b785f30bd6424a8b7d0950bee44fa8b6d16d20de17dc874516d8be617ac836516b80e201d411343e587aa0f928b4c23d0781) (ReplayFast.packedGroup 6 0x4de62a69192a6ef20544165375a31e0d5240ec81d10554dce3b587cea6e303a4090536f8b9e4db638e8606a6374c6c1f5536b80fa10129b4c21107a14d9e40993659052141291ec72124794cde0cc9336a6c7069c0d4802ea6c309a414c535f835e089a99bc38f266d490e1219242a6bb06b40fd47738e9e1dca9adc1ab24dd4d660d3816d03f14a8e28292a303214d5e1f68444a6134c2426153558dd21bc436953538e92214a9a8c5b70da54d3e2e384428c4f189c382534d84824d2e39083d0a693171c1645347848249b29a2c05104cd4d0e0289192a6831cac3be533f8f9e4cf641885048feb1fd43ba46918d220dfa99dc4cf0e1a140a99cc6f306fd4cde33b836ca66b163c15953338e42181a998c8630f9146e638e91b8a65f1ff441d532d81ba4c12971c0e3040e4b8a995c1ad25dd4b1696285faa65300443f583faa64f1414951818ea64b1b9c37584c3098249ac23e92970dad4c8e06f816f03ed4ad638b92b5247d4c861348294a63f0b5416d85d3056d4c762db8602a6371e0c3ef5319a322141298bc7990e954c561e092c3031d4c4e8c78348a6231a4c262530f812e4862986c19503a14c2e32d817d093d4c2620392cd8b864b32983c7690eba062a440c1b709851dc690e87708edb1db44405305812e04b2981c6430d994c061fe8532a5ff01b414152fd856a0e0297dd2b50a05484e90981d2a5f305ec0c752f78a9a098297ac1ad09854bce2e18442a5e3166c21c52ef882e130a96bd2d708854b8606e823f25c102fe20d80bea5db105c22852eb81ee4ba606e812ea5cf217c2fe52e5836e1a4c26152e386da0a7436b43c38e320f0a970c0f7025d4b7e3a887cea5bb03d436b52db8e360f0a96cc04b04c54b5e2038436a5ab16e4969c6450d994b4690f81d2a37316dc8dc52cf8e360f0c9048502a59b03a422152cb8d0e130a430c7d110c14b2639287d4a58f48743ad52c5a5821412961c7610f9d4b06418885ea57f173c36b52bd8bb21b5a95dc5c705954ae639787daa56f140495ac6ad2567218c41552b1a47e4abe8c88122a5371f743ba527f8f2e1dda92fc0e70245490639a8828a45f09041e9522b80d201ac11352258e621dd2906c20b107547f600e8098a3ef03a409151ef8096097a8ebcf910a8a3e7a8e9c70d099e14028e7c5cf05ad47360ab862d06114716060812ca36f1aac29f86aca33f094c8fe519d8a8a47328bac3bb253545a602691d6911f497c141488d87724892445c4ef238922261ea91d2910f14e48ce42d984a60b622b0c24b0ac12216129927e91070f54917487f806e47da43ec53f23dd21de12b917487d300e41f446158766185243ac3ad248121be1ea922a8267161c099486789e2483242ec213236d20ce1eb919e904f011c8e7481f8a7a096a1e2c3ad07890b261d982c88547093415142a7849a0a9a154c24d05510a9612682a4882b0f6420a450389de140a1fac3d707e90fee1eb83fa86670ec4199426d849609b2135c24b04d509be125826e85970ecc165441187b21042197c3b1065d0cb61d8832c86d30ebc1b447d3875a45a21e0c3ad07810efe1d683be88eb0f6c23a43f787ae0fda1fcc3d707f111c61ed847088f30f6c23c447387b611ca25cc4f10971110e27a84428edf1f4c3b747d18fa61f423e1c7d30f851ee63e987b88f3f1f4c3cf47538fa61d4a105c83304151dae419876a8ffb20cc3fe47c59066207a3a8c8330ea11d86419876080231f1400847a98f8a1ea23c1c7c50f051d263e287488e7f1f1439f4731904e1cc2404c82710111d1e41387469023209c408485b90ba216a3fdc85d0ff51eb643787ac902b21bc40a486390fe21f240ec87f10391ef643f87bc8f5721fc3d54837910a20da39ac8850e69206e442881a9027221440947f7910a1fda3ddc8850f751ebe44287ae90ab2154431482590aa2092340c8670d01069643381a49047219c411480590ce20123f8c8670fe11e9643387a48e8b219c3a2480390ee200a3d1c8770f451de643a87788e4b21d4392480b90ea202a372c88b0dc921e644786e4907b221c372483b911a1b9241cc8890dc920de44186e48d0321e43404515907214523bcc8370a291dde41e85148eeb20ec28a420b8eee082a3b9c77504151dbe3bc820a8ec71dcc10547358ede082a0d2c7630349004639a80108e631cc4008472d8e5a0042394c72900211c9639280108ecf08c42778503105621fc3b3819903a221f433b86ab105222143dd831706d50d9e1d7836686d70ebc1b5436d875e0db225bc4f1096d1276279849c893713cc24d449f89e6127a222c4f50889103e1ec840e88270f64209440d87b2103223bc3db08ed1406277850089fb13bc27e44ff89de13fa848c23d21214a3e1db928ea36313dc8d8528385164a0a93dc25324f549de1db9276a44f15b4913525584a2495291fc23b247d481638d9204a48f090c92352318c5a48c28e4c3d52391471e12b91c6a4030ebc90051f987ae47e2905c4f7241546d61dd91b4a35701448d542d787760b5a16ec3bb05b9097e128825e84c30944130445589f21152158c25505610ad612a82b48567095415944bd89ee12f2212c3df0849024612b8090889f13e4227444d89f21132229c4f908a50d161dc834486930ee41a4434b87720d2a1c0c3b707010dee1db837a86f30edc1bc428584a6)) (q (ReplayFast.packedGroup 6 0x21d29f0c3b70356089a9efc1ab06fd4f7627380df08714f6e3738606a7b3139c991932b005d4e0e13882dc97630ad42e89382942b4f6450a4bad81ba04b250ad31d265a281e5038bcd142a11645d84a07940e117422d8bac940f284422b8a06a7b34c7497093caa7af17640808452a7974f2c5b648658a8a0fac4328640a7ab06a405fc0fb017d2e160be8b84a7a7035c20d8430a7a3078c8d653cfa61243129e6c0b127914f2e5b4845d13dd4e5e9cb83eaa793163c15a53c7856a02d4058812ea6b70e749ad52db847a4b6a9e2c1ab24ed220620f81b711020dfa980c4e50d0e105c97792d5097a10bc10c847b0b624c0422753c38a32153400a93c1884a10da8c8d19102414efe0be865b04161edc19853bd81fa09ec16d47738ee604823b4c04701c11d96277817b24821412086c199075e08b408681cd021204443b1875d031104363b487650eba1cd40868188a777152c32353b980b609b28cbc5d9232d4ede16a93b5843e0d2a9d9c597056d4ec60e8820503114ebe0b2822b03a14ea617185faa7431d843db5307a60e07523e2c3151cdd030e06187c516894e7e22193938ff620ba9b2c3a303f14cae0d3816d03ed4c9600580cea61b0bcc90052c782fa4b1a984c14b06054bee28092e3a5661aaa963c4f3075e196c17992b586621ee443c47c58f8a27ba5c8c70d25f52e2616d827304f60d523e2cb6d17222e243e28b68a4274a5c16d47c589921f1225fc3e107be12fa3e2c4e7076a1f141cc81ab231249b48bb81f926461b9c06b825702da0dfc4a18b631102482c95a80908f8b139c5b192130f8a2b9295ad29709ee089c8c7833b083e1bcc16d47c5967211741a687c51655484e27381ad264624fc4a183b505c62b9458c834d274e484c0b6847d097e13040ac926b0de6087c36b521389ee4a5c11392130de6174c20f802f056e01d416a521385b609cc0c151b785e641925c4cb9117122da28cbc10105b52e261e983cb073208ec22e84c909ce250c49f8b63035a2e2499193250ffe2c643a9879f05c64e4c5724b9196d2139c11d923f105a1d743d98b911492465c572834d165605e48db818b1672056c0d581f8a32f48fc41687b307322ce48db9197165546de0bc82f327620cc28cbc34d15c92e4691f88290fee1eec22e823b09de139c1e583d307321ba43758b390cee2e245b181a324020bcc83f8b2b05c64e949718b18971324fc4a186e709ce06b499584c326464c945a88407163203a49a74b858cb60cc25bec45124d64af2061c0c316d1107e20f81b509852ad600f81709547105c4fc4a9ba58e073254ac76f0ffd27e637386eb1283130c49ec21923511e4e1a683d30dd21bac9d6432d8eba1d8a061ca8f018627ba062c53b07d5030e1968b6d099e48fc4158863273e08c490e930d105e216c3a788290f321174386879311da484c06180c5127a250458c80e70b8a492409182cb0bfa016c2fd85830a6e156c91248ed85c62c623c9c4cf247e20a43fb845d11da2d8c349879291db133c91f882b046248740cd81d102ca2922474c40709b2130a3c9c1b725da13649848b508ecf01342d54659809a0382196c70d065a280c5d08b89155a11741b4c4cf0ecd0cb63868369159a2724551845d0cee196426384c915860cb454a82e30f264ea454d87c585e64e9c834479385c6117483d432d8476117455192ed156a03a42e1879327522a6c17987c5040a0cb428247c586d64cf43e04793a5da2ad42e180e9154608ec22e83d30dce1f1454d82f30f264d923e2c3d30dd61ba49d68a7a8cb319dc1d7823b08ba23b4474870d09de48fc32c92b5105220ac417859f0b3a218c42d939f236e465c54a80e727410da638684cf06d227e40cc8231136205940e8921d105614021b4c4cf04621c341b48b91033219dc3b3845917621f145be80e7275e4ecc5c282f306d61f044188500a7670d3458253af972219dc0cc84cf04621c3427783d30dd24ebc4148500a75f1eec9d2836b05e62e129d2c3af0f761cd41b5817305e20d1a3e2c19908a24af42038417053a2f1c1b688670f8a1f021b4c4cf0e1a11743b38b38865b20b441487b30f761e4c19683690de609a414e82d6a747086426147938f761fdc1b584430326101c26146598cee0ebc53d823b05c623b4474870d09de140c9d792b5105220ac41b859f0b3a1eec431939f274a0d3454d82f30cb20da428a879327460daa9d2c649152a23b447483d3274a1bac1b58369275a067c1528a9b0f26196428a53ab84e20b5c16a86f927554ec632d8b5aa75f1b7c2f192b48feb111422185590fea104a9d6c27105b64eae10f8348a7530d3453d53a7860a0c0c0a9920aa74b0bc41798a9b04e20d129d1c19f054946de11d870d0a0620bc42d882b10c620a43dd88ed11d213bc1d78677256a46dc2ce9197274203a497185d915694e86417874f10521eec09181210066033c0cf809f06d9465e3a087470ef221442e091970aae20da95ec10125794e7e31b867324b54e76065939b8e921f7a9ccc7df07d54c360b0930ca72f15dc9cac72b0fad4e4e07385c5024618549c8c07d26c14e3e024922b005d4e36024938ba45602629c4d2b30a014e1e10c8130a70b1d743e583c4a70716648d452ef8d0e4bba9c0c41708614dfe1ff844ea59f08f4967537d8a9e0982440c2b505621664440537b8096) (q (ReplayFast.packedGroup 6 0x30f494c8c20a98b01140218c1f1832530e2a69342a98314ec39954bf8b76163421846af8e1a1abaa5ec693036e0dfaa5dc58129731504a4954b784a6094414954b59c7e19a29f8ca2327e22892a59d3950ae94ad6033826a9c93045c0654e378ca24ad23dec7bd06d538ce71b8315062e38ca71bce37063e3922a58c51308ed4d0634384bc9b3314dc6cc934104b552be08980d0a95b027439254ab8ab6016c13554a78142529aa54c55900ba0fe2a53c58108211f9e23b87e71065529619a8284a947156c9dc54a18f0e1ca2a4fc335060d527605d80bd06fd525e01e80371c510bae13582eb292b1e943c4546fa5720faa64dd42d193531b664d942d18d951ae627866898db326c15c8c6ca8570edc1da942a98db35441898c6ca89b1cd43e34ccb828a332aa16c5490e65332e30d8476993f0b8c1354c5b8a9201141f54c558e2a19a41e28c4f8fa221ca61accb524c9213e42a884e985f1f441e24c2780b62f72611c5830b51017e12580a300be004260dc4a308ed2f761f5922d010d1cde39b87de857351ac15c8c1b289a0edc1dc9309060a188c5ee83b7076a0e840f9849497bb332c62d831d193d0ae61db83b906060c1428d85290776009415c860b285a309c62a8bdd24a630d25eed25307aa30341258c2f18460a3c2c18bdd18920fa42ad929a984f51bc6138c4f076e0ee4182851b24a5309e1ea8c0d289250fc6118c2f285a0a3c5ee8c49184e016c1f4855b057a1f54a44c78504d53156a358c550a8a14fc651946f986a50fc6dd4c55a8d60edc1dc94890a8251046658c55287e3872a35c2f128de15242a3946aa8df1ccca37549387d647442d2548d80b6523aa45c3b707725102a37d46f1b695226178946aa8ff0edc1dc9308a8ef1f7ca3ac783103d51bea37804528e951be17883b707724c24a359459863e31b2939c58310f9384605084a30825369e2ac805d0aea021422d83f89b3315646b5c5eb0ae9335e2ac931a995302149398574981b35ac6548c0d0a7a335ca2c8e111b321564690825b0efa1cac6d3931b8bee15d2708cd6b1952303429e825b1952303429e931a9ad732a401b804517f2335ca3b8d6a981b335c60694771af530366068ca904b25222606cc0d1c2232a412c946f19ad30366548c0d006e150ca3f87810fba0fac6da547f9952150c01b825a9953525466b948b1946335ca458c93195233042f6853707720eec03682870aa6331e2ba8cb5908a32b63ee83e2995351fc66b9459291a33046548cc70ab2524c651842b0a7632b465a843d192600242fb87e1107e15d2a49d47f291a306c01f8ca2a91b335ca459492a8ff335ca3f9497291a328a3a1c7430e760212a4dc5590ae952660679353235d519ea33884aa92f51fca4b8ca2a3434684208426584a609923cac7950e8e50eaa4bccd704a60eec1dc8264a8ff335ca4a948b291233041f587d70e56522ca3f549599ae524ea2c8404a92307b432c548f80720fac9168084a86b50d44225455876e0ee41dd82b328aa0ac2a46c2891ad5522e1459426a913522429e853b194552266da85491981521e3d98762a90b2b4c16f8ad8a90705ec9f69481a376062aa3fd4591952156464985750bee32d2a3ec05d010d51ce2948646a8df0edc1da946f28fa328c6a89473061a3704a158d82a8fb1ccc64dd437193551ee08887250e82031aa3cd39b287551de1469426a8eb4c6c40f5473994651c618a8d50a8df0edc1dc83bb28db0c141818523003e0a1aa35c3b707723704a208d50a8d3027c06554678e5615d2a32c3b70776166405e82b8a8c7160c3bc54618b0e104299ed33d0f6d517e09e860f08e91f9e39787e6a8bb0ee41da834ea8b713d4077820aa8b30ee41dd94578ada01e414354558a42007414354538ab20fd2a28c5eb0b49513e0558587082551361db83b902ae18b4185544b8f3e21e2a19c3b7077650caa24c3b707764cd2a23c1ed0741511608885ed13d9510e29b91e0a883188c182543f8a9a494aa1ed353019d50ee04f80cea4c3160c93054398e8a1dfaa1bc3b9076a0d4aa1ac7dd07d550ce05882b085f70bec3bc54318ab201741fd542f8ab2499266bc3b9076a0d4c66b542d876e0ee418283030a36005c131542b8d8e0e8aa14c04b0a9e098aa13c3b9077609fe036827ea75317149d45425875e19dc41b54238f5e1f1a399c0450e65508612a825305ad189e3158626a83f1944179832e8d5b19dc356541d9e92506e887831f1f755066321864524c54b8e26486750e1a08c499d839725c54e7e11d80e9273e1412a0bc0dd047e07eaa0ac05b0072021c91683e4a827193c0bd823703161d64409849f07da1012a08c1b70d26130297dc70d25f5503e07880f3005d4b7e96f83c4a81b066433b836aa817197c1a554098e1a13242815371847611649b854078cb605f4199540585b64c7c3759188a8070e3c59b5401899e074a9ffc17b0c9e12723dfc7b30f7d46763bc919c907b1ef441e53fda5661aba371c82d105e21b442d866d0dc617e29fdc50527ea1ee441a52038162095490153f98462066c26592d1a5a214029fbcb2927eb05e43288332a7e72a245b284cb15212a2626484cf15114fc62648a28972319d45c853ef846e063a9f6c64f0cd14fae0bc817b16454fa60bc93e682ab05540a88226a7cf1c4c993c237264d4f9611a93e38726) (ReplayFast.packedGroup 6 0x10c2468e0b090a37fc09e84a308e61cbc24c426f8626099c662414394be378a09fc44109f621e2085c0670ac60fe2052c4eb03f100366dc800d1afa00e46088045198a00fc626828f24a9003670d854503820fac3ef87db0f5221540858d9308ce183c006815b027a050c320831f02ca33146be8495014a1bfc112870f0e161a6470a943f0a9a4bdc6269193051e0a2400a8c1119d234f416d811129a20bb2052c3eb0faa202c23a87df098e35f433a874909ce09bc09f8de3014a313492a8a6d051e1012052c1c102f61d245ed84ed014a2b22137c4b10346378c52f84270852343470a87271899029611b8501105a20a43ae881b0e6a063c25c80a5020e03220a1c1c11c36364c307854507d61f54405800d027a11d40bd815b08ce042c3ef874907aa2f6c24a863b02ca04fc6f184b1098e13b427c84e509ce2b2c55b88ef046e1c4c2808a5d248104fe52f84291a1a50ec626400d8286321470d8d930c1e042c2a283eb0fb620943ea880b0f0a1f841ea81c117b61bd437684ed09ee13e431d848f1c16128c2538de314be343400684d7037608ac09f8475177a04d436685b129a605c209fc24d02f6193c235818b0eb2204c39a849f01460184392400d838208dc38994e703821c4c11b8bdb09da13e423a800d027e062c3ac87610e6a21c4336864d0ca20fec6e9929919d20b141374143990a386c6c9860f021615141f587db10aa1f7c3a48641028613dc27c84a3099a1a7c6f18e15085616342128c4d0136033a6c9ce1b09ee364a085ce1b09ee042c6c9cdff07c248c46ae8487062e321234dc8150ec5042e70d854507d61f54405860f08ee04f4642810b0287123c705410b8382386c2a283eb0fb6183c3ea880b08e211dc09e8c85028604d4007817b104a1f7c3a48bdb09da53a403e804902e206340dd875909aa134c34d86a3046e4c9c6c9873503da313408580c8a9d315141f587d51016183c23b813d190a050c00781c108e205ec3ed87df0e922f6c27684f709f253a4351863b1b262f0c5d58237099e062c561875903da1cd462680e9019153a641288550a8a1344a098640a9cf46fc03e9412a9cb01bc91a51c1a382104aa70c523060d53662a08888a7e321443ee83e6a3d31d1c8f44a5f89ee13e452dc0bd0b321092514c14b10cf188c18444998fb60f920e0c499098e28a434a848f0906123452f8c851b7237fc70d813d0c1e47243ea880b08ee19d452d8de310ce109c214881b1c2a31344148699038214049f84a5b9bea12642478c85091a386c2418dff027a36e402191c9063e33146be8a290c761f5427384f914da374c21e8a5a94db089410a84f9253233a45368c4d24a6013c92a8517051e48d409894d7803a0382536c24b080e36e41ea80c1014210cc39292f700b60a3c6084a5f891e120c2468c851b7237fc70d8043239204f49274a5d81d603b43924a298932139453384e7145208c45338499098e2904536864f0e26140452ac82d10da19b2511d4c3287e07da510c54f24a522d61b783a28933382c24c84f7148613245224499949635f470586f5044a1bb410a821d29ae321424c8cc5116a1b3497b943f051e31340fb8d3d025230440e38111134522d624c8cc5116a1b1c2a78755a4a610e224cd4d7190a22d4020849903760e7451086c71c2a0c4c2a18d5d0c460c2409a816b0eaa1f6ca6c4a21a9ae28846424499a9ae321424c8a21863e386a24cd4d7190a010412488b51c1629045ed84ed09ee13e431886c71c2a0c4c2a18d5d29c637fc1ed813d1446374c24c8db907d61f543ef875702d6070c0de8a2114ba295452f83f10e2619bc392887101d6082a510d4d7190a0c4c6ae94e31bfe382c51094e0a9c713dc64f4a219c162884a6b8c850626357445a86c71c2a150c0208249148213dc1ef92311bfe04f423494e31ba6288e27c929919d236e42018a22a9c70f6c27b84f907e20fbc6dc83eb0faa1de4392857d01361092510c4f91442132c52b54e18946378aa6bd4d71c162874a7084cb1489538627b8a42a9bf0dbc1d054dd86960d4aa6bc6f50dda535c66294c329b74d1436654d7a9ae357418a84911c35535e45a839d02960c2428d86232686535c66254d987d636e2a6bce1b0a8e1ccc6dc48b5916a1bd437684910da153561e883529447505460848b58dea1bb436886d31b26382c10a821d09ee13e464281f903920c641878a23116a33146ae92311bfe16c425182671bc6534e00a8424a7e3299c31d8a6494c34fc4a698a5d099e2982a69c4cb099a299a9a4c0ef2691493e927816aa9a34f2415e8d0ca99f1bfc3768600a99b1c5c22e923f25834b042fe483d8cfe20f4986488380b6220a5dbc4f709f22ed45db845717454cc699886aaa997156c02d82bd04d553260a68480987b17742dd4c2d989a14ec3768215187a30cca648c1900860fac3ea878506320c3c60f8c2d18620f441ac835322f60a3c1938c2129462f7aa64d4cb189953160a5925c993f0f849184c438a9a4b6261ed4c50a760fac3ea87df0fae1e14405873f0e56532c6188c19187a3164621831f183d310e2a68261051e0a246158bdf1842156c02d8c3f8aea327c0424c3d89ee13e4928848d0a4614a43108623188e31146168ccb094630fc212801d188648d4a648c3ca997531429d83eb0fbe1e0ca61825b183d532666b8c2aa98f)))) (q (q (ReplayFast.packedGroup 6 0x1f7c3a49469022e319a34ec3f914be00346c9853710fa29b4631824d0b061a74241848d18fa323463883db1a111a7643e8d9307f2297c631800d14da14dc2038c7f18e200fc34e939690fb364c62683f9001a21f452f8c910b0614dc653803f07d61f644269451197121f61fc8d93091e21f2444d39524c921f60068a5f10fa222467f803f0a6e13e41f587d70e564e5ca17855b1823340494c8cd0974f1a7c3204889849a003429b8a5f090e22246e88ba71b5e0f6c6628849182234925d3c00d090e22246e88537174e182c2488e070c361c9c6b2835b00213746006855b0ab212442204ba787aa160c1268ba69113160c126853711120f546f183f51bf634263078ba7a5360f9a444c583049a14dc6d785ef111236ca43ec00d0a6e297c243849110fa33fc6d785ef1b663714126858311130f6c34f860f23c521f629b8a5f080e00fc1f587df0fb21d2442688891a12344427b84f910fa15f4212809b004a033c0dd925c911300fc6fa8dd30d3b160c04f803f0a6e13b427b84f9111237441f5869d0d2e192c3ea87df0fb2468c3a4884d24c20a94a1d946928a216941d784cd099e039c2ef8ba7265e4d3a6e9cdd31c1d37d601f84871bc637ec3078dd09bc70f549f892729ba7160c29b88891ba21a5430592569ba3160c126853707aa0fac3ea87d90ef221342b885a49b730af41754d93991203046bec48f0871357627c855b0ab22ee269ec05b10fd34363ef874928d133162c191a30ef2498430d860f06b6354c5148dc497932f242658bce990b2dac2658b64989b00f4006853d190a1f7c1f58c4c990b00f4a3a800c989b349401e800d0a7a0fe427b84f9178e1e043a387dd189a163421283eb013639246d54c4d87f2297c0068bc70efe21343c087dd007a14f41f58c119b7e33fc2c191e097b7052c0b84bc7807a207a5e0c43d02152a56a618c9687f30fe42478a949773375494c8cea976f163c15b4bab8ab615645d4cc8f253232aa55dc23d0e360f149049090952b2a54638446f8e4a11bc3bc4a95807e003429d83eb0fae1cac5368c7b0aea17dc6334a6d89f2156c2ac8c5f11df4a64639469989f2156c2ac8ce12532372232bc7ed07d5188654a84428c271164074823b2632048a2f7c4f90ab615642f0ccdd253236722aed4c3194d13ee024828f04bd11a608280ca888313e467692991bb110fe27b94c887f3030421843f589f2156c2ac83f399ce4a646e841c1807e033c0dec7492731050e2c785ba827f128c665401182960c22006cdb9001a50b4662400d801a12340de8db90022313401f83e5002207047058c851b72313401f87df0e9204fc0678d0d0142050a0e0c491001906f60de8db90022313401f800d03760704642848b24ba37fc0a58d5d07ca0bb695c8cca83830044626800d038e07020dec00d037a0702137c54f00c106f60de800d09ee128c6ff83e12462122c3108d5d190a120400b826e837b378c00681bd0383123470541bd8022313452f8d0d013e36e401f83e50fbe1d2409f8c85037a38542a08583019e133444441bd8022313452f8d0d013e36e401f84f709f2163421280cf002a00940dd8170827f00446268db9007e071ca1d40618096464a02fd43b273648ea008cdf51b7200342488c850086123470583e50faa202c8d384851bfe04f402f80111bc6128c21e84770a261032008cdb9001a12446428043091a382c1f2805f0fae200c3ea880b0fbe0704030817b090a37fc09e83d517b613b452f8d0d049a04fc0de850d07e60fbc23b8011094e028c3b78237046611820dec13f1b7213dc2158e150a82297c6868583049a1bfc37685ff001a12146ff806109223214021848d1c160f9402f84970fb620943ea81c102f604f41ea863117b613b427c82ed0ef2185c1fa83f909a62e9c11581bd14ba1dba1fcc4ed09ee13e427d883710d2199c5e3845717550fd627b84f9088210fa09fcdb909ee10ac70a854114be34342c1824d0dfe1bb42ff800d090a37fc0308491190a010c2468e0b07ca017c24b87d710061f6c41287d5101604f41ea8bdb09da13e41fa82ed0ef2185c1fc84fb027e21e421fc5e117510fe627684f709a22f0434e85e110f10fd624b850d0aba0fbc23b84a510f213ec2f7845e80bf1f7c3ea81c100c205ec006848d1c1612146ff84f91ba64a64674824b07ea128c1768de30cae017c40c849e87eb13e46e9929919d2092c3ed88250faa202c8d387df038201840bd8db9001a12446428043091a382c2428dff027a0f545ed84ed08ee144c30b8613093e206440b805f1bc610342098a5d087e02a441d876f09f608ac269405f89f24a64674824b038201840bd8db9001a12446428043090a37fc09e83d517b613b452f8d0d0806017c608818700b61dbc053801085db0184006848d1c1612146ff8db907aa128c2348de314be10ac6868e150b0615043bc40619b7200342488c850086123470584851bfe04f41ea863103822f6c37f86ed09da13dc27c82ed1bc6297c21580b31a1a38542128df50bfe48ec29085190a522edc3ea87df094e12943f0880b08ea1434309861b1aba01846e99299246a33a400f806f00be30440c381850ede21cc32383090cd64d6c0b28aba80c313b41fd83f500ca018422083f917762ee42f7864d8cce11ae436883887f308dc3b7813e85db36e40068491190a) (ReplayFast.packedGroup 6 0x211a536c4f917711e5e3cb8c4707b60fd45f380370bc251dc1f4481989f234a494c8cd28f2f1e5c24284408f2f13dc1f09231062a14423bbc39d0da1178627c85e08a1f04f409d850f188e18b4288469b806e207a258c4f919110fd61fa84b1195614f43998d9c89630fd42584699860a0dbc16c450f89ee04d409e8481188d0fd627c929919c60fd42fb8cd287eb13e494c8cdd07ea17fc29d804307d61f5c39580a30ae90fd61fa815b15290fd620184b11956337c22083f50a46143c2588cab063e1102287c5ff062a14445d58335012112c666f83f50a2e0a2c96c43f587ea14442588baa87eb2eaca728cdf051a4bfc1fa850f1956129c2f7c3170881143e18983f581461bfc112843f195614f469486d71b9a1ddc52f89751baa3724421884d23bd028e2a9855b0ab2028c5f394e507ea10fc3cb85070e6617ba258d4e519890fd62ad855901462f9c2a98cdf09621e5c14592d9094e146c220831d062e2eac1fa851089630c4c2888cad1755129e145942888eb007c18343f58dfe089466f8d87066a0c1c182801f06de1b5c14340a38ab2156c051844107ea0fe421f85ff10221e5c0268315063614440a5817103da30946c343f58ab2156c05184410bde00e45eb85570a0e1434276831707d61f543ef880b0eae1cfc28894e3188e0fd409e847502d611dc0cd869a87eb156c2ac80a308820c5c28894e3188e17bc01c850707d61f54405850d02be11dc0c385590ab617bc051844102be143c5eb818509da155c28680390a0e0fac3ea880b062e1444a718c4708ea127c40c876f102a1f5c3958555094e12c425983f50d3220e421386651aba17a42bd451189f231da287c0390a0e0fac3ea850f0a22015c39280e5291d028e2ac855b0bde00e45eb85570a0e1434287851109da13e42488a6d091a12141f583f5188e1f5409e880b08ea11dc25184a70d32297c5ec8187030a127c40c876f00ae1c940518c1097b3156c2ac8485188e12341fa850d092229b409e85ef0072141c1f587d5101611dc25384750fbe1cfc3ab8bd70aae13b40b5869b8112021c116805900ae1a6c24f4bd789f22f6494c8bd6998b337c656c28d00da5292644cd872532336a642c7d9109a168263bcd5525323352623c4f919ca4a646e74bffa46a01540434be789f22ffc94c8be6984b013427c929918f6336a5d5c4f91ade4a6466c47778eee2a54220843f175610fc2208c25191d2eae27c9299175632aa612c31519a92eae18a8d54902313e4a63477787f2003427c88110ab61564a63800d1022156c54a855908821ddc2ff814b009a2eac63d86f5043a0dfc984833518492eae006855b0ab211042c78bab01620adc1b78c258636336a408c00d0eee14f42ff814b29c62a541fc86ff044a309462c8e07009a10ac6f48c4702e207b40f78e0f0946204416d93cc9023538c70383db04921bd410e8d1106fe161c184860b0ef21dd43bd881104b6001423b4c47809a052c37a821d066a2eac9848c7b06fd309661285ff066a1bb4623804d2612052c1a9918902e12eae19a80910a522eac9e64c538f0a1ce2612c77718a617fc0a58c47001a0fe463b8c250296538c37a821d009a10ac0b881ed06fe0c24305831b1b1a0f6c29e82491b1236142c3804523393096612804d02e207b418d8cf898ef0fe49e6887c8eef17fc54a843f07f2003437f8225183e333c3cb87770b1e4f3416d8bab81620adc1b7804d0296095c3768215066a02441e8852f005e09cc1a7479789f22eaa3bbc42b196232442c3824d0a72538c65e860f07b601340a587770f2e31dc63dc1ed02e131de648842b19621bd410e837f26120cd46478c9718cf093415e813298bf02c415a4c538dfe089416d4c4787f221f254ac4910bfd25d629e931a91df13dc27c80b3084917fe21f8c5d001a5304638443f952a013c1338c19191a3064623800d0a7229b454a843f0dfe1bb4214842d18ee31c464485ff18f60f642c085eb18a613e4125897518be10f44774c53995a1dd2623c4f70c1e184463e8c9f18d13066247843e952b10fc1fc848f18311576126853728c510fe37a86ed0aba2a54a6d8a950aba0fe421f8c53188e321402886ed042a099c66283d118cd321637f86f5044a08740f6925324aa46ac16d83ab0752146428d834d24ba024401292fc98a73214623cc4718a61a7c9a28c58990b0144376821504ce34043768215190934061e78c67198b387c70786a51b2d32160f68c7f87a60eaa633cc7f0d3e1a8c6298c671b2931fe6238e0d0d42363c633c1ed075510fe54a855d07f210fa626c18b185b4b0c1e0443f8dfe1bb4300800d087e34645b785ed1afd10fe028826723564d0c29a85190a3610fc6168e0d189a34da616cc2d18ce3522616cc2d044a1bfc16d8c67185635046928cd31a66035c1ea855b0c1e0ad493a8cee98cf13dc27c8b6518ce10940598c4d18a5319e6268de50946380a54acc7f0aba322454a8c8d0d3e1bd437686cd1912003437f86ed18ce1804626c5ed16dd2f265e48ace985b13dc6428a90952b0fe45108c1890fb30b461c455d87f2157234ec6070b7515762ae943f18711576a1f8c2c87f300341fc8a5f189a1a7443e855d152a530c648455d807e157254aca95298632e254ac00d0aba03143ef874928d2045c54a4c6388b22d4a43ecc6318f631c429d803f07d6)) (q (ReplayFast.packedGroup 6 0x8640974dd18aea156c1f5901e9b9f095c12a8dcd874637261d581ab0701369e29d886e9b3b17b45714d99813e364e2c182a49b1f15141f54d6f883603ec2274d5d8ca20cc26aac0b1015a1b5a694c5032726111268cc1ad0981342637c86f30c5e4a32680c217041e07da675c073044d339e13b834899cb0b7c1df92210c29338e11f80f3044d33862ad826a99bf337c189831f21c1337e7b683151e7d336e66d831506263d9a66dcf3d063e436a66cccd921d60c7c7a04cd9862a0c4c7ba4cd58c4e0c22669c4f901ee089a668c235031533162658500995b208c4064c89a87e180a63dc5d10a6531de17180e708ba464491f4c4781d2116c2e18444988b02c415b4c218dd61bcc3664c1b84820f3a608c5c32999301e11881d083a708c40e94bff85ca27aa5f9c0e914ba1d040654be78e264fb25ecc8350fa248125ebcde914be3442538c28925ed29b6389823726ce4ffa3b3c31f062e3262259c13d1835129e0f6876687eb2a541fa84b31b7e152c2538ca70632361436383131aa6206631186468bdf0fb49b544b387ea36ac54a83f5094e329c0b580411b31129e1fa824f17ae35b224bc36f068d0fd6a6083f502d614ec1278497183e30c421f84a70512010c5ef83eb0faa1f7c3eb87e10e7e1cac5364497903205ac1278497193a12cc2538bf28967028c29d83f900760fac3eb872b0aee15d438887df0e7e1f5440591a70fc204f4318805d2952369c1fd948f0b864fb4074848d10e235e43fe85ef0885125e0b580a30a760fe401d83eb0fae1cac2bb85750e221f7c39f87d510161f8440c813d07ea18c412784ed17b22f545388be500ba52a4a3e83fb291e170c0c28187092e4fb4074886910e61dbc41b84b30c2e11da538c15b042a087427c828d091a32e465f81f7038e29c422b8a7697b3093c5ebc54f051209825d5c46b27d929b605185770aea1c440ad8631042a087402e947d1b4e0fec0c393ed10e2123441881f70a0a059453b481987ea05ac29d84850c62093c0518c4507f200ec1f587d50fbe1f5c3f0873f0f061cac2bb85750e222f1c65e84a7180e0174a3e83fb10234ffc3cbd3ed0eaf204c43443f582d60fd454a80430a760fac3eb872b090a093c05187570f2e301c2538cbd12ea37b23cbc53b07d61f5c39587df0e7e1f543f08da71bd91d5e2428d3287eb2a543ab83f5008614ec1f587d70e561f6c41287df0f06028c2ba85dd103210ac2a587970a1e188c32386950d8a096c40848198a76010c1f587df0f06096c6644811996232fc28884a309a91e5e2a592510d8e14a42dd475787ea093c0278757287e35fa3abc54f0f2d0fd612783f50eae153c02787978512098a3abc4910bfe010c29d83eb0fae1cac05185750a7617b43998c968bc31c4c9fc4511997e0724650450f8a1e326418c8d4e8a1f0c4c1878ca087eb14ec05184910bfe010c1f587d70e5615d42f68d18849f093c2ff83f9184210fc647804d092233b418a831b19aa336c0a58c7a849f093c675816b19ba0fd429d83eb0faa143c673851119ca1234676860f0bc233848d386ff044a10b46108ce3063a028421e8cdb082215f42c38cd10eae0b6c159475786de0c5c66a424f8a2233940b58cdd07ea14ec1f587d50a1e339c2468ced0c1e178467083d7014616042ae877919a2093c66a84e509ce0c7466d869986de0ea22f0c16b07ae028c52f842719a21574675450f8a22056c263849502d633741fa853b07d61f5440591a70a22339428785e119c2128c23b8513081a10f467145e18a22339466e83f50a760fac3ea91a710161f7c3a485e10fb2213421588ef19c633ac2be85190a5217ac2d086950c8d17862878c21038e17bc2f08ce08bdf128ca588e108bc3297ca1d8cd08a2313dc1f0923119aa121418b8cec8a1f13dc09e813b19ca327c66a4441804a005c07043f58086011421f8c8e87d301b41468335294a148c34c416b82d614ec2f0416b82d6311c242816b188e13e45eb92990f2e2ea421f8c110906339a0b5c797175210fc0b585110bde12343cb8ba90a9e17841ea83f517ce0fa43ea80a302d61444127861b0ef215f427c8bd725321f7c3a48757101610fc01a84f719ce2f6409f8ce1084a23bc0b2809b1022338c08980c882d713e45eb92990bc20f541fa8be707d21f6c41287df0e921e5c5d4816b0a9e188c220848d19ce191c34a8ce309aa128c6708a5f19a2494c91c88108963297c37a86ed043a13dc27c86d306fe16341848025084911061fa8be70f2e2ea421f85e107aa0fa43ef875709f22f5c94c854f0fae1cac01a80a302ca2f64673844109620714408842d14da476440c44418f2e2ea4364925682d7119c3cb8ba9087e056c22084950f2e2ea41fa8be7087e05ac5eb84f9253217841ea83e90fbe1d2401a81650a1e31dc536450fa87e109c4088ce11032028408880c882d72f5c2f083d507ea2f9c1f487df0e7e1d5c3cb8ba9087e143c01a816b063a06ec5d584b118ee29b42a692f70d960eac8c9834d002e53845ff4c7789f22f5c94c85e107aa0fd45f383e90fae1cac05191d919a52f5e2f083d507ea2f9c1f487d70e561e5c5d480a319be2eac1448bd6984b0a2419a8354982311040ad84f7098e12541f09231062e14425ecc50f02d6071c929881097af4bdc53691d91a512ea627c8ba8977300dc29e91d928ea) (q (ReplayFast.packedGroup 6 0x156c8ec54d3968a534617289eea99b2c4c53e868182ca504a2c2c8ed13dd14562c286810a29030e1de838313de29245958b51018605e427a839f07362a3ca018b388187030c5b854c9878e0a3ca63c5190a2e52ce90c85db01ee04c2a58c1ed02e252be01280e0a92f50bc07a812906a6083c11f94df069551f637986eb168a51de31d917528cf13943664eff9dfe1a8298cc3a30756034c0f393e1231e0d4a77fceff0512519a819d15920664c6474e530782ca08ac9835475a8ea0b8c17089e2a8eb2c3c17289dca8cf17dc98d5175968e3f0e17289f09dff495412f804b06b20f1c7e1854f24aa097c009804b06b20f1c00b80150a36146437986eb0df207fc77f8ae70d9a0e7c1cd82b7061245d498f821f28b70d2c1aa51758e021bcc37f86eb0df20b4c16c833b22ea137c0dc4eff95ca273431d8eff02223a72a01c16502193f0e28c85170bb62b4c17189cd1cff03dc0944d6ba2b240cc77f8e9d02223f82350cd6b1f8639fc3508fc094ab2954282522184e20d22865c6450d9d1a8637586f30a9e1b3c8658b6f16da1a842a79402a197153c37583cd0a3a1bcc87a922115ce2d1c17082e51676445c58d89f107220c741888a911e96432c9ef814b059e0aac0458298a443153c87a86a18d42445a73fc6eb1cfe153c7e6922128b62d0c94e8a8d072e19145b7545b8a9e3f3437986eb07262dbc3698391267b13ac54652219cfe153c2f98fe68f13146428b8701272e04a466980f50bb51d163a287889cff39fc2a840d18ca219b2066c0d1000603328b0c459169d417e4e682e515b139fe37986eb0d9e39fc147905f244217cc2f891610d420c44a2d83d1069a2dc45258b6b04522cb40bc933d1ab9518e71f8504a8b72d1c17082e50722516c4f893f1152145862f99160a0bf450482f93bfa77e2dba73fce7f15c6417e2f9912e9f8735ac82f8fc32229417e2a78ff29f8735ac89f8fc320be3fca2fcc5f90cda21b442c542f81ea0b5282fc6f30dd61b3c8b3828f1d320974144851b0e021bcc37f922120be2ceca1782e105ca516ca3182d1072627c41c8831d06222a447b990e9035608fc0488337044d518e1bf821905a9516e1c98b1aa0bf1bac1e8929d0486417c2d58efb022227c41cb89b6a0bf0844106902f0de60b5482f837f057a2c341c68b1aa85f2d1c31d8b449f8735ac7e1913ea46320bc42d85f89f871bcc37586cf1cfd35ae6b58fc30bda1bac1e68b43285e153c7d9839324622dbaa28c39316dd511616f8b16a85f17b437586f30d9e2dbc5b694030d4248847e254038c7643e27e1cd6b28063f0aa06c5f71fd1500e87b940124412ceea018393070a2ceaa01cb2f071a2d1aa00c5f722194fc607a93db847e04c2932c51b0a32145c3799265066a0c1c00f81af050e0b3c1bf5323a6462cda9cfca7d05c22a0a9cbc20d043204a2991c38b070a4c8c5464fe18072016ca558fcf98a60212741c23f03e939fe3758ae707260e5c56c929d14dd35ae7f093971f9e39fc7e785f726ce17dc28c85351f8e35ac726828d012e3dfc4f6901b022e0aec15e8eb118be3e1a6b5cda70fae1f64395884d1ad6142ca214e7f8de61bac2a786cf051e0a242fb853524422dbc9ed8e7f277e448a73fc5f726324e7c741848f1cfd4f6e80e93bf8c762db280dc55b277d3f3e2fb901b26ce3f3a80dc535051e488480d5397a72e3f829dfc575107e21143c287dd000e0faa9cfc12d1c4e4e6608b89ec9cff38ec73e8e83008610a473f53978bee2b8a9cac7852955406e890901b26323a1a9c9c03f26d752cc1f553678de61bac6ff92eea4431bcc375854f0d9e488298cc55b26314d3e2ad8574a4eb146428b9274a67737fc573532f80a2097a948c23f025139fea5d8e7ea05b133c570501595ce29bc1ca8ad888eb0cd423a94a49d073a2434f8e829fc34a4437986eb1bfe3f84816931b0bda4054977c6eb24432dbc9108393072e2d0c8c48a8ca05b0a34144812d1c9e3fa4a228eb69fc3405429a923125de4c6c2f68b6f0d421a948168f811fca156c2148fe10b02519ca2152a390d219a2816c54f051e453c8168e971b4e156c951522196de2cdc910838926474a745a1531b8a6a40ac7f4855b051e453474a931980724bf66d38c3f80b61f543ef87d70f0a1cfc3958c3ea5df0a341448fe91c9e17b45b786a51fca10a47e98fe11b4e16043ec884d2885405629a8fc922620a24147911b202a3a042ad92d590de4a8e9ca8e48a5232b8c2f691311fd2153c8b1825f00a20c747b55275859e0a0c00e82b4a4cb1bcc1bd837d059e490605c82b4a4730b3c15952318de61bac6ff5221951a500c5b751e18a36145c19a94a5003e0c2a8efc0dd25224a7456c51d98a764e5a8cec4f3277d464611b92a2a1b71bcc9ed4765846e1d925c4c0fd17112236297888c99cb08e46724ba78a7e2e9a6b5c5371ad53d9e01994ae9e7b14dca284e498a6e47625c8c4c91721386e22c939e9c2b08c4a0048818d2622021b4c38d06d12216a138884998b08c46624c77847631da708c03d04b5383e29d92a09c1b00fc1f54e0b8766516a701c4e7264537fe27292d49bf71c4c8d94df58e420f4a673c18119cd37b62e684529bcb0114a4b4de3871e50326eac231267533a626f92ee87cf0f541f34133849a04ca3e9c71b0fa530660ad8c18849f093c6744dd3841a) (ReplayFast.packedGroup 6 0x226c08c822b136e0e7c4f8489ba7d6062a2bfc18502ca15fc08889df136e226c6ae457f82b63bf474e863b062e0c146ae839b1659057e28d85bd296252947a0815f0a32317c2f885f30a9e3bfc438886910621d843d785050afe0b8c4ef8179236635740c582bd062e41822bfc57f13b9057e7a085bd057617640af4f418232061c11589df1e8226dc44dc2f3073227820afc3bd0be217cc77f887110621d843fe85050afe227c44d89df05ce27940bc91b30f42062c02d8785006a057c1358a5d0ac611122bfceff10e21d84434807f01022c9c3d7854f0a3214d41d8865102f246cc0c58d5d0496057c18b82f30f1a38641ea83eb106e1f542bf91a30e4a0a8c04d906101c20e6415b4eff8cda193c3288b229dab1a846b582ef0f120a3c2f98e930d420bbc3c4828f05121be477f9195147a0b8476a8a36a32b3bfc350854f1ad60bbc3c48289051e09742f885f307061be48ca82e1046a0f043e7876b2632525c7218b14a6330e0c28e85190a2e1bcc37f86eb0182539c2ed80f726321b3426381f3204a29f28cac12d07061bcc37580c101ba0eac54186cd0456059426381d5243a20ac2818b409dff1a842a78d6b05de1e2412e8eff0be639041c19195046a0b9472189eaa32b278c088919528fa3bf28cad4b11ed2059454181f3167e2d0424a846714d9416e10881e70b560b5277fc789051e0a24a6986f9168a0b8458c8ed5a9ce525a747c1651ce34a942824e41947a0b944d347898a9e146c997825f002e012c74783c715ca1e2474d8e410c760c5c5738e711d570e6c1844789a4aa097c0258789002e153c28d8eab134e146c2a7925504be005c75586f30dd63b5431d933a9dab153c29a878d1dfa3dd40b280cd27360f8a755c1111dfa3a7431d830907362b9a74ecefd1d560c5c76a4e8f84be012c00b801324aa1be482f834f272e1e24107823f07423a741a591cb285e24e656c82e115a50bbe6b586a1070617b41778ae3148e153c2f686eb16da24e43798e8f16860f4ca6f8b67045209044f68713151a05948c88191022e1d6c90e8dff03aa133c5b74e8f8dd617b43798715046a0f043e5875d1d1e27b482d80971cf53a3e2f68715046a0f043e587b30eba1be416f8b171c62063c0b9817906922ca2718c26904e24fda49cc5ed1c62291a49ac715075a17b449a89390b7a0b7c11c8b170782176413887cf0f8e2d3c59487fd09ea19448ca88369c631bac7188b4307a6537c5b38229048227b43898a8d023604440b28505105a20ac3ae921d1caf062c10281cc9c631bcc3758715046a0f043e587cf10da20c4718863b16de1b34263850116cd38c69f68b5885df35ac2f6854f0d4214d437986eb1b3a0a24147825d1d1e0ef41e3834d16da38c4082878905de1ea44238eff205e4d3c72b4eff8bda0ef417787a70fba1bcc375902f0bda14646d38efe9c6317b45238b290ca2153c37986eb13da5384a7694ef022e40bc71854ef8bda4fa45b354ed9652291c28d90e9296252947228e7302ca0bcc5468399166d53862f694e0a80713bca0154e193da291c08d8233267b43a499e871316cd4cf6334887110625382747cd6b0bda3a3c52351958afe03a42f6811b088a1564724883f10861de442686730b453a3e6b585ed0d42153c6ce828f168609741448e8f222b04b41c18b4316da1c5411a83c10f9e1dac28e85190a2e1bcc37f86eb0182539c2ed80f726321b3426381f3151a40960b281d49d1f0e0c2f68d9d051e2db438a823507821f3c3fe87cb10da0a2429a85bd13da0b7c58b85d9169e4094747505b8c7606445b78165267a1b32747c54f0a6a43a472b901b1d1d409607485ed126a24e408d807f088611142c085591c9220fc3f0877907f618d49f64effa04a156c02d82eb05760af462f905a9ad71a846b591151dfe153c8b38b6d21d31bcc375902f8c7637fc5b74effa1d2041477f828f1d320a24817805b232a14d4a4754e78a321be4a0054af8e021bfc0f68608a1d33bfc1478e99051240bc02d825d0a9e465428d853521d23bec93ac111291d43a68b39275069a52c47b994a5062e43a2a52c305060e0e64a5754778b0a17640615275a2ce1bcc375947729a53bfe12f925500963bec74c8111139a1e2412183589d3b145c3799275294a0e026b5ceff1ad63a7288cc165148d3a762a78b6d0de61bac74e91189ad73bfc3508ae3051e35aca73812c8f131e24a75c21f0251539e3508eff1ad6145c571828f0a32539c1e394b2a9d303dc2ed54e781821a8477f8d6b0a2e153c571825d051e0a241c1851d0a321bcc37f86eb0df22d0c5b687152802176c07b931902621b3411481e7098e0f045468a470f9e05943b581d4a80303d4a178131188a0dbc10794dca67f424498dd2090fa5390e38d933f0fa535ae5b694011686390c6b55033822e046c7174d6b8a9e2b8c523834d165205e41d889ed051e0a2429a86f30dd635ac2ec9033162e18ec33280e716de1b341cf839b098e2a3459b8b670332222a6b5c54f0a32145c37986eb0bb60aec6b58e9d8c76519c5b74e438a9e2b8ca008b43148e2db44f6825d051e4c6ca58811b1d3a390c31d816516de0e7c546540196da27b4571828f05120e0c29a82df04721c541e087cf10625004a70c50516cd4c6e57182892635500608d8e8d2036395277fceff2801537e12183d2a9b7))))) (q (q (q (ReplayFast.packedGroup 6 0x36413d8ad515ca3bfc51541959272176456d8ae108ae2b6411e871911ee030412485350b7a2b9c06e8a6f202a133c6ea81d51056010490e825b1c2a1dec1038195032e34a439283f115b90d3e57081bf069e046406e86eb0de637fc96b52d38de61bac26392d2a5af030453786eb04860f441c183bd15c6041428e85190a6a145c38086f907522b9c96b85db01ee035406d813126ea4bfc669837128b54b5e11882bb0bb20b9c56d87a308ae1df40ea875f8082096a1a7cae3037e2b6449c87190bb22b6c3af8383069e0eac537822f07821f3c4188ae123bf191496b434f81ea147411f80d301b209ec1a7475f95c62b6438c91df14de08bc1c883c10f9e20c45708ad914de08bc49c85d915b61c6437986eb08ae1d7c28184c70da54b5e22b85031baa131c6108ae6a3cf19d441c51df8dd6477a13dc7010dfe463c9f08227263e069c13d802e8ebf29bc56c8ae7202a4c6c6ea41bf823252d48f34191845a0ec40bc81890eb21d7c3ae87af0e6a1d3c4168333023e1b6c0df8502831b0644100818ca3cf2b8ca708a6f23ce2b4c2ec85bd15b652cc5708645139a03a43188ae71baa4b8c4148adf0fee136496b53b1845a133c6ea81d5105a20ac088875d243a4ec2a74c20503a10da61cb83691baa2b5c416837d0f5a0bc419154e1a3ce2b4c82f8ae30bb22b6c9228ae70dd6462456b8677139a4a741c185bd14562b84119870b0c62386c97d8407098e10daa5ac119296a2b8a43dc87b0d5152d68f38ad3296a417ca708a2b139a2b943888a6f045a18c40b2948315b95386318839f0732076c0f98ae715ae19dc38585d915b627341c194e0a9cf1ecc6ae41d5899e375490f81d4a9c328ac57082330de616f470d92fb080e13242618adea96b417c37583d1253a083c10894b520be1bac94e94d795c629bc51594c982ca067aa5ac7010dfe45a4026802502e152ce4e6845b15b52b4e5698ae2a0bf417c57154b1a53248a416a44978a32145c37c806d059e48e424b8286a92b07cc1d5505b8e021bfc0d2804720b648ac2ec851d0a321bcc16a80b10b56525401781f3084a055426054a58e2a3e9a4e9c9d713a6525e22b89d4a62b461488685ed22154a061e387010dfe4a0404c81a524553f7e28c8517248e53a40974fa7846a4c52785cfdf1e160c5c7d350e9815e43a2a4ac76903e610baa3ecc45073216aaa3bc28f23dd508e26f86cca81b06dc1c0522d80f20a0a044d22d01113d0603a8f408f571eac3d84e519c6639429fbd299080935ae38a82351ad52e565ca8459173546561e08c4f0cd91e2631d94b50a091cb657f8b0504761c4c282882d10da1bcc3758dff15f22c1c31d93ec834b08643c482d480ff18ec38480e909ea08cc334887110d21d843fe820b284a20dc0c5818f088604e4054867502ca059c03f81a50e5944560db81ad07513dce1b883089dff08dc32881790e2614144168e318eba1ecc4368d5d03160c5c3344c278e720212350c5ed2299067e0cf85f70be63dca0cfcf6b0bda3da208cc6a107061bac08c8eff033e44545718097052627b45238233184e2d0c1e98b6704822a345b687130aa22d6431881652905309e11982df162e2db438a8c271c61445614d8ae2833f3bfc08c86a1033e01f488a9195069a291c5948b6d267b05e499d93ef16cd4cee32887590ec21ebc438833105e62cdc1cd8b6f26331c2431d8668a32b0a341c186f916862db438a809713da291c11c83c10f961d743d6835300fa063c2a881730c620d2c17883209f5f19440bc920c9f0b01b4035834a833f3bfc08c86a1033e46526c9ceb70222393a0cfc3c7077a2b8c1a68295148e2ca45b6826927ea1edca63819e97c71c4c11b8504833f2ca40bc83b10a36145c38086ff13da08cc0cf8b17050e039c009801d00ea01c4113819321d2082c60e811117c5067e59483b10de60aec2ec82d3059e0ba45a7857f0f4213d407491a30416064c1c08b3705e6067c7d78d931f0947e600994d6a32b1a8408c8eff222a0a54672c26916860e0c28c85170de616f41a9917b04e2176c58b8ce513da03dc096813118be083411f83810741445677f8ae29ef70c5c7bd50e983b60382830c04d296140c63c8826a8fd31e2c3f491f8a05f09aca4a82e69e830cec1424ad3939a0b8c5694eff82323bf2721c23d1c853bf677f85f31df93bfea068ff29dfb17b47f34ed5934e0b8c51b4e9d96160b8c4ef4e9b947a0b8451b486b90d62d126b5d3f5184f508c1e0486b85c22c623c6c11b291d1e261ba80b9263d0bbe1ba82b682331a84375854f05de04643c4878d07a62db41208a47151a059488b8f4b0c76123c6108b6e8f1b153c28c8517078e2db4571828f069a52cc3c68a4713da08cc594865126791e2608c82ef0a9e1bcc375878916da40bc88b478982321a84177854f15c60a24147825d0f12291a3c6c78d13d91e265b68b43222a27b43c4878d823643a474d478987062d9c0afc2351c85046608c8d6b05de057a2f8c58329b1057e2f9910a823335ac17786a11daa057c08c457f8e021bfc183830506e2053c113415fa9921e2208cc789051e04642f98e9282330f1c3c4834d28ee0a2408c86f30dd6057c31d8dff1495057e2a785350f1a40c401c8c2682330f1c3c4834d28ee09742f8854f0a36057c1c18eff10e221a443587610f5e1eac2bf83250c76) (ReplayFast.packedGroup 6 0x111410480ed01d62b9447988f727ce33440b1815d0e77021439d8728a09b397456c50338e263bea812c1792043059454d4f0b8c9e127a77dc23727f53bd638b85049d7f1c5c27e4ebd99b23c3a66dccdb1e152a6e1158a9b03153aee13883529cbb301c003854d1cb70a541388353053539562dc8b6e9c670e4453f4e23968228f411b8e229c5f0e447214e23947a2d0458f8b3d168a1c5c22b93fa980f24e46038e11a8ea27b46e8d4451685301e28c85170bb6001c2a6829501ee04c411f8c07148e2d9c5468b590d022db2603c6e5080a0ffc143886b1b3228f41708c069b33366417094cc9b332a0c3408b3e99cb28f451b82e1148d30b60d282268f5346b40c14195809a52ba08cc0db231d016638b92310a09001e6168a470a3e001c0ca8097185a046412c8295053601641de8353077a025c5b385190a2e1bcc37582710f5233942ed933f01ee131c09886d3047e2dbc2678a8c80b3147c0038195012e30b45b6811904b20a6c3758b4300b2090c1a683d1267a2ca2616c51f1cb9301e1388a36908f141441688290f661fdc222884716a1016628f811904b2001c0ca809705360a5408285190a6a145c379803704b61e043bf873d0f4a0214173805500ae016415d83b30bb60a1c07b834d066a04b40988b4118be08a4106823f09de0e045418b2f02ca0664196c32d03152fce11a8165072230b40c64bb982a6089a49ac5f72379214e8dd818e8ff7115c9f447a987061bac93293228dcb2d04197c2e116290a8e01b869b00ba47d2003c1950232001c8ef82590a3a146428b86eb0df227b4151808f012a291c119832f0dca0aec16f85db16861ea414983cd07a60a1c1078241068e10cc21c841b0aa21b2401787f985fa0ea23d4ca4700fa0d345948b6d02f219442a88b6d0c622d9c3d1c7130e9b063c8dd86688dcb2c5c2ec8497980e2d3a197ca4700fa0964375832f0bb22c5c16f80e716861b9414983cd07a62d9c1078241092e2a343a685350e661e8c708877f109a476c82a474d870608cc08f874d0e9e48744178dd516de4b4c81247a38a6a1ccc8a646e5869a16965948b6d1dfe2d9a197c32f0a32145c2ed82bb169e291c11985350b4a0a341678edb0f4641322d2c07d0a6a16f494585a5007a38443c0877d0fba1cac6e845a581d2047c75d874b0ab61fdc2ba8445107e1e14124432f8a6a3bd48af8bc70efa1cac2ba855b221a0a3481542a3823206548ef89ed04b20a5414d82690546176458b82df16860d345238b2916da08cc0bc93f50f6e1d845b38eff0236063a151c5350232065400391df13da096414a82690a32145c2ed8b4f059e09c459482a305760cbc70881110ef61dfc3be91a3109a1cac6cc8e5b0aea168e28585a4865f04640ca800723be14d412c829504d2146428b85db057609c41978b4313da2d3c1678b29054638cc7118ebd0d362ee43bf877d0a16213439585a30af61a548f48934865f0ef482d42a381d20aec2de87a904b61dec3bf877d23461e9439582e920660a8c0888e991caa15d404f850b05490a8e1d884f51d7e3bec09985750af6110c28585570e2a1fe43fd82a30f661b941b0832e908f4fd459047cda9121dea3d4c037007a38ba3d1ce11246e36623c7cb3d05ca2792003c195023214743e68e5d0f1e023c5f9878f13da001c28c8c5f0a2e176c375807d0f460f341e98827080635ba3d1ca47069a2ca45b68179267a1bcc375929d06fe2d9c5468b372646500a003c3bd0a6a1bac15d82e90f421ea43d187330f0a211c429877d04b600040208007101e1694285857504d6415c1679020800f45547b1800720c2408c14683cc8f1f0ef412c85350a2e0a6c14a834d04d21e3c14382bb20b7291c4f68b2916da0ba411993f502f21e8c3db877d0ec2096c01b8041031139768ef81188f1f1c0437f86eb00260074038807501c24a74120878e9cab39741678e54a0970bcc4f0481f8de61bac1ce86d28f9b065408c881f23be2d0c4f682df256a27b458b85d9169e03a411c807d018214d4399880f20962d9c38d8459023e41543a782d10f9a416c9b383c0a0970a34167904aa56b27b416f8b170bb22d3c4f685350e66301c8a651dfa3be17cc2f6928b8a6a1ccc8a551df8a6a1ccc8a685f722a9207e0ca8119103e2d0c4f682df162e17648ef51e987064bba8efc25921974fdc14a4e338a6a203e2c185a51092214c8d18783101e096a603c45916cd207e603881f0a6a17dc74c803704b61e043ee886f22a9301e29a85f30bda3a4c01b825b0f021f74437914a903f14d474a915f006e207c3c087dd10de45325f9c047015e4a2c3b442498ac64ad20e9c1f3184106fe58f82e513bd06560df819503a6090c7ef420782a63dca0e9c195037e046412485bd1272176407a8ae111ee2b8c56c8adb0e2e08f422b8e33070604bc2198439145608fc20384c714de140c414882b0fee4874221820701d6074c603803d02ba2fca719c1bf032a24e407a8e33025e1bcc375823f1bfe4052719c93902322b8c2ec8adb15c2115ca16911a927324e45714e1588ae2b821a7c03d23d251a213dc03d23d203320eac2591c6639141898e72832f44542614195837e046457186eb069e537c49c85d915b62b6438c8ae1047a115c0ca819714de477c41a87d103aa0e0c3e941d58de61bac8654197927203d428e823f01a6)) (q (ReplayFast.packedGroup 6 0x20a438984ef0ba6175c15d80070b7a23d45718adb11f22b9c2998add0c9e509456b8a6d08ce08dc41e882d10da1bcc2de86f917ce02a431882ff0c5d4c862e785d915c24c84991d4b322c14c862e78ae10ba6001c2dd85d915ca2b6c38984e50de61bac2de88f51456273456e88f91c3629b4a0c840708ce1b44218906109293eb64f782df163113f67d689ea89bf040c11343338c761c4c27e420389be130a100c7130ca219a4438886910621ff43d7850504060804222824906654c6e3d78d5c89fb13f4934c82d105621b443186690dba49a297ac0b505691db60b28a8f0d573bfc53f41d18cea066c355876d03a14bbe0bd8fa6a197025c86552d789ce10e2969d3890d594ad64368863237b18ec8de52a7862e2e12952c2b5016a04a2949c37d16694a2e97f92a6a503483c20252658a9e456291bc403053547d627192f4a3d31b743534b11967a0b7c58851df96360b7c5a34fdf946e0b7c51e4fad96820b7c58a4e55a90219a271bc36f056521ee1cd89f0907b1c4c28246af96d617e63848b4d166a2c9c27a857f8cee0bcc0bc8e3689ff4a9427f43698b6a180a1b1d4851399001e00386030b6a001a0cad3890d5d03ae389863b0afd030e04b8294800f030c5238007032a03ac1b180c3000e2924388854d134e0b8c51b85d906d228fc51c845b0ca228fc27a859b148a17e42dc8a4a8bf31bac2de863b0afe287494e9189070620f451d457f899e37541cb93fc832b16e437580eb04860f44003854d0a96146c8ef94c71fbe04940ca4363818628aa054c2370e2e141441487f709de273447988f715aa386c0748c47076205e43fd8efb0e6a09240338e71010204e405494a0818715fc00385f901861534569836316da2d9c2d2823713da2ca408d81790ca21e8c31d8e5486c73a742c28e5d1dfe24642fb807d264237ea061c0c316ce15fc2fc85d901862ca48b08eff16d9064603e82948187176406186eb01d606441e88383000e17e42bf859b0b7a2da45938b4d0e22194427a83632312491459a904d16d620f633b942510f50d8e4f582330bb2166c29a8362818703ac3758191000e17e42bf859b0e2e0f441c180c30e5a1fae11b8eff0a0a277c41588630c3229fc8c49245163a2cb431d86770d51186611b8505105648740b28e712322081408881cc8323001c07585f90afe166c29a8229048206441b14515876220f21b1c5bd16d22c9c498892d169a27ac545817782ca03a422d84f50ca205e41d88711031605dc03f87590ae21ebc3fb8735106e357422183630336186428a4209a526140a0c8c717041215fc0c8872d88ba47a20c8c4ef01d6090400385f90afe15343f5829b052601f43968269165627bc5478b5101d205940c847eb81d6090411480070bf215fc1e387eb16562a3c0bc8e8e8fd7153477f89df14fe14140b2882d105646443ae921d00fa04440c58295040a49940e6838b163908262fc80eb0dd608241aa83d28bf315fc07580070a9a146428b86eb0bf2176c569834d079a0a6c1e9821104821fac5b38b6d07061c4c3968403089e27b4546811727f2105c5b0472d80fa15342a587130e591fae2c28e5d0e2201f42a6854b0a6a1cb42fb91010e663f02396d41b232117e600380eb0a9a1764396836904122b8a1b4c34d04e20a4a104c0eb000e15342cd853515ca2b8456d84570b721c5c1208a6f02ca083411486f30b7a14142fc9191105a20a4415807d0eba1fdc90e941303160824102844528621fac3f087830faa21bc7d6871715ce18ec1b44fad84520e0c1e381cd178e3ed2396c5d90afe03ac003854d0a96146c3c98fad13ae2bfc57984590e5945868b089ec9f5b1e4c2ec85bd15ca1c447d68ae115b6115c282882d10521d743fb91f519be056c8c8818b00fa08249ab8404a3eb1bac1e9879307a21c0437f85bd066a0cdc0d2822701c611141f6840500fa4a040c6801702ca0c248c48a6ea3d3115c4f24fad846e08cc4ea4e518e262c122bfc0eb0486394404b94c6832b15fc375824307a23f7c0ca8ebd99be17dc66cccd91d7a3eb47fa4cdf99be3fac78683171f51394637580eb29be001c1aa85b923bd07560ea8e50a3bf1bac12183d10a3e147438086ff298e3f7c0468093024a035406e918f005e4d7c1d4475b8c761c243ad876110c621c48dec6a90dba19a2886cb6d16522a340bc933b20b708ac0b2818aa0af01bc2274fad862e0c7c7d6504d8c762daa72ec9eb05c62c525a7c7e9049124660bc871127d24fbc2fb81638ec221c406840eb81d6058c57140eb82c603ac003854b1686025c4f682df162e025c4f68a4700fa2d9c2ec8b4f08b224645b64c07a3e2063a48ec4cf072a4cfa48cc715046a1bcc375850502be20d41c187d127ca2fcc5b78a8d09d21b420b1c16315ca058c07589390bb22b6c5708a2b00fa115c9f3817b15b917e611b805882ef1c442fc416381d6001c2cd816328ea17643c7817717fe115c72082e500fa534c9f3817b13cd05de72094750bb21e3c03e85bd1682534c4f180e90476117438b891d1232016477a8e1b0ae220a441787f70e9e311c08f80a127ce46440bd817502ee059c9944163812e03ae0758e5d15c503ae8268e5d180e176456d905f01ea03ac570415d842e0d2a076c1791ab903ae22b823d020a16f40988405145608fc1f68a6f1dea20b4414875d0fee) (q (ReplayFast.packedGroup 6 0x21740c48a8f15ca2cac63d839b16720664717d02501824c1263dca8f02ca2da438b838316e21ede267883883131bac0df824307a20e0ca6f885d00ae0d5463d8b1515162c9c115817902ca38bc1cd8b3503320bcc6ae87b70ed61d8470581cd03122d34060807d1cfd38be42e86eb037e537c1aa8c7b151605941158711209a520c5ab4e23809a05c26ccc5890b7531ee0df82431b320b9c37581bf04860f441cd82370e220e0c0b28c7b0c62520c59881991c462c8a63dc6eb037e090c1e883830e22059441c84c70736001c37986cd18f60664711809728262c8a711c919204a01f48e24c7b8b12245448b8533012e159420242e79b321c4463d8b2d12320b9c03e8457026203dc5a94d9994fe246477f807d08ae04c407b8a8498f708dc5ffc7110f4d2c4e27381fc90bb015c42e8b130bba161449c4b1380ae217443589310dc924d61298257068919ae71f866a9263015c2ee8939037e025c6cc47a7872e1e9a42ec1bf0dd6090c161884714de462402b81bf01ba139c42e892d843e04ba42ec7010de61bfc37586f901ba4cac184834b24f20a0c97f807127b5211e37581bf05862b94570816504561c4456e817b282639c403e85f7237d20e61158501105a20ac3ae921d0fd753a40c547a7899e1e8631d878fa4d2140232dc0970535161699681be895b0b8453e42c3869a537a0dfc0571daa16f42c287111cba06fc27782370f1e193c0bd865b1d3a0ec477f83f1107217dc22e882d236603444ee850110e20b0c263820b032612b436dd20b13d1196e02b86eb0bba2b4ca3a8ed50f1e05ec2c2864f1cba08dc388834d07a60f3412083830cb6059436d893503151e3e58982e313cd06fe02b85850e221bac2ee8ad328ea3b540038e5d037e3bfc74e834d07a60f3412083830cb61b6e11b861902ca279c0bd8e70837f115c22e81bf13c919be2ea8c7a8cb729f417189b6837f17542e8932281530b8c4f04057800e02a40df85cf00ae001c0548a470b9e2d9c2e785d922c227b411989371276498c5b68713107a20b45ac865b07e22ca232dc17b107a20b4436875d0f262d0c0af818b063a2f9a25ac397150512768dd8cd080ff08d403f43f190da19bc31893ec85cf05e411b8e8e80ff05941c88c4c80af001c054807f00ae2d045ff81bf8bb2025c09692532195015e02b807f037e176422b8a3e837f001c2eb85d327ea28f40df823d1dea20b438b8a4910da194433486310cde29020dfca3d1c8202a40038a391c8612d41c88a1c80af08dc38b807f0bb20fc49f580570bee115c36d8b3d0f1e2d44590807d01ea0344098887110e608fc41887610fa22a14848818b03921f4a02bc3f127d601fc11b87171ce2015c5a294d3093a390a02bc2371dea20b443683f127d61c5c03f93270bb20aec2de81bf020a015c17387391c861e1432d8efb2956034232dc23726522c8a0dfceff037d12760ad838307260e143b68b71167208fc0d580a485cf1c5c1738b1f1c461e8448c939501a10fc6054827100fe001c24e93ab10ba0b441f880970522494c094449d815209c403f85d30bae176400386f30df20fc407a8097285e127422b8131025a4dd41068c4528024cea24ec2370e2e3bd4416886d093a12d6138809701ea08fc09492530529127611b849d02f639c40b28a83151e390c18e93ec893b2cfc7178a8687e308dc38b85d929a61e3c22b83f105ca390c99489e687e308dc77a882d10da1c5c59f817b14da4fb473884670c6218ec0ad816522ea2a0c1f7c4e909290806929812c82ef095c1f0862d0a6501fe2ec80a927fa1e4c1008a45169a2c9c5ab8b6927d64fec52285bd04661c4432883b1125a24c403f8b6b248a2a2c0b29483031618f43b0817710e217b406842018bb202a49fe8793077a0aec2de84ef0e2e08045ad8a4916a22cac0bd82370762196c282882d105220543d98837093a127c23383f107de12d48179406896b13bc37985bd01d2386c39a8407096a064c2628b6284031c5c2ec80a927fa1e4c1de85d30bae0aec00385bd0fd6041417387a10f4e1e1439e8057147e28e49fa8a41040218c431d866f149620b49228ef50462287202bc23727d64c9c7388035010a015c02e805b108d1fae38b85d901524ff43c987eb288b13bc37985bd147e28e44d38a41076205f4328823b01d2141470d882d1052101c40a88370e6a127425a819308ce506e2628a428fd7176405493fd01521e4c3758eff0e2e08dc9f58e710a0a20b44368b230c9e4fb4336831d0bda1faa3c9c34d0f26500e138885ca7fb4ff45a6845b27f54ff622b845d261e27929fdd30f13d54e4677d939127d14fd645c88bb0a654e2649f89430a654dd649089230a654d9e49789330a6519be32d817d0de61be440a87b30cdd02a62e780a915c54d5e32186d0a6770bfc1be40a9815228ac2ec8ad915c22b6c38c845715ba2b9456c823502be4ca641e882d10da05ec9f6831d1ce14c8631684948153173c0548ae296930954129942e8db708dc38b85f708ae2d448df8b48815302a408283bd0bb20aec5708adb05ce115c3d3873d14562b9456e8237107a20b440a875d0c9e05ec24f93e703160fc401a80848cdf12745c2846705e218ba335c66f0db619aa054cae1264202a2991c8a1113a14ca054c8f511f202a4a0c84e5184102a62e78a2b046e17649918ae5107a) (ReplayFast.packedGroup 6 0x25144a38532839f062402b8007039e13f42ed87130d5e0cc44f689e30b4a277c328931d13e20fc69f2863b28d50cc602b81cf0bb61abc27f84fd046e0d8c0c480070b7a37442e68b1101d2116441e88290fee111419883f106ce0b7c58f433180ae0cc4357cfdf134d176e7d68b4489ff015c0e784fd0312001c27f89ed13c60d4c2d2c5db136e16943e987cb10da4c744f389f10c762f9a2edc713046e1e9c98e89f08b4b0e0c1c2857f13c113fe0e7833106a50fc611b883d105a1c4c485890916164a3477d83f1169d0cc602b84fd031237442e68b1108b2001c27f83310bb60e0c0af891b123e169494691df0b6e21722edc057031237442e68b1108b2001c2bf85db05be390c30cc3851619176e02b81891ba2001c37986eb1236247c94685a523be13a49ab45a580ae06246e882370b9a2c4422c883d105a21b4389863b27da2cfa2bfc5c90de606ac9ef837d04aa0ad417f85a489ff015c0c48dd10e2608dc3d3931d23bd0cc654182df14f9073e0c48057000e1bac37c81cf15ca2c645b6893f128627bc5248b6901ce1734946823b16a2116427f83d3079a083c1208383151e0cc45a883b3068e0bc417f8b3903322d6c0bd87651c161b643e0836a89ff2da437585bd069a2cac198924523122dc459c870d1cfd0cc65248b2b02f22da40c48b6d0b9a2d4422c84ef0476172402b876d151e0ccc59c833107060e6c9d88b7086631bac1e8820d06610cce1c5810c86632a3c5248b690eda2cac0bc86f306fa0dfc8fd82b5017a13145b184cb09fd073e0e789eb148a2b8419886eb07a6090454583cd0706083c0c48b670b9a2d3427a823302ca15fc59381790ca20cca2bfc18916ce17345a684f5000e24bc499928d0df20d1c17f8b35021a05ec5ab433180ae2c541d9818916ce173452286eb0b7a0d34198924523121aba198c34d164e1944522817903122d9c2e68b4d09ea015c58a80e7076608cc545816506620e0c199c10d166a0e6c5b5904d0e123952198ca4502f21bcc37583d1041a0cc43ac818a86631ebc39a833103320bc494941cf839e0cca1b3c71327210cce2bf89a70312291c2e68a3f08b2015c51b80e70b96172437583d3048228741e68383041e0834114871309de001c37985bd0df2386c2828333080e20a4525839b147606641b38a39068e4e940bb867f283515fe37583cd07060f4c120820d04521c4c0c480070bb617242e58619136e4c8c0b2857f107118660c486eb07a608a41068241079a0e0c2ed85cd0e260ccc98e8a9116a6116430c433387061c4c37985bd0d2a06fc54284591c360ccc20384c7032e2a222edc71313da2a3430c87a7022e45845b785e119d22d822bfc4c709961b6a0e7c1cf0dd6462492287130b7a15fc5158a4b14760d3433b86e5147115fe375929d07064624922871309de015c2de85db0c7624641a68c7b1482173459089dd13be27841d9857e964308dc08d8459164205e432887a2948306244f68b2902364cf248cc63b046e015c0038ad30b92172c48c89e1264619dc27392fb099227a40d6920a9233015c56985cd126218ec11b8585907a20b44368be715b9073e0e7858490d708341e845a580524a322c2c7130312291c4d38a2b0b9a0d3451f84592889073e0c481cf151a29bc4db85cd069a2a142c28a7e839f08dc389818902ca1e9c2ed8919069a073c2d2931d2219073e11b8501105a20ac3ae921d031a062c1028179039e04444ef45a58dd60f441068189099621ac2d28b6119d2458248cc16500ae001c37986eb15a60d542e485cd0b9624641c18839098e29049918bff8c8616dc3664a418c3224c622c8ada9233172c2e48165046e001c379934b041a21ac41c8501071620b4415875d243a06340c58205039e04444f0933b264521ae37984c70b6e492a2edc18915ce27c45b7834d0b9a2cb45a9858588b23bfa0dfc7090b09062602b8189037e3a6a28ad215085d06fe0df81890dd616f428a92452312176c1618a451472292c51d87170cee1b969638a408a2b015c0df81890dd6090c1e883830b7a176c1618a45147228dc50e8a4909de1c5c32882310dca292c1cd8a3b0332145452183670a0a22ec45c8457260228fa1b3c2f3105a20a43d987bb06cd1b961188bfe8bb706245154367a83e0af41b3458584621e9a173c2170701062602b82e70bba062429185290bb606fc37292e10b09217637986eb09d24c0a2c2c05705ce24c443542e780ae062429185dd0a52176c0df824325d60b9c37581bf15ca0b0c595824307a20e0c0c48a8f02ca2da438b8e2f1072064c0cd84c724162d8a173c1bf00ae062429185dd0a52176c12192eb0dd606fc12183d105ce0e6c1c180570312148c2ee85290bb61bcc2c2871110ba05e448c8a8b166a08ac0b282f303164e846ae491981ee246403e813090bb2c9c53f81651072131c2658b25108f11ec20b84bc8b0b06fc37582c3108e29ba173c1bf0dd6090c2c2885d0ca205e438882e715164134747c22b02ca395242ec24305ce2c9a2c2c71105862b845378ae7046e1e9a0c4c057031221ac42e8e8f00ae1b9402b85dd1272058c2c2939e82c708dc0bc87111dfe05942fb816303153a3e58582e1163d062637581bf29be21740c4858506a939fe33b92c716b531ee11b85051dfe20b4596886d0c762f9c59141898dd606fc12183d10706)))) (q (q (ReplayFast.packedGroup 6 0x34a63868d289caf0e4c1c889ca914f22c417088a68f2308ac0b28e5684930a943c882489bf717dc6fd4f7383f6123c0fa4bb98e021bfc37c834b044e2ee47b94fdf899e4b4a5dcc7010dfe053c5dc4f6f9ede3fb418990e29f5b1c641e04efb868e0a341a54ed58be645923d1c2370f453a76870830d1fd53a6e7e490cf062a44ca74cc56508013a3e89885ed225d39fe19a82949c631e14a514bc5978a4c345c74e2f9c5e17dc2f68e949c5f3a4c2f98e98970f188c1834b5396a643c2555c0f7089d2a865508b8707162aaa5cdc7130e2a2e6a705c715232901ee079807a9ba31504a464dcf80ea1f4a684c23d046208dc50f4ce98e021bfc3044b4f969e2aa263dd17b052930b601283088043008400e801304ee463c03d4aa5870a0e441c98aa489fb083c27e4bff94a608ac5544bab82f601fa5a9c5f321ed2d3e56382e115252c862a0948e839b08bc1c882c326e607323b1c6f30df214bc3b14aa187220e1455047d38e021bcc37f86eb0fa502be05780ad044d2c6638086ff059e0b4461647a78e021bfc3d392f523a92c46009801502052a6e2c982b48fa749e4143417d82fa1f4a51fc20d270d28ee24684831a11250ea3b8200925b083c49649338a76523a48cc16504561c2431d8056911705cc1a547eb81ee025c098478f8c761c4c3c7476b836e1daa3e9c4cb0336222a3dbc07d031d1eb690f81cc8f4f164c159476b89b2482a2d5c04f0b551d8e317847f005d1b661d5837c8d5f1bcc37586cf085a1b42192c1790ca238c2191c25504a6095c9db42e7850e0a52161c22f07220f020e7c23b08b214120c4c165072208ac1e087cb0f9e1d743b587ea80af05e43288e54800f062400381cf0586015c5238a4514560b9c9968a1c85cf22e445d928d05ce1abc52542e7923a28f202bc2c3039e0624003805716da2b94173932d151d0b9e49f8943251a0b9c3578b7085cf2da448e8b4480af0624003832300ae2d9c49789330649015e0e782c306460b9c02b80dd09d617e62db843880af015c99689388b93188c93b44bd89d612f227fd22304c6012c09644bd8b6e3082173c713046e0c8c1618189000e1bcc37582e7097a172427f83831c6605e42fc86430da2131c280882d0eba1ecc0c5830f1ab917e63db86d889ff1c4c00387d30f9621b42fc86310c8619a432884fe8db313fc946817900fe236a2e4ca8d147e2ca2173c2c30e260c8c0c48057000e12f436c87ad0ec60e0c2e486f30f4e0b9c3dbc39111bd1eb637986eb267e131c3d683a126a11eb63e987cb102a4cfc26387ad05ce0f7c2db842e85cf1c0437986ff0df24a348cf825504ae0b9a3d6c6f30df2190c17f862f08ce11ec9ff8b5509962a1a3b1c391070a2a0236cca8d00fe15fe0bd8b58897b2d0c48d891f064b1abc94643238586073c082818900ae12f45b38ae10b924cb43798b410e2a08d45b58a8b072a0f043e488630f8e1eec3e7876b0f961eb41d5904d02ca0c8c19282f10afe1db459a457f872a19dc0cc93370d5207342a1834e897b073c3b1823f0afe0b0c1a986d91232001c37987b707462cec99f84c7099212f451d825104ae14c4520c64721891ede0c487b71232172411f80570de60e4c99f84c709924f1c9ef8dcf097a28ea51fc17900fd28ee11f86da8aff073c3b1823f0afe1b664a289470db515fe0c481cf05861d8c3db823f00ae001c37986f9123215fc59d933f098e132425e86db047e094c36c457f8b9208fc37981ab0afe0e0c6e7933f098e13249e384bd07020bfc9464919847e246c48f86da90bb0d1c1a2818105051ede11f893712761b6a3b1c2c30e261d8c5a38a9100fe05ec5ae47638e2608dc3b1891d07e2193c54347a785fe1db61bd924106f91d8e38987a715050cb60d982b48587062400382c3148e22e445d928d065a1abe32185f98de61bac357432d8586292c45d88b9148a29240e78243037e1b6c50e42c380ae0b0c58c818916da17345a880ef16d208dc27783b30dd6073c12183d10bf249141cd8a8f167205940cc832d16b517e616186eb039e250c49f8b6904860f441c18b7106621b6c54743318e1a05943db42c38dd6073c12183d10312015c1988b67162a17341d98b4d09ea03bc1618b2702f217e4922839b15162cd4115819905e61b96a7387628bf32c541d986eb0b9a2dac3848b270ca205e42de904d0bf246247478a8a89fb087c098432d82f60cb2161c6eb039e0b0c57083318dd6073c12183d103120cc427e86eb29be0d542e58097250113fe489890f251913f649d893704861b6c88643318dd6073c12183d10312015c00386f9058613f42e485cb278e4a2c27f86d90dd64624922871309de090c198852f0db70374273812d025e374c99581f70092503a198c5cb0b9216f4198928d0c76242c48b8927076619dc3278baa8db3095c1a580dd125913fe27f86f30dd6237c46d928d0b4a0ea432186af8b6e519a2d2c6f30df20bfc173c2e7069513fe2e585c90e2608dc1c186f30dd61e9c0b28839098e132c27f85a5097a2ffc94644bd87c20f7c25e892a8b4b1c4c11b89250b6e520c3188c2089ff0cc45b29115241513f61218937127613f454692451b32037427393dd025e4caca0744fd8dd6090c1e88383162e0ecc389823709de1e9c0b28b6f07362cdc0cc8b5902f6062c54d875901821cd4071812e8663) (ReplayFast.packedGroup 6 0x11962c68ddd090e31d220ac3f70fca201469184f509de17dc08b846480df13d427880ab0b0e1052004c06f0012320c60e84271b4130762a68ca5183a36da641c0091b6e13d42778dbd0bd6117c40488451006212c69194430a163922037c0091b6e0024037800498df200c22f85f71a4501be628806e98c3071c2438c6e80df36c40378dbd0a9a32946d08c1d983a348a62bc3f71b35307627a84f109de17dc22f88011012469c422840d0a1625d2037c4f509de17ac22f8807104a351a004c005190601bc0048c1c881f370c2074c1d990e11e621784171839103e27a84ef08f1002629a84f509e213bc1f187d50fae469c401845f001217dc203840f0006026c0558c570a6a38146988519090e321c97282b7063e3182643c4f109e613bc5da4c5789ea13bc29a854d07c61f5c401845f0bee3252004c54d18a232bc00485f71a55314627884f309de307420b8bb4983b13d427984ef174901be64180050a6a13d4277806f183a00fc70283eb0fae200c22f85eb18ae15342418cba983b001429a8c1d1bce1cbc3ed83e2983b320c0378c1d085a001464184f509de31448e487d71006117c2f58c5789063802628c53509ea13bc1f187d71006117c2f58e01090e321a60ec53509ea13bc60e854d18a217ac6e1845e80df320c12c855100de00242fb842d185101be29a804507d601bc3ea8117234e312c2138d2a989713d42788c56897713d427884bb1bc221bc3ea91a71916103c70980a1085a312a641c0050a6a320c27a84ef07c61f5c401845f0be634ea641ccc3063e320c29a80451c0a121c6fe4cc39c2615346614e0587d64ae46f3c4f109e6183c2384dd789ea13bc2308dc395760f8a656c4f109e6183c6a38cad08e1351e27884ef1a8d358e059802e999b13c4279860f199a48ea6a3c69f09a1333695c8470991713d4278858108190fde27a84f328a500166e180051916010c27a84ef1c3214ec1f587d710060fda62bc0a1081d30560e384d28c3713c4279813d08e500160028dc288f317ac22f43f788be17dc6a342a7829a00ba062c05d07ed01be27a84ef18b62aec2304005800a50b4666400989ea13bc95d400589ea13c427984ef04a201440628c571c3214ec1538c151a8e17dc22f880110061f848d3880b0fae0fac00180050012103c6eb8de707ba01bc059802f029a052c7028d630c3611e2062c03f09ea13bc6a3811708c2200c3eb80c51c310a9e27a84ef054e118440187d71b4e3862153c11b1a8d06768d180a7054e0674392516b8e3e0f32209c58108251b9677a9377093d04e612691e8826f04e409b813b0dc91fae12187ea9f4b45ac1434f3b9f4a0c7c18a8f3a86ef0ddc9d94fa59e120c5c7d2533d8b9e46d43d2d33d05ad1dfe31383048c53007407c82852369189631486250e090ba65e3877f0f4a0ba299ec0f9056d4aee62d845f157720143ec461f8c3e187438248478d16211a3f3c689070119b60b6816f252d185e07792ba8bcb1c6c11e83c50f9621b4327866d0f9e20c4282817b267a193c38d823d09de0eb422b85f70bca2aec1e287cb0f8e1d7440a883719a23c2c9ff8617094a04f402e87e6a67b1c6c11e93e727de17dc9c251a58f961f3c40a88311e16073ca4d91a510654b7e11c92dea677193c33652dfa5be048a99bc2e521ed3c2e0bd8f0a95db1c5c11d845d0a092bae36581f6939f273c57589d705be2bb2998c58d08492ba62b4870493a341fc841869f2109273e4e882e505c2273a4e8cae905c62742996d421005e4a5c03682daa653094c16e5323a87250ea981c4f50766171ca2582caa5f716ec21b52eb8a2e14842dd52d387261c3c99893e4a58f162c2dd52c589d21b52961c6f30dce1802949c4e50da949fe8b7908ca4d30d641a243f587ea0032932c1c703963c92912c3dd244946562a4919497371c445cd52418a9a499291cc593247147d634391f4a45b15b49165231873a4f12237c3db08dd188627a8620a44b159429951d18e2614022d0c5a123a20f8a686c03f1a1a0faa3fdcae115b62b545728a2b0ff62b8a911d26b08610efe0c792c3077d45960369164a43f134441187d89c2b38545715215808601147864b7f82f205ec5bf51e98b0e49fc09945fb8bf643da8efc7172462140a70ace1515b5218656c8e4315c117ee43085faa3af02aca3051d5951a46fe22b8a84a377019c91251b3857a3f828cfc5451fe946562a0853b1fe545d629e85430a9245528b2c567050534268eb85470a92428a208c7ed08212a6e1678a9a97ff111c90a408990de00e4044422f845e34245ff5161847a08d4463510d8a92523287bc719078917ee38c85faa1c71c5c96250cb847a1c6c282920925b5046606a8118865b4a3c1969276a09b083ca75422f9a1208d41178a24a05f152c40c4e7b8eae4c6243cce7b02223b823c4c7130f111f0e389946317cd1ee61d7865105e621e43dc87c31cf33574102836a989f313c98c48539db6044473c47bd80ce09b23d8c17b10a64fb23d5c4cb141d0cce0b2817906651b863d580ec86670bcc0cc833301da1b843de87b0955f0e2c1c68aaea04b18ec8f49318971f0e5c5c7476185360cec14a40d182f246cc068826910e21d8414a4fed8bee17cc8b34dcf86323db252ac23d0a091a9e43186a685031c0437f8dcf05020a1a3dbc7130c9e29523b0c7610f6d)) (q (ReplayFast.packedGroup 6 0xe5c5c54db78dd64b726dad16f1d1d36ce29d83e2998f14ec2ad8cc6854b0af42c18ce100160a926d8c5831e7936b614794289b4307b47114d9f880214842124d9b99a61002698c58f1a61360e10882da9af3151429d91169ac714ec80d4d51807e34ee29d855b26d506f629d8117037934de37486f90c0d34c65db82b3016a0b6a695cd552659349e22c8a589a471c849544d21800e181a603c17b180e3c2a683c5cd1d3133f607a82da99f703dc3024cc389ce0fca281c2310996140a65fc58f188920f611d883c9977001c3004bf9a0e20c4c79a48899112369a5c2cbf91fb11e563ca92608f7f0e34179930d0f7e2e12236c05d07b61f84392846d286127e615e89f8995f202c23b4ca5862a0c6c18f8f389947328c189831921a9328e7ae830d1e85325613882da990f05e4a4380ec901f150c15e85f3101d2a765528aaf1539320e6368c75876e0ed4a234c5384e20d62042c05d0ac6021462993b898df152c8c942a780920a9a630c3b102f21dba62bc65d103b0d641a444b98a06207425c417d8e2605f2628c721079930f618b8f9e98770a3490c4c37991204b2614c72129bd307602d8932981f0e343f94c0b85c6171438b8aed08ba4b02600c18d046a4e123d4c7a9044d03269cd80c897f710c4998843897f3096479d90d906263d925f4d39b01992ef62a4853d22012eee2a0853b0a8a459a5dac53b233d06f60de80cc882310f42084ba584aa4ca224ec71502f6127499d4ba3a51a18024fcd4a104d51f361dc83bb05e62c2a30cc03b038a033a17dc9f91a422e8c17083b707761f34159852907720ac4012830b1aa218646dd926b1b3e0f642be8c0d04961c043778db50c02156ca21853716522cdc17d88489747348430c8dbb174617b46da4ba3876a186438086ef0c022d0a4fcc3bb0f9a0ee458583b7056614a41588025061635441798b0c8f9b18646908cfb13f21f346c183b907762c2c1db8b0d17460bcc6a84ba38dee0edc37783b529160e8c1d084e90d991f361dd83b7161a0ed458786f70dde0e0c1c4835d16363544a4586ce8c3334841db83bb076a1f34a2489f90c322c3a518c025002a05c23e6cd21181a2e8c5fc805b1b0651244fc8cfb285637045758ca3006e28c43e68c6c95d70edc109821b076a530c1d183a1287e2baa5d1d37b1b06328ca158dc128b228c61db83b9261251c24fccc0d057a33ea4a0c235047226b243ac7cb10da20543ae823d0fc61c4c785817b26762f9c9f7853900ba4692423d2651d42072476243f390ea211c65f843f006a0fcc0068df11a6e046c042873f0fbe369c6d9493d807e0f9243acc0b108e32fca3b8d789097092c8dd4847a85a36ca404d39d10dd0fce27c805b00ba0fca208c41118b51f2638788750f964ad43e441958e1a06523e6c09f0f9a1424283903105491f3612d87cd0ef6142c8d182a48f9b1f3412d48079462059453c47f38cee0bcc3f98651100b21a498c48018e4218023f9c7af0f7639e23f1caed24124cda347c20f07a5175e1dd85d70e091a2e9468606836b08c496841b1836a06c2002c4f309de13d40028ba48c73011c6b144c584860f2a211c4171281001626284ef09e625f44bf84f1176a001431c8847082e10bc2a5866f127a108a31cc4f109de13cc5da841709e213bc2798bb507fa1182211c68b0a66108c26144c589e613bc27884d9176912ee0db869306f911e61ef847888f70f7c2a58c1c836306c40174479883214ca230c44d089e1bcc9d1440f836e4c42002c4f509e613bc0028ba48013136c9a04005990e001462884f309de25fc4be8bbd09b627e4980400598a2103c004800509ea13c427984ef12fe2ed45d2897d177618e423c86f30cde11ec23084c50432113a23cc4f309de25f427a8ba509e22ed44bf8c51081e002400291a9089a08641fe8461097611e423d84c30b1614ca25dc40f000a100c2308db70976303a345c68b0d1e14ca302c5cd2351168e07b845288c3100c6078db71bfa00e42a28e04882b1c74302440f800a105420785eb0a7213d4277845f1006202442588450b463924691440f8a72103a20ac005082a14e46de83e30faa202c6f38e01190e120c23c4415882a1184215842d00121f8c6d88da109ea13c42778ba319fa01bc3f987ef104a200c268845f0d2a30f23f1c42b1b4213d427884ef0afa103463787ee88cb013c0704461885610b40028539001213d427884ef07c6375c3ea87db0fae041440588251006379c22f85dd08c2377c26984d103761a542dd92c708ca321c20f831f01c2013c657446189ea13bc002853907c61f5c401845f0bba1f6c41287d5234e0024278840d00de15f45d185bb1a0e1a542684415882a200461b8da118961fbc3f1880308c22fec2018c5690031054002853907c61f543f083f7100220141f187d710061f548d384031801200661d86571b8d1056002853909ea13bc20a83e30faa1f5c3f0880307ee117c2fb8d2709ea13bc002853907c61f5c401845f0bee30a427a84ef0a720f8c3eb880308be17dc6eb811308062fa220ac005084e13c42778c371b6210546cd840317f611844008807101620946f384d318c236b2600c46118963002230c4f509de11825d1c4f509e213cc6228c5f25ca11445d14c1d8b1a14ca230c11308c1201627a84ef0fae200c22f85f71851195e01f86571895) (q (ReplayFast.packedGroup 6 0x44b40e38f56895f095c12a86930701059e38d8166894b03a422c92af039d127637986d088ab1c3428043e180722f721efc6f10da10f7635692b321210b0611a933680130024297851d0a5614949c4416797b229520afc2371ce100260048926805b14ec70785592535006e38f94de8013233447c80090036247c38a8bab0c9e05ec11a8167031e20b40af8385070600b448b871d0d124d420c7c75d10da062c18e866882cf08d438a83e1078231343e587cf02b621b441886690c6212540afc4c709d2424447240859caa1d64188931a805b0f74202801b123e08d438a817b0c9e01f404b874d031e3e9c318875906220c7401687af01da300445182e512a500b600d891f0e2a2eac004869507c200b43de891f046a1c540bd815b19a212743ae87cb078a17dc49d402d864e1c545d58235075a05ec32784f300120f7c0af82c104e200b440893ed29061d343e1887110d221cc0b388e508aa205c41b87d1097e13a478593371312021425784a5204d00b6297851d0a5614949b382350e2a00b2160c715175608d40bd85fb0c620b0427488e111ca0b842f242c1846a0f8424a82c102b60e0c62645fb8e2a4fb43e18873119230ba160c23507c2125436a815b0b3639c446484550bf5057e11a87151326260c016ce71063a057a00dc009248a0b04327817b003600b40b8865b07c21c4c11b8e55031618c43ae8495105a131c8e842c182ca237a004c009128d00a61cc81b48013002448f870f0a5e1474295852511764e2446b83f0801314bc28e852b0a4a00249c488df037e4d9a004c0090052090425f852b0a3a14bc29283d30e0e196c45d9389125608dc26487a080131474014852b077a002425f852f0c8e149448083990fda4e24485892b122e1c2431d84f1181e068c489834d124e4a5432793ed10d21eeca12836d05820b1c8044901897e00a4297851d0c8e14ac29283df07c24e24495863b226e44ac25184e72279017e01f805e80530e4c48f80290a56002415a8383072e0e3446f891727be1b9c8c448f181ea32523dec7bd092912fe26e84be91af193c49348d389ce1252353c6a710552336297851d0a5614949fa48c992920b844c948c59f1a50b483a47ed8cee19d44af44558b8617144b9845512911efe22b85c323bd1ef627384e511e1196e297851d0a5614949b341ff808a1524a37813e82730af409c41b9887a38343f694a6836b06ac1bc40c3a3d60faa011c5630f7900264bd87bf0012247c01181b5004603d40618c3b05b506d600d851d2326196a011c02d003605c40dc80c325ba03d416d924701821154999851d0a5616ec29786470046149414283e107be103c00d919311a624ec0da88d7119207fc4cb93f9131907fe0ff88c491930e5c4a348c587ba0f7c4b989990c7649c20ffc5e1120106d60cf8efd1d7a0c641b7833516a5030e92380f50486006c37f83bb0dd606e41e881b50c120dbc58c82cf0b9e14748c984550186090c37583d1070614746cc80c102e6147400d91930a5e0f7c32388d7085e131c66f9307119a231422b88c8836b090c37583d10706537c2e7851d1b321bfc1ef80f50776149416a81ff018225fc7a082270326235c21784c711a606d44648957204125fe12186eb29be03d44bf41ff81ea0b5437594df03fe0a3447c41b9848600a429583a9056e36dc1e8400992f61efc48f800924860e6c014852b056e4b7437f80f5263e1c7ca6f8243077600b429281b9044e3d044bfc28d026125ee3df88a1847e03d497447bf8f7e228427388de92cf0e647814923994a328a450c91f12ce22823b8c17907621dc49d748a1914208b422a852f0a3a14ac2928923128e13d407488f90f26244c9b384591baa20d44bd8c61117525ee1ef83e103360664495840f122d259e27287be92af05ec4bf47bf9142247c8b392450f7d234e46989970e2e2672469c7110e26264a3dfc455097e23e43c9824107c214bc28e8647092a348c4ab802d060e0f448bb88d31256245c48987bf124d255e28e852b07be07b497d48d3933e259c4bd898f1342234c4ab85c30e220ebc0d184f501d219fc1198faea2cf459c014801b01c1260e4c9899d0f86260a85ec6e707a141ae83590bd062a3e628b3c3df0861445e1798c8690d71c7c1cd886b24ed43568a4942d1fc900261ef83e1001111562ec83dd07be040422a5031842e083c0fc501b8b9a113225fc1ad097d3f5e9b8931726913c0e8bb929c8d7f1afc18d8ca28d7f1afc78883111e051afe187831d1f611ad635f86b50e093eb62a58dfc95772aec2314f5d966a303c59342098462132c10446ad87121ab27a1c0bb08493ceea268fac970b3cec5c248fb920a23ec17088fc9e7b219c1a5458b8a9616ea2c4c5890b161c12709ce1312713ce60bc93ee9d1f23f444c82df11f5137e05784de9b07360c1e84e799f76386687e94c12215384e82f8e05800e33f2700c2cd26be2eda6fed2630a66163c36b4df1a6c608fc113812f01a6463a6f3c5890b1e4b726f0cae115b229bc48e8ae6892f125c4f64ddf8a3251ca6eec37707921c12579caf308b22bfa6ebc45927d1371e8ed91990265370e36484389b8345d48ca8fd70a6e3f526decefd22ea1ccc350cdbd0bee1a826ded14b0be645525c6c41908012e065e68b81179e303c5c64dbb968a53445b6449b82f6063c8f8849a9717) (ReplayFast.packedGroup 6 0x18e60048638922f00245d141b1801206c2345c0090d15244e004932c8cdb0024336490b80124d8a484c00926250466004811880430024010466f801219ba480c00914751b6e00486da91f30024a0c48eb8012503a472c00927b12386004920291bf002493148d780124c02466c009271d2326004928c9187002490d48bf8012463a045c009011500be004802e8a67002429948bd8012024c695812e917730f47c5484fa4e6213c5d348b184ae0944129831f1ef5217612482bb04ae094c293825510b90efe11a83be90bb0d0c42e82170de20e02454c4c117f51c3e38783dc872b08c41ca41b98a8206e235fc3830d7d229e34394228fc708f43f148978e2a2eaa1b6cb1906d90ca6298832885fb06bc17e488d8e362952445c5cf1929080e343820290e7151470645498a922ed242dc23d1281211e0588376902f001463c4811800a36a23f9c00518091fb60028df28f8f00146f747b9800a340a3d3c005196d1dce0028c408ec700146fb4649800a376a2fcc0051bd5138e0028df887e300146e543cf80120aec124929687871c248de433387160cca1cac70d1fbd0e16298876283a313340e8436d8b261e9a1b0c70f07e10cc61cb833086bf0ec48ce43298cba2232163c385155d0a062b38280858b4af4a5842bf8de20d2a11cc7790faa3832014c23906da0b1415f802904920ecc12b825309d616dc163892f26aa13c40d1835f113a039c11d864906c203041ca89210b8e11649b887730e9605cc3cc87bb069618549008329121d0e5611c91b900510d8601482bf09d617e411c435f805208e438e82bf0b6e484427580270a5a4b8406e93c0847308e415f80dd057e08e411f802906be138c9ae435f86be08e415f80270a5a4b84212435f857e00a4275843084730afc014924504710cae124832b05be0b8c4b6432b914e092211cc2c50fda0db412483b304ae094c12a889d126e246c07385c505c608e438c83c320723fec68e87c706be0d8439a832b106e05cc439890e86cb03dc8d442e182f623fa163c0290e3a0afc2db921112510b1615f8029248a246c1c2836c857f0e5412b825500524a3c1248253057e245446d892f033208c41b287ed1ff60d8416382c505e6243c170891b079e23d21b2c25704aa00a494787b885c313bc12483b304ae094c38d92db0f9e1f1c1058365106d0afe1248395057e095c12a8029251e245446d892f000e066411884ef0c922274921891b05c24db449b464984ae0954014928f122a09241d982df11ea246c1e7890f0c9222e21cac25704aa00a4947824907660e5438f924307a2227411488b9122a236c49780e7033213bc47a83cf121e192688b893e872b095c12a8029251e094448d8811208a3e1c0158019062605c4423436d84ae0954014928f12290dae42d93a8853f0dac14f836c805300a412b8255102e25143f98649072a0de40d588da8fe714c428f86471116092412982550fe5222e3f6824904ae0944129825522e60c547c382bd1efd211e124825304aa3c9478e82bd1e2d205e014891a8fe7425c80e82bd20a51fb6124825704a609548229065057a402a3b8c0051b151d5e8b0896b046e2302324c81712350d96324888a805323d4014824304ae09541e783d10dce0dec0c9c90f128a24fc6078914805300a447a83cf121d00a628f85310c8e095c015825104aa00640c986bf02e200a41b24193928a147c2988647032609243b882e304ae09543ab80290fda18ec84b47ed84ae46dc4b2475784ae00ac128801902e21d5c31d8ca511d6233c0b28f068ee3095c015825500321fb445987f30c7622943ab802902e1064e42388b10492039c12b8255108e232c4cd8233181e258c257802906f2262c473819309e213341cb8770908f095c015825100324d340b886bf0eae18ec49f43cf84ae094c1a6834506861ba410783ce8ac309049ae429f853e15823f6c25704aa0e341cb88a50052225a3dcc9150716236a1b2c945071a2452191c6eb26d10926484836504922d2442387b908b222a44584249921209245a4889c849324241b287ed28421be4191825504a616f48e788bb12a21c5c45e895517c620a470d87f7188e09244a68be3105a21b45f3817b062e057a124c25704a60954823900d0156161c12448bb92120d9412b94210de6095412982d504320e0412b88bf1176259245fc2571dfe22fc45dc2f3000e41a23f6d4210df20c8c3f6894b11863bfc4bc47b98fda094c12a91cf12ed0d9648487ed12e222a44c885c309ea095c12982551692508416a88af108e1be437586f301c6086410883230702253c4b083b1117625ac1e88383118e265411987110f720bcc8238365190d22ee1d8825704a609541728719047241a481e900106be0cae1b0832906564832454c25304aa473a451c7e7074121ce324834a908f24243f68873108e22ba439c9090fda117422d8970908f115c454481787122452408c8db070e24523f6c1010bb22e923ded13d1f960c54868468f868a0d0c374868e8f430de410690bd06f51d5e12b825119463f42257c1b7095d0bf617e838086fb0df41bc859718bd1d360d5802906fe18ac3738307069a306a356d33b0eae3c2a32dc50b1909030e29d8067286a15d422b80c3106517ee2a4853b1f3514be021924f07d514ae108821926c914968b990968a3b211c79744bf9dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ca0b9c0472715009e0a58da0803305cc0cb80190b9a009c12b82530c0e4ccc374897724d20d420b9c173032e0064a5b832b06a505ce0cb80190b9a00a41c1825704a2094c165829f0c060a5438386e90e3a166c03e8efb0eae05cc10f845307da0ecc4b78fa7119d0ece1d98969180e23021d9c02907063e9c3e488d085970b2c00c432b8e420a7a123ceaf1dc20c547694193863e3cda015d4a3064e0d4a00cc89d032600644aa802b120e0d34a5b402b80322614467817b0656009c014838312de12ac1df40198656009c01482570056094412a801908da0ecc12384a51f3e3e2c18b8f0102e207b425c81130a4d0ece236802706560ecc014838300fa12bc4b689810a631c5497744af8a4e1c4422e896b00520e0c977897c88db0cac1d9846d0492039c128825311962304388829500fa14c496f446d87660cac013835908d90ece0c9832b004e243c236834d11e90cae1d98248832709241d98327004e0cac2938193095d14c6465845d118d12be013802b003205c425788e708ba238a257c4af1171064e014839f0732064a293c25704a2140e83490b5062a3e5a195c327004e0cac1a9846c8973095c1288ead1d820c5476844b7a1460c54833435186a211b2255c02904ae00ac128851f0a5a095400c84a51f3e3e0c7c583170c223c040b881f11f32213c7ce8d091f220f8c3ed88550c821a542dd44a5894a12a6a1690a2894b020418a831f0a8e40d4790817103da06ec760932304b5091e12b8251048d11b612b8251081742147c6831520c5009e124802708da22741d9c2e3126d0b2e3908197053f17343034027804e094408ecf97285a426a031c23b0241009e0cb840b126e12941298251052a01f431880290a62095c28f92510c8e45b43648027095217ac7ce831309223cca013c2490b8a00140cb802907060ecc12880e708ba22544ca88c70e2208cc21784391b82105c0608027130e04744b0874b0cfe068c3cc87bb106e1cd41658063053d12a612485c5000a065c1d988af11661c5c2178439082e22b401388a50cfe22ac327864c804f00a40138019073a0382252c46d120a226422e890288db065c205c5cd005214c428f9251082a191a123ce470f8a397a0cbc921032e2274298851f0a5a149c22c9366832f09240cb892f09722274123823b01ce0b8c38b84ef0b8a1ffc3fb879f0ea6215c92482cb024604849d485fd00b600cc2c185370b52212442891a30f0a1cf43a392612946021ca1d819918c1091e0cb84b9113a2484497823b04920b8c2e292cd188e157c87182490a06102420583d901ce0b8c12384a5247e252463b8c11105200cc02e85370ab2206c2d491e3109219e40ce846d096d1296124850304760b8c26584a9095612949b8874f105e3bd2252c3d90476092407382e30e2e13bc2e2802907060ecc6058ef5094a14dc414803300ba1e643dd88370f2a0a7c1654503881608ec07382e30e2e17149248fd70f3a1e64418875110ae140c09193a90bfa00cc29b94988abf22740cb84b912424b34497824905c61c5c2e285790f3a217c92493a90bfa14dc2af457990622bb22afd44f234e466a25cc89d125e08ec0cb824909720b8c270c5c521c512e625c8249099e039c171894900fa094412989728973092417185c501ce1c5c49084b925ce092417180e70b8a08ec25c879d059649242ce859f0e2e13bc12882530abe1ffc3a98123024201f402d84e1052a22422afc24905c6039c2e284b90f3a0b2c924859d0b3e1c5c27783b3048e4b3462383d90156019c2af84e126e231dc3a584c90d2e20dc3fa86550ca615e22afc2490f3a492496680ab07b20b8c07385c50596156c2ce859f0e2e13bc1d982471292132434b944f0fea20ec3f7864b108113863e08029070609241d9824700661e54a1d86770e8220ec0ce829e8973167411d88310ea21ff4a048123024200cc96680a1238112be12b825102ca073e79a8f21062a3c020cbc89d039e065c25c892f11b612bc01483830492132c48d82df259d12e64978197113a073c46d84b9095f24542578928897308ec277824901ce00a41c183b30336132c48a892111260e6c2e389451baa1c345c886751a524b8c41484b90412160441b863f0c6e22c4205816902c2157c42541cf832e227412483b301ce236c4978199127e22e438987651249065e0148979073e25144bc889d125e00a41cc897b12b600a41cc839f12f625643868965039e19c433a895d0492171c01484e1032e101c70d49658c9e25920e7c2490b8e1c3427783b3106e20a40e7497b924219dc38684ef04920ecc2e3897b10762494298851f0a5a149c327938892f71c3441881ce92f325e448d892f00520e0c8654979849225e444e82df123525e649b802904820e641cf872111ea0f4c1a6819292ef092415d8e8e92e70a5447a4421886210e421085ba92e301dc6754963919a07da4afc41f005d255e48581f692a702f42cc82b492a33f4418b8fa2929f03fc017494d95f2115c577494b9546235a25cc19b046212e24a4c45d04764ac24a3c45b292d11de09e8476881f5044214840e8fd319d42648837105211522bdc28923c2098a095c0d5025515e63f480228a0f15ec28385788acb1594574494188fe188c0ac493b989e4f8a004c0091bf924ae0048df0924f00247d6491f8012484a153c009054d) (ReplayFast.packedGroup 6 0x15e43bc87750faa1cc41df8bf7051e310c6c283e71b2915e60e183f30b06161c6ca84271b11143e21f831d1b0a088421f831d14be3624050803b001a14e4950850f28ee2fda287c00d077e1f5427b8221183208e464f843f063a363409e83db0dda0854392824b049e0cd4a6a423988d6353c18e8c68844308846c082391ad20c6c18e843f193908e627b846b1a9a327c6ba82211b02183c1ed81c307e6003405185390a1e167c2bc8c9d24a630c42e38cf5049a19346bf84271ae2161c11c8d6c8c9b08846c080a309ee11ac6a68c9f1aea183c1ed855d0faa0f9c6b645c78dda08541b783d30745167e0e184e507e5143e1108d8108d635340e183f30a1e1b2c2a881c307e61b2c6bf8519001a028c27b8c9f1aea183c1ed843f1ada47243ea855d19ea0dbc8e58025056d143e00681c307e6143c21f854d1afe35b427380a309ee11ac6a68c9f1aea08846c0860f07b647243ea855d0d3233d2287c2211b02327418f83f91862143c2a84221844232742bcd42d1ad908862358d4d0c461bec11083f504d20d242afc307002e099a289c4d11b2d11ce6d38d8488d711cc235831709a23602235c47302b60bc40e183f308d6123423644af9b4e329a235d47708e6070c1f9848d001a0c5c1788c1708d60a246768d49095e494c62c8dc502223072257c0a30a6a153425792d51b8911ae00680a3062e0bc497b8dc5095e369c3eb872b08d511ce23985fe8a23004c55a450f838610b41f944ed80260a0a268c1c3091a0fca259c2ad06fd12c60248bda8957139c53944738386123c1f941c388e61244239815b07f230640e18c9d1862360418a831b09563532239c473038635b4326942d193911ce23985fe8957009c6b444738386131c24a94e31b020c5c6a642ed85da010c01c8be085db31c401a8bfc83ff03747084171809205c20e1c1c303fe13e49fb41ff838609a41fa800d098e11cc24a8c1906560a34944804900da094c11286ed042a04bc36d80d5005e04d40a5835907a212ac25882ed03fe12cc6e241ff896607fc6b242ed994e167c64c82ed07c512ce25983151aa512ce30783e30faa157c65744b18af232f2255c6f50dda087427b84f914be4cc41c086cd075111ce0e1826907ea01b414684c70dfe089427b84f908ce121c239804701320354255842f14be109436b852125fd12ae95684a488e7131c112821509ee13e45fd8015025e0262235ce491a91108629d8c348387093c12586530b8e10842398a9509da056c00681c30a9611aa239c00d0146329c64b853b07c61f5c39585750bee32e20e1c53d014618c426384f707c61f543ed87d70a1e0c648d3880b104a1cac64f8623103236342ba85770d2a12c409e8d890966128c28984d509a211cc20681c3095511ae2638215043a07e42ff800d014618c4a678dc108d650b4276c3191b0911ae37a86ed098e1b4c27684f709f22f546538ca10a2233241ea83e30d4a1cf43ea8acb157a2adc5628ad1159e1de438b8be70c9e170c33c846a8d3b132453a46559b7e17b469244218842171c32a44218ca6131c37f86ed084210bc2a592510d8e14a434e44218ca600342e384c70dfe1bb427b84f914be2a540ad8753090a1d2c3a886070a964cc4363842b08411d4629e80a30ea2383c3eb872b0aea25d42f58d408ea7194c2638753003a02cc91a84390a4649423a9c5c70ca6100c27b84f9084a367c2948ddf003e0a5411086fb06b20d54755834a8ea3337467f8dbf101e34923a5c4f709f2323c62e8ca7197a32ac65c824b00860f5409e806707ca1f543ec87e10e4a21345e0809b19624cc42128a5f1992377c64885410d2a308a399c58f0d8e16ea252c4f708da327c2528c7c8c23183c308873319791cf62c085831962297c64846538b8e003419584c70c821cf43298c1f07f2056c18b84950e67538c64c46538e66194c61c473d8b8e190439e8c97062a0c6c18f8d151a3e009c2ff473d849e00342e382250dfe0b6c19580a3098e1cf42178a5f0caa17dc2ba88450fba0f8c6538dbf101e33fa39ec0a3279a10ac32a85f70aea20fc42291a30fba0f8c67f8c671b4519566d5942d1971194e18f83f88c8300341958ccf0e6637122e3c225042a171c147800d049e1934329805b0caa04a43208dc51a92316429d92748c83003421f8c19098e1254a71821d042a07dc320873d10fa1d2c18b8d528e9714e4a4783170222345239ec3171abd190605184c70dea1bb42cd86cd0c82383c3eb872b1c921cf46a446558b8e0a3c32686548e7b0c5c68a47359a9237a468885ed057a371a32acc19098e1254a1f84c709ee13e421788ef016614a4240801f1b3e1012329cc19098e1254a71843f182e0c5c5f7464d9442131c27b84f917f610e400a8c6e8c8313dc6928c39038e044431fc9cb138613244e246378a9e188c2fec307002e464a2e3c4c709ee13e4130825f24aa4f0a2d4c23d0c9e24ea2cfccb1094632f22afc55f08da121c2bc84a31bd20c546ab45799c0e0c546ac455f9962128c65e94e3090e11b20ffc1ff1bd1149e0bd815e897308dc3e144af9abe0c5c70f44ab88ae1f0a252ce07063e32f2236c46d191a317418a8c6888db1d9c6b28313199d0efe02d805d02d50ece317853286a32c0c31d8b00865714e429e8cce859736bca718d52832335ac0bc8269032252920cbc5af0b6a)) (q (ReplayFast.packedGroup 6 0x4c2448d3971d05221621c84d914b521f6772811702223a0242bc54d0285214628b8284909f1c7465d484b86ca4a62424c28924a921060d78220907750fc096481b850a242c45f8220803f007c489480f8a822aec43747ff843208440fc4075816201d432c478d88a24fda2ccc0430f3d103e058859924d6103c21243e98ab21dfa165c05b0f1901d605882cb03c201d41f447fd830608823f7d0f9063e3d12382c70522651f1635d846c8f83055c24a47a98ab21e7e29d936a8f3b48b42024787852a515c202477f8a764e4a097c243025d1df619a94568ecf016c2ad8ca88eaf052c01747358e6a22ea3a9c06920ad1d460d884c08e97007c240473d8d824baa1ecc24b07b11cd618f8bf88947128c5a547338b1e38da398c0d5005d1ca690584248e0b0c7c7ab43f987f20c1a381c59508490f662c083d90a7e183c8f291dc8dff47349728c9e8df70c6418d8f348deb3f940e38eb68ddb3abc7df81c71e091b6e83986b586323c8a34cc1af005d19e62158cfa8cab37241bd465397b22f8a326ce89022644ca320c92312a23c1a0d9c2ab03664ce436b462d80ea01c4110462788ae26b2312c1570c5a527a035c06b011a01a4165461f809215e2308c68907361b42304c5cd2352114497a45ff820237b22ebc3b5067a0cec27c80b90441171e110890b0af1003600689708b3f00349c54173801a05ca2b2c00d0ac9162600689628af700343bf4579801a18222afc00d1c01137e00684de8a2700342c4450f801a1ad227cc00d1bb913de006892a89a300343d444af801a175a252c00d19a902be00680ae88e70034312446d801a187a235c00d1f4910fe0068ce287f3003431343f5801a4f421f9c00d27c10fa600688e082ab00340aa43bf801a23321afc00d27190bb6006922a859700348b442a1801a49e2127c00d110908e600691fe844f00348d64225801a1c12110c00d044d085611f86da8413003412986b10d7616c493c853283871174578419b8efa1caca4d416b8336082209cc3d9049602ac4fc40a398be146492940678c1e1572016c5ed1b71003600681c3198500360068067005a08840e183f30dfe1b2c2a683ab28ee464c999801325d648d4202400d849e08840338c190bfe134423586ff044a13dca3b800d05da028c0b5826904960b6c09c8d491a2a35045f58d250a72327c1df8da707aa34cc3ea813d0c1e1de42ae87250afa33bc04d82b482731bb437f822100ce18040069477044a08541508bfd0caa04e40948c39022227b209cc4d100ce371423582cb0c1e0f6c00685390146070c1f98239085233fc09c8da28543089437f826905b60884033800d01463064a3b82ed0dda180426881c307e62eec97e8c130bda0a8421494bb18050a861108067001a17b41509477044a085427c81291c220d345b38b6d092e0cae5238eff16510a86033822128ee089410a925502522b4a127c3ed0442019ca3b840480cf070c1f9848f09a212941508c5d027a333c308824f07b611b427b84f906be0fa40068ca71972323c051832b0086383c12580670faa1c943bc87e1013615f45e0842519610d7e1508c9717ca093c02e84d1199e329c2a283f5291d06860d0835e87eb046c65c42a1a85a0fd2127c4d109f20a8421f92990806093c00685ff07f2028c195831f00820fd46d38c3f1a910a8626884a507b6333c3088cab17523174201813d001a2f9419583bf006a0a843ea84ae8543092c392809b0146092c3c287790e4a338439e82a1057633249e48c90887f1344639831f1bb10fe62688c17063e2f821fac4d11b8a0c7c63843e9805a0884381822507d108762a58732805b134410e802d0c8108761fa846b1a9e00b4650831f18d6052c0e183f307f2087461943f5805a11ac0e183f306360c7464c8c5d02960fe460f821d83de388a016c46b03860fcc016821d0912538c6b2421d805a0884235821d1aca36b45f7800d07ea354c0518c1908d631a401a853b1b4e30fc68a421d88e600b410e843f0076143c00684d11c0e344460b8dc507b604f4126809f077e4b246d3450fa8ee088210ec00d0dea0874239837f005a08840e183f30a1e0a3c6d6804b25b2310c62c857b0a6a387c12784290e69143e37a821d08e60dfc016800d014608842688e0718b2344460b8dc507b6013ca1f8da70af6387c3ea8ced0f0a15749dc860b064e0c12239c473005a088460c8215043a08e40fa800d087e028c2878dad07ea144c6158bdf006a30e429d92fc8a27089411082151b5a08e4094843f001a297c2898c03014218643a487df1c1e2ff2289c3f5001a028c21f8a5f077e157c2898d2c8abf10fc0e28111136d144e05083d90076092c3118d33027a1ca43c393b9064e157a287c239053a08845eb8c590a1e51dc60b450f838a00ec0508e07027a0f6c11083bf0a1e0a246768d49049651ea287c3bf00760284703813d07b637146d387d511aa1c92239c513005b10fc18e850f186608e467c824d005908e602782210dfe08948c992550a320a2416d8c5e805b13dc60c8239193e10fc18e850f186650fc6ca8d8d0c1e0f6c00680a30af215743ea802d08e62fda016c4f70442306411c8c9f087e0c746c6860f07b6003414792d91b0a145c01694e51b0d143e27b8221183208e464f843f063a363409e860f07b6003429c80a30076143c67c824d013e) (q (ReplayFast.packedGroup 6 0x12342738991075224f418d8a1083d306dc69b802703d2288c0248359121107a60db91cf004e0d8c2188603188616d400c82831192315c480848d03d10a0e86d8d37036e473c01383630862180c62184030ade12340cb8c57090618bc0f4c33714c906de301802714460a0c9e482cd036e100c6f641b78c0607a4213802700da02640188017284e2604511828327920b345db93332512310c2db85b5266206dc554852304fa0d5c5578a67048a1ff2533c35714ce07f41b78647285a2e12557cf8d1e4628ec1b7831320c52aa621385af0b6a009c00c80d883eb083c0fa4075a8aa01d2035c01d00d508262dc820880132a0400449279502249a494c2cd125104ae078812a837b00fc0de491fa842247a394c62b0e5125ae388896a952b08c48e941b381f206ca308c71f0c21065e0cb802700312a065a4801894eb0dbc28d8519185a0ada52fc095011e025c00c802e931b09a44c6480980722022371c7110dc513e61da84f88e9b0ec4643419d849a067209bc3b1026d126e1cc874c87bb08dc24d417d876205f2141c0271302181c38393332512180c2db90db0b3607a42138283082e4af491683631bda08641088a5f03ee0dfc28e8a8b15220f7454142838c0607a4213802700da260499992890b6e310c511828306c64afc10c821103ee3782533cfc11f6a3eec75786ed03790a0e1b490db14ce0a0c95f8219090a22a2141d29f0505299e1ac8a659e463e3418f908494bf086410881f707552956228922c83d310c44c093330c0616dc2738de083bb42ac93891d7208505ce0f481dd02e5293e0b8814906bd10467c68ec320ea41dc83d903720f2027c2084a4d86320c6c7a74a3ba0e61ad47c64a23802a47f2081c103044106e6761907b20ea41dc84181b920f128467c98f951ef23e5c0558f82933f3c9c7c8831320cd26768518f91063e3c9a1c9c99d0726267a4fcc31b06223eaa4b9c347126a22fa1a1c97304a60d0a4d0c05110ed267e1cb8aa8933b2b2c1c88b9e927f24fc5cf4909926a24224bcca65149e25e4533499b82a608824ccc05b0ab636e24c8d0c11f3e402427690a292932dec5b98b79181e2dd241dcb03072e29da163c2c7171519e6a2b8294804f4c7430180270cf2025c41d829a8cf3180c2cd8ae715ca009c6148ad9145608d43e442a185264dec14c4027804e09a460686790e42090c150828d051225249548a3f21b624ba150c2430e42009c9548269181a4a2c86d82a08cf3009c1ac828d025a19e49fb473582b61cd225ac99b1489009e98e8999096a28ac4cc8991133a29bc0b28ae7025a13f43018d3706960d64572902f247a4ccc31d8027000e3cd24cec999175926464cc8355096b30dc14a4395932212d45a3438f871e0e521eeca89123a0f74540499b947a292c48e8a1c9333180c2db809713311f261c987c893332b945738ae111ea06fc10a8a6e8e530dcc18240d98e5214ca069c0d301b200ba4cbc3730949265634382249327059c5b446d38de61b4a4c8c39307222a424c7cfcd063e3d62451c8a30755263660682a0931702ec01747678a721d9a49ed039211a3fec84480ab2115032601f80c9127926261dc88bf005e08840a9834a81df03bc98149878e1a4ada3fec2ed0ff9261608c904c9307010c74f49818b9e45924bfcec3210241d46a88ff892fb42d4796831720d112de25b8f9089db011469d425f84c2097c28b84ec836302ec0d884248b0f2aec91d40ab8b0e02aa2d0c5410d3e1682055c0ab087a46845e045978b2e089233cc6790c0525ee792831f212d10462c3841092f3303c52649778a7614dc8504975815e52424b9c8b3068d209e4a9843085df011c8fe8826817302e41774961a76a46d2413c82712c10ab6156836f12e322cc1a548cb88da232a4b7c2411be925b649d82fc92d71c4c3848bce92d3230ca3349659792133c2648ac091ab0a9c636815484730edc112823911a91a36346838092c7144c2dd46938d2650324b0c04721d205ca2ccc5590b3125762a58ddf0b751a662dc85b1116514b612183b5024a046406a80dd0d32088228fc52d0a3e16ea4adc41b235124fe31d8b9c8f1f08dc3c742b3927e0fe2094c213044604a2158c2b10566005428c919292b311b492b4955a39a12524a8c40108091a6634c83a892930d3414d46c38d8610ba4a2c23f03ed24fe1a08339053124ee3788373069524be150846a91c71b2c47146c38d721b0a494d455042224a2495c953085d24a697a852108d524962db88008b5b16b438e85b30d6e248e45982248cab0e8c17f865491df0eec16b86d700e223ba142c0710509007e00e801e92433f147d083171e09175e1e385d6923717dc08d89d690a3097c130801310a12456166834a921f046c79c48ef85420a12473cfbb1f6e10f47dc48e38422086451148e182b200ba46ac68d0a65007e009801e91a314a415b48cf96fa4a62466c2371351232e2398494918f49ac21b48c18776159491446c38d86089245dc4e5250d22e69eb8a5a8493092424a48b38cbe1974299430b8a520c2a2cac595044922c63228532915f34c416b48ad8b1e14ca455cb8519b2336c66f8cb519ad22962478430913b2864508833113910fd61fa81e303b21ff21bac37501722eda124c2bb04920eec36085b10b7211cc29948999bf640ca44ac6b70d820892449c2130446) (ReplayFast.packedGroup 6 0x491c0828c43285a3f9c75b853b007e0fac3ef874928d2254c7c4400f81b2042c049804b003e2b4c201835f1446006462183bd080e0aec9eb933108de109c250800f2296450c7e98da51dd645247af853d05d22f1c2ac8041038e09ec2fa85e70ef61e0408a81090fc21d1c067800b013a0fec41986211c3605ec517400f880650b47f38cb31d6e3f6c7868fe50a7600fc2ac86f507d61f543ef87db0fc21d2441280cd019e134c26a81090016003c04e870d07f61d94297410b8216310c06c840301260d648838edb21fa442c98a83e88217024c1ac8e7881b347bc08e809381b2100c049801f0b12143a06cc0d90126143c20193d7025e10ec83a8ec3210241dc01f853b07d61f543f0810b1ff24a0c94492ff04fe459428b852108a6084410f83d306861c7c40c8a648127007c0dc840301264f5c49c4093a3de06e406c801f00fa024c8c2843925ae13941ca853081271654049804b01b206e42ca8dd3003e109c153804b084e036400f88fb1ba61244243821502e22f6c0129331282246c41d290c4854f04144a282a700822ef430c91011dbe44447a589ab07d518662fb8807285a3d1a153cfc11d5e3ed437681bc8373165408280d90372165415380d9080610ec9eb85a322ca24b2153c595020a036415381b9988606e2153c595020a036402590750bf6172c1f587d50fbe202c3a482a7132106e620181b8854f296c25080bd04aa1864024808d005e0a9c0a5907d1996418a4c8c9951d851866557926a8b2b03642018ab50876007c2ca93d7003e01f483a8ec3210241dc01f853b07d61f543ef87e10e9220cc085800b1ff24a0c94492ff1e4626442918aab0c3241ca555d25114c926ae0e38be88b1304bc2c44995a8d240da4c8d0811f1a420c79185eb063214c2496d0751f1a41dc7fc899118b51ff638f89948b2b100c9eb89ce8b2316442ca40d986b2036400f83b5125a374c1218cd31c29036606c8403003e2ad42c4d3d715a50f960e381bc81b30d6428780d9025f03dc09740d9803e0d64201850f01b20d7c00c8355009647bc20b841908760ed43fe848d0872152c4598589082606dc4cf83e5285a1f543ef8ead1f263c047cc87e10e9220cc0e393248ffb073c4ce8ab7193e12542138ae3285a2b1206cc35f076a01240b88099048201a406c84530ea71bac94e45898c46219c817866f0d121c7c112458182163de2287c01f1c2911be1da848f02e22fec12081ad0b1111a600392dd127110ce79490a7063a4222209c7fd008600fc7504411959e18ba025c46f0822012c00f807d086610c4209859b15c611a4570446f803e100c555804a88271b2c921404b8826012c4d58e78809726ac2098019003e104402583b500fa10cc2188ae30b360d54237848d08d20d44255d14f285a3faa234c4c70e2e3afc416882b10da218c234446f8d32143a234c4c708d228cc8128a3488d34644993816502f612aa209c01f0096100c0e180070899077624890b4809707748588ec9213642a483d853b007e0fac05087df0e9211a484d8ec9007e42c429d83eb0faa469c85480a1080642942ac835f0ea6012c62192d925060264859851b200201542c08413049611bc250848121591d4e84d8ec9007e42c429d83eb0faa1e1420190a506aa3e5c1938753004640023a9d289066a3cb4189906883bb0774201801f155507762198c431446100c00f81c30ea611349eb84310132459455e8031091a4f246848a11133a0fac3ea87e1234e077418f8ac095670c747cf44118866310c1ac8e79003e10442018ab315572aac70a4ab39566273a574c31106363ea2287c0070a1d10462088432956f2adc7cd441186b2310c208810520ea3e3476190790b9602849ce8c5a88230d646218a2308062ba49eb93c908212ba61ac801f038641ea4bdc97b1f1d2b3e0a68170935f225492149ab988610ca064c1650191189e4d7862713552b162f58f9c95833ca47958bc11e252af61af84e702e10e4e1c9845d08ae395c4fd4abb82ca074255bcf31063e430255ac01f03852ace22881c28e6b50b47cb41cf8e6a073a554c5211bce4bfa020c0450081248e1dc8922910b2a8429847198e324bba2e5c0450b9506e68418ec320ea41ec84081b9007e48ec2f587d90b0e21346d8843b110a40da489c00712262b4a533c65f171a22ca527d08320f617ac8404983807e260a020c03d00823a9a4e9c65102f21e8a4c8d1eb021514c65a18b6d148e14c45ac48fb950223ea4c0c51b0b7525fe5378ae115ce0e3c56b49479566271c22c8ac68387274c57989d3128e070a480c66f08a5207646f82da8ffb3b1c01d8f268b9700fc75642d9a84e01b413f80f505b1169613e853286bf005c93e4357a45a07a62b682c4836f3cc47cd831320d9036652781d906bd007e0138a230032180c2db81b703d2109c06c93c928ca173c8da801f266608641088099002e16246f040d9804e180c0f484270b5e16dc2da8a2300320d5c99985cb0b9a4cc406c820d222a4d2a1abc1b7239e0a0c2ee835912fd07a60db8d370c0616bc0138a2300fa07a49e486090b9e46d4999821f103a2b9451589cd15c22b6c6eb8ad48507009c003933306c507a60db91cf004e17740f482832666001c1aa897e85070d8c1ab897e83d310c40db8603188616dc2da8027003217740f4872126661a2c00385a50806)))) (q (q (ReplayFast.packedGroup 6 0x44382449d8dd612721efc6e907bd217622b89be8e0b1c1474d4853872e20ca423c44708011ed6758942d1dc50dae1b587b48c574c24048862b27bd210688d942d1f9120ee2a485470a7a455a419cfd1285a448a40dcfcb285a44723fdd1c71a311fbe0fe926d00211ef6218844717f50c3618687bc8f4750b486c47699e1e0c747fa47478a92383239ecacb071a2a7a398d1fb049d1c6601f8eb68e0b2ba474e430d93f23fc418690e68deb251c4e2845b15610b862b2853285b30b641708feb063a3c321c9c1b907260e5c4a346678e26518c38986668ddb21f408b811b1c4d1b6e762908d0226398a35fc0af0cb11a9e5a3816716d5115638686a708a9116654589b708b22a1235ac9db13aa0cc44da469d8e8e03322f0c23b08a90a0e5228a49143a178452140378c06177414c86b5255a1a748e7828320ea39847fc90811f1a00dc69d46b58532009c28789cc8d3b0a6430185af004e4ab421586090c8e39e22cbd4330b2e31121ecc55b07b1196e4f1816713d5191e57089311399190628d91928c4305b40eb800d005d186623e8d188beb0fac32d879e8b4b08ec11889a28b2b13345e14589899e1a722afc541190a48ea298c643116114be8638fb5062a4412296c0791211148e7d9942d21dd05ae38b816a88df2da423789ee8a1f3894429907a85bb176408082dc89ef08341e544ed8a9a258a25cc2250aca198223cca552531108e26c842288df11645a84463863643c202bc63100ad103e2ad8888880f133450643fb8fde3eca0a7c14f06110fa68b89072878b50448fd84ba822b20ec08a43b38cde11321d2cac9139211745664381a1ee0f145cd8bcc869f1f0c59f42fda7ae2fea177c52913010ba686e83131fcd0b8618d8dce85b31c147e4415582aa294a0dcc1b905b2284c22d8bae85b3115c22e8a08854f0e0417e898a84ff0cdc1b88220849f1afc32041f58d761ac449141eb8bb23a620efc3fd08f106be22c8b3c82ab26a422c8a50825f085c0fa412783d6077c110410b84fe4202069c62708ba349a04cc0271c0a24e2046c5eb217501ae2f58f3280d3079c0ed8220801f003c034810b00d6100c092835529be1bac229802700fa1fea036c517253d01ae034802700d6003c092812702160d5492a8e131272001ca1382d924f622f46aa85170a42148c0a782b7035e01b493b8a4080db384c93d807d0706211c298824f0e7a4c52035c00f00d2042c1aa8d17024a049c046804724aa3e34035907300da187c35a406d8052345c48580d30442051c36d406b82160d5400792551f1a01a483d90752102345c0928127011a035406e861f075601ac7fc84ed0bd62994363908280d7003c92a8f8d20ea316c3eb88031a2e0494093861f20f64204082815505c209fc231406982160d5403483b51446003c17792670ed101a60078047013201a4036812f02160d5468b800f008e026492a806a84f71ba41e641b9942e2f3c22c8bb282e73c9484b831720c904665598f008217003c023810b023205cc046827b001e05cc0928127011a009c00383b9008e01f449c8e1311f64b7445e8d5504fa206c0bf82210abe06bc98a888482e70ee40b981b88233042c0078047054e023408c827ba9be006c26286e9126a14b208cc00f024a0ee4023807d023200a442e838304f60e8208cc00f24aa3e3409281270772011c27b861f1e46046418c907282330ee40078125024e011c27b83a101aa0464420802e85c3003c92a86c714c90a9e085800f24aa0ee4023809900d70bbc0358a3a821723d4085800f07720d640b98125024e02340138007008e13dc30f82a724860f4437482e929ad0a9e1dc800f06b2042c0b98125024e023402384f70c3e009c92a8a2b054e29bca648ae2854f0f2402381250772049c06080d5005e22fc46a814f069e14b20b9c00f008e288c1af82ef0ed24d34489410b86b20ee40078173011a049c092810b044e187c0f6802901a5042e007925500fa042c12b81cf120e22dc17088ff0c62193c3d189028217003c1ac8173024a049c04692550772011c085924307a21ba437582a7004a05fc0a78989044206bc1d282b71bbe073a1d2c6d725fe145c2918647039d0ba60928127004e0ee402392eb01aa0464017898904422aa497f81af056e4b72085c00f24aa0d640b98127024a0ee4174814f079205fc0468047004a030446a852d069e009c2728495085e100c31886430c8a1acc1d286f90b46385408543a587720d2c2c882250b4a45921a7c3b90d32144c4d785b90d6e1b1c1a5856707650ba61ac8173011a0a9a0b9c00f0772011c00c8a2306be02641778769117e01a4035929d048205cc1f986e91f0a219c4aa42a7801e011c398414f829e266a0aac43b20f60494093804704a6463416c802f20ee055421e840f20f109fe2f5908284f7009c27b8905116e23fc38c88fc8157429c8049043015642aa0dcc00f008e02640368069025f417c8da8362822b28bc57f8b0314ee2bf4385822b1575042e56e8ae515c212e451541099e0e50b47a840d98ab63ffa04ecf23210a0c5c83140938632024a02fc05f206d024e189906480973e3ca169086803f149c57d400fa3de03640078093003e012c3508ae28097100ca168fe71d6e3bf41f48fda801f003c085804b248e04146218093013a452c7e98eeb0a7a0d3c4a99054813b) (ReplayFast.packedGroup 6 0x297c0178277052105560a994c305de4314231848f0296121c3fd801102b6166c3f7822908620a6c2018a5f1ade5274338815482a713b42dc815303120c241a68495079a005c8c9873089db054c18484ed031112fe12084be89db0d34398854d24a652fa261ca7d05c62a320a9c1890612131c213842d09ca139c177834d09da054c22881b91162116420e83b1072e4dec326441d90a611620a9c30903120d3427384e505de13b426384d9000a0ec40a9937b0839054e1848189069a139c27282ef09da131c21384d9049e130c183830508060a34012815327920dfc4ed87690de617dc226849689db1bb44bc854d0bf9130e16c8005076210769e5899116d62c9c48c8a4486130c240c4841d092912fe0fc81a7035a120220ec3fb0a9a464c00b83cd05de16ec9638481083a13dc26143cd876a127426d871f10750c260c484e509ce0bbc975842d076a0fec2a6919326f6215c2dd8d990026005c1e683cb0dd2083410782110d221b5c184888f0d1e143c4d141898312125434084ed000e38444df82db043208440fc8a57097e50fc21586ff8dfe093a25fce11000e0b6c07c91971b762e6c5fd847d14be388420283ed097e125c08d85f7134e1ab44f344bf897e27641c889fb13c513b6276943f0856253a276c1fd0a3a295a0c4c4e50e46139c263868106a60e542768dbb14ae12d45cd8165031220e45a044ed8772425c0b98f25063e0ce42768f8e8d0329a453583fb13961534929937b000e36ec708868107be143c52b93ad02c7277c4d389eb02c627b2535c1fd287e0fea534c4e5085a139c1fd937b0d03272c1ca8dbb0db6295c34089ea94c7046c08b8e2a916f22dc08a4a5795062a2c54687e3136d0cb62c7832d2669059e51e81671489295600382d71c2129464f58b6705ca2d02526c9eb05ca2d9a520ce1107d1289651290088b4b08dc2d242d185a24bd2517ca2f168a1f8c5b44a3b9f8a50b48824a2f979a059c5d043fb87f629347e2831d1e09118e88784631f75289e45985330cde09e41fe856e943345f487949cba0e6421418e8f229367272c50289b3112e286248dc3fd0baa11323cbc3b90672144a326c64d1dd107560ea8cd91236337a24fc64f02f61e5c24f4a259e260c7c7bc49d993b212fa50fce6902263b2a0ecc1e303b20bb241dc8cb0901152641d85491fb214e47ea499b828e05b450f498f93363e4a0d8c21908a606c21b9c33906e60892481c87d08a51da63b4898f10651da6481876894030edc181495b805e21f44ad48ff91fe2802511d09f285a3e6a50fc35317b63bea39ac00f21360a3c39a4a17812e003a4f9c3c90e4526f64ce8091096d26ee0888e928c43046c08b8e288647078431042d585aa0c8c16b49a3913a27cc34089cb1376303c4de46ed891a123c16c46db8dda1b6a45bc9a308ba22da4fac8b10675276e508942d133923fe47f89fe93b307240e58ea8938f326c17d49c5a11a42d418d8f9682bb22cc17f815d24ed270ea168c9293830ed41a689b988d60a524dac63b047606fc3e18a7293472c1c53c81bf160922de4da89d9037e276a1a8c8b70d6a0d44580845d17a60cc45344351916e1ad4116896b132228bc0b28af706a2520a4c8c45d037e29ac0b287e88d0306fc5058681136522de4da8a7908ba29da1d2c3a5137222dc54b8ab913222b2a45bc96b08ba268c4a38417116d26e64dd89cb138226463288e7b26151fa622e9413177d0ec644e896b132208c40df850113ea285c4d94005800a0e944b587e91346289454b8acb158e2a4c55f82330762194419285c523cd268e22e823b0a02289c50b8a988fd325ac4c889bb1396268c4e389c3137208dc1d886510fd126962fb86ac8fd317143f446b58d6a26924d8c3cf05a9227644e89b0932327144d6497993223d5c8998317219d1eee20282950f1a19e239ec9790e7a2dfc0c587590eb61eec5e28b828e7b1cf41c58b8e8b2b16545e84a17864a20b200fc01f146919e61a68678803f007c5814a09a07650b47c149f79d723be4a608eec93e7284c4f98c0f13ed271650989c5123227ca4fdd0af1de2044474849f98e2619a226dc3b50ffa136c1ef49d5a4520b6a4e4d1fb039d202600588089097212c20249bf98a60d4a254c31b095126be78e8f511eb238ec8d98f1693570cf41a9499ba85a426219dc4a91f3d040e316833b0205265614492269323264479f831d21c1264618783111ed9103e84d90b11cce103c800498b9c86287c5538a6d15592626756942d1d8d2606243862e92e30d644b2c2710529253e37f81ce928b1d14a1d47378e6e528a49fd4c524ba051c1a54935a05e24c66ef897106a524b614a835892273aec14a4371842e0dc41a54909879e1b5a483cf99285a4272482d2592775240e18d942d22ad1d1e584839714f5096e3da825b1f9a3dfc7e38e4d29461cdc3a3425b9bca20ec12d42c7953a2a9416348ff88ae11744fd48fda296407ca518e8a8e631cc424a48fb88b62e4a46acf5f285a3c3245ec62714ae116c53148b788ba2592458c1b90c76281a3d5c45d0f5505565038b9b03721f2431d88b102aa520c22a84c9172d0e4e0dc8a07072618ec41948b194a624fc5ce8b991736520a08ac351022922164b5870d0e2e2f4a43ec0fb129d01c603884528ef71444200425b84b650b43bd911f202638c473e486785b2)) (q (ReplayFast.packedGroup 6 0x1cc00f8359078e0d540e186f9080a0bbc97592f7061a081c1a5818103d62ffc0ea836da0c22292103c701066e081c5dc800d08963a62186cf4106da0d5a0e1c35506b201cc00f840525d64bdc00c859f13aa0c345699061091e10c408e81c307fe105c20d84f7116d0c361ac83550b3e0f241da81d506720cdc112830d1276055c46983a88b3f48b41ab92290bad15be34c822489b339940898ec680e716dc039417d93be27a44f589e702fa27ba1c7cd070c0d01ce0078072835f06bc5a0437193d227ac26489f0835b13645b54127963629f4586838f162901ce2028359076a1c841b882410ade34dc99985130b9a341c03b8073001a049c03481ad1e8610c22b7c359269a0dc61ac83b506aa10142b783c7075234dc99985cd1a0e4a641b8800c8adf10142d785b500320d5445983590e42166c345856f05fe25fa2c4cb3116722ccc0be8b1c89b32dc45ae8b6502fa2cb225cc473097112be32f84ae882312c420842c583520b1420244a9895212fc5068a130cea162220fc4d9083d07560ea81ce8b2b3a5c77b81112169164e4c68286825f04bc24b4589935a27fc9698a128adf0d641aa934b2666083c2e692990695158e1a9917b253218bc51345619a0e4cca26ed0d5120e045c4fb44cd9366282a25fd33f1352280c3c78a04895327ec5318a1e858b0b143c344a5a666173c33c43fd87fa2402251c405245a00da24dc905058d125e485815888c72a0440e430d8dce0c3220ec0ff26fd0fee06b93d4879b137430c43a5843224a2168c59305a10e4e12b875686bf095445643518032009c49b42b38dd20aca061c56301850c6e2f68998855b0954156430d8de6265a17ec0390f3d0b762df85c10ef10afe5b58b5f099a2a2a0d3c1a712b50a461c98a4a831306245648ad109922b0a12dcb471f862dba101c3fb17b643120aec40302b906a6202856d0529069e1ff890282df125c39689eb08b62d320aac5a523a1054e2d2850482a32c6c4f882e316dd04564a386f508ba0452068c5f701a104564a3885d0de902ae16d88af043249da00fc115003e110471180ab085610b497b8290822b02ac00f815304820ed41018241085a07e424a81a7097e0f34177401f82de02ac0aa8153076a006412d843102a228c400f85b9093a0f7c38f87fd0da22fec34181df26d2114a00fd2ab0a2210c497584050802105c45b815b0d6a0454442801f136a16243a3912c82a310c41aa8019092a06a42dc86110e3e0f34368926b239a0d7c0a888c3281649343ce41a9a5ee06a416c42ab87162b5a148c6ff0929096e0b780ab25ee139437681a9801e0d420b7c153048200642738b13265605bc2b080bf03522fec1ff87531205080e06b80df0032075c191859f080905560aa81530156080c97b83fb218a052c12d83b5093a184438f84a484b74bdc5378ae505222b9a101d26702a5055605592f7091e0fea0a9c0ab25ee0d6482f83e8817f242c0fd40ab82a6006405f85b90156123c518849d07be19640aa83b50e3e1ff436888c322d62fec1fe840502bb0a342b7415582a602ac5188659090e02fc24785b90b6200640aa83530406209c5db89bf282205745138bfa8407055405581531462196405f848f093a530c10189bf05ad080e7088a57120e012c0e5898882ab02ac0a994c309364312055c0bf248a054c0aa81e101ae10ac0eb804d298600641018353077217f49e680aa840702fc0aa842b02a6075c10180d7009a13ac24e94c30032096ca2493cd08a2121c1918a191476148c18d88e71f72128c7de425ba6b6431452093cf10ee03f49c14155817e491405f84eb22fe12740a994c302aa0d4c12d8c95104d096e0dd93831c2234240258e11131228242548f9107c6172ca3c415589d646041ef94c3218a052c5209221279e18ac1558a5f053502fe0a980bf146219640a980bf14620554243848f05de530c0ad82bf28922edc9e4941104b60d3404882dd08060bf216ec30d05ba10c21c9cb71165a3bfc5b5425b9462123c1228353072a26fc1938bfb0202187c12d42bf82aa054c05f848f05de530c0ad82bf069a02441c98705037222c420e4393861a0d342cd84310e0a105c53087a106124f2c11582910e7a1eac5b742dd8e0a10141f683a508c6062215fc153017e28c40aa8487091e0bbca618353072a0afc5fd94110726219a15fc2bf0b2a0b74708804a8b2b09c47088524857f12c473f40bf82aa0bbc0a98019017e035c2ca81e103ae0134a2493cd0bfa0d3404882be8bfb0d4c45f866d044116560a980bf01ae10ac0aa94c301560ed406b804d003205b41918a5f080902ae1a981e10772075c0268019117e088427b83230cda09dc7088a11138a24f418d80aa835306a47b942bf92ce2eda05fc0bf02aa054c00c848f086202f415f40bf82aa054c00c80bf057f121c247816d09ee46042188a5f080a01e41ff93310ac21fec68c82bf06a502fe0aa92eb02a6530c00a801d004a06a424781fb017e09042008405051a26c470889f51c22196c353833b0c7628ba27bc16f02da00ba276c4411c4505560a994c3218a055424dc4b10535118e1488a4b13e21fa45b54309951a26dc22e8a8a852318ec42941898b2a133c2658bca82ab054ca6190c505de02442478011029605543c9849b279a4d1a0aac15302de0bbca6190c50122052c00c815501ae) (q (ReplayFast.packedGroup 6 0xd3492282c5090e41842588a310ea212dc5fd83e308761f543f0898f285a160205dc07300620014025828f003e1b0436586b7012a0a3400c80070b6216e44918353076a49141cd83c70af622bc05f848720c205c42bc81490982038c05d80c3898626da05dc17d055a137418684cb0b122c941998a42809716dc002c04b12ba012c018840300e60a3c1468019003e27cc002835307460eac05d80c301b305bc08e40c3812a4f5c6b793c914be22fc4b640bb877200640038e1103d60dcc33680be800b01cc018808f012a100c025828f003e0e0c177828d00fa166c00c83b5069a0f1c00289bd0176056c247906106da02442e5906b0a06030c6b7841714be13dc0c48a61044e0634071875b035a0c22061ca07037222c43ad90a7218240240c680c3117902ee0e782c5060a109c1b789da800b0ed44f992eb05de198428983c70706006400382250e5202ec05f815b20c20db40d884d1016e239427c83a90d260b5c06c90d509ba0ec400240d982a207441b840bf8a9222aa05dc48f084e337c226816e809700c42018073051e0254047828d0032436c69b804b0a96123424884850ea24eec8178ddf017e0d4c49a8961041e087c6f680d91b9a4f3405d40d99a6e258486d876d20622cec42084b50212059422c40bf8bba00c42018073051e0a349998007017d02ee4ab843117f60ea452d80bb0d1902fe4cf81b70bf60f8c3eb872b0aea526c06c404b80e600c469b90db012a023c14680190096057405f835307460eac32a82ff09ce258477d862f279a083c2438956817f006403980311a6e057402590db051e023c14683b5069a4ccc00380bf06da10441fa80b709ed02fe2ee82c5133a289455b842d0b9634ea025c073006234dc86d85dd08060a3c047828d0b3600642d7815d050a0d4c09380bf0386123c20884f70862527459d804a824f023c2168127082204be06b84f6824f4c8412740bf812a023c00c8127091e104427b8431017e52741148b3b025e069c4204127800e006458982d9049e08bc17f8301025e4cf4093895b05be06ba142c01900e600c469b815d21b61774201828f069a1c84999929d000e1044162842d038715244ce81c3082650d20e1c43329362ada0aec5b5032e23240ae41a7822e1ed2018c0190062069c4ae82850d621aec2a583530772190c202869903850a1635886bb076a16c42988565080907ae0038c951c21069e14283530772069c15386b70d8200c40398019080a07ac1c794c3090e0a548bd833d0c5e16e40e1438f880a0d4c0d3807300320e3c14a917b039d0e3e35b83b90d821594365854d24a6464c00980150802235c2d887bd124507ae0038e11137e07aa153c031003d0a160d3803100e6007c1cd871f069a0ed414282a6858b272424a42a78d961adc20282950aca1534a619253232612542188013108e12e2142c289080a233c3c34277855a27ba0d3c03100e6007c4f9838f034e0d4c153854d080a00c400f83ab00e60064142829522f609dc94c93d309ee073a0d3d2eb05de0ed41a6866112c6153414a82c5080a1e1c0d382cf09f2106c94c438fa5d60bbc21384e707560ed41a6866112c615343dd42a7806225740a185bb258e0a9a1b4c0071c220eec112430d948a2c9c545833316690ab64768b6c854f00c400f83530f2e3732142c03100e6244c70842079eba2da20e8c18914c22a244b5863b0466130c0e88b5e83ab23fc5ca845d11f5069e3c3878d0529024e11d88cc806301cc2cd80190b6e0da420290db07da024c14a94c324a6464c0098015006218c40368819091a10c42b0838f1a0e100420b844912621c1c4ea8bb11a023734117849b0db61334254889d0f92298424f89fc8063069c039840501260a541b491930026005492994c30b5e16dc2ee859b003215846838353064e0cdc0ea82ff0a66289c2a9803111160b5c10c8211055a239411783950db604ba018c031002a166c9e48b11040e0eac1f98229050a0c34153812e86f71e7c8518ffd0ece3992153c4d90f3e39ac0898ecc850b04bc1428117023618843cf8e2c850b0a144dd8ef2825f27bc09789f0840f2c4ca5e8bfb098e0e5436d820683ab166c1d191cd1626125416384c70db607520d3c0730032024c14a83692326004c2028d07266634dc86d801524a616dc2cd83530696258410b820f279223946e6837b045e0b1c36d889d099a04be3e489e28127101404985cd2531024e03986070e0e0e7c202856d032e01e414484a507da436c69b8353137e45ec94c8aa3012612444c040938b6e166c1ff8631090a04bc21593cd0c0a37341bd852b058e069c79280931f1d069e25a812710360dc40c482df093e2cfa097c0190862014c4a981a7054e373409782c70db60dc440d43ff803218bc23f895b00a6037c1d5824e87f30064017849701c10e7e03984050512129486d8d3706d216bc00c8405091a120c2b1430da002426c69d90b085c328041fc42858b2a14e42ba883f108a1e143ee83eb11f9081e25f89ea83ab27c44f189eb0e1e27820e1c51305c1060695f828505ad01ce0078405030201cc35d86b106b20ed42b280190b6214c2039c07312ba060600780730386060497b801f06b21b2c1cf839b080a07542888e99088e0db20eac495239a07520f5c8c105b5070e0c080730032007c1ac83550d821adc1da856e8303) (ReplayFast.packedGroup 6 0x57a011ca6f000e16f453f80230f26185453e44118e9e20bc41e43ff804e173422c43dd87ba009c546800708ae2a143f58a83151e179454343dd951e001c375865315060a14a6f43c5804e26dc3898653107a184c541882900fa1e645378617050a4d821d8ca8b05be2a3438b845d136e168c50e83ed150e08dc280882d102a3c2c547437d88ba2a3416fca1d004e116454582df06fa2a1a16fc5cd26662a0c9b68027136e11342ff841714fa4fcc16f839525090df601384590b9a4ccc5418a8b136e08ec1f68a8f10ea301c08d9204850b0d343558a1c82d74c14079c00f025903c6007812d01e2003c1c18ae1091e0e940ad8243076a03040f68da10af205240a680f7004e0ec40b580f3078a504c1ee416b9466286c0df93f9146a46c451640f3846e149c0af850514e608143d640f1848604c41d2802911d6053407880f3072603dc07a8219091e056c1218027282e0ffc1e8837d0dce0a143a8816a87ff0e9401488eb029a03dc0788219048642f445443dd960a115c57a43c5929a2bda098c00f02610ec61d887171ca10ec657f871116010e96026804902590c0e1818305004a23420b5cae315be29bc70a816b15c10e7e020898287171bac369438587320f12166c28d001d01d6166807486f711cc2404071a8ae01c4143432f8c522eda185ca1d151629fc8198a8e854f0a9c5b34301967a115c5a142a79c862d0a0dcc713070901ee982807b0372037418594c3052a10ac06e82a7069a0cd49fb80f723520c0400383950a490c2ea61837b061506e6982807b009a037419782430af203d40dc867908090cbe06e807b009a009c08284fd17b60d4c1c5828923260d2c37486f10df237fc67e83ab072a0b141b68157065e2db40df8b6e87170d4c4b280dd009a2f6c51f802707164a4c1ca836d277e20ca1c5c3ab1146139449543858e2e2db21bfca8b148a2da448c8b26865f2d041978b66857f22fc1a940bba50e537203dc12d01ba0afc05d807b052a490c8bd824e857f02ec03d82bf06f728fc14a86c10d6e26341bd83a106a645ec3f3827127990dee51f82432432270215fc07b052a28fc05d82bf069a0cd4138833d114602c454d89530d850afe27e8a3f00f60a5405d835304860f2490c8cd3015e24bc35c86870e0610ba05dc07b057e02ec1bd8243069a0f4490c9207052a28fc373946d074a0dfa1bdc2bf00f631ea046c5f701190c2e01383ab25d6090c1a6921907090afe03d80bb049d0a9e1538352817702ec03d83ab054f48643c3407780ee060a0eac13d07ad070e4c98b4480f704b4a1f812d009e01ec0dcd1930a2e4a020b4c5f71da901ee03d812d009e0a240828a3f09fa464c28b8169058a06e411f843f19a625420dcd293072905a602791930a32145c51f8251004e001c67e8c5f02d208541ca815724de0e2c1c88b2e82d3001c67e83fd09fa28fc0138105135e00b40b2805502ae101411f8d9a82af0c2c541407b825a0944929851700f64a0410a83aa80f704b4929851b0a3214d41c1804f05120944082869509ca308467e8c5f092a119c51f84fd07fe037406a83a111461a240dc8157064e00bc02a807b07da12042508423057e075415381c302d213520e1c821104a1e143ed83e3213e3ff4a518e6482d30ec40b2816903860e7c2f5837b0bea156c7fe439f9cd6022484f42a7854e3c9a15fc02707fa0afc0b28b4f151a46fc1cf42bf804e041415f819f291e2d9c1ee8b5887ff090c1e480af19a60e3c21743b19e5a426c1d88e6687b344e489e90172276449c89a85ed07b10ff60138ce4838b071477743d787ae017439d43f38e96100215fc2bf1c790ec60b28088873f262c54542bf9e3e0afc7b1438f914e1c0c36641fb89d607ea1c2ca3f13710dce37586f30d9d0db66da927e8667016c73a431ba1820c4483641ad835a17b47b7430d804e11a2185c4ad15190c261818305002e1902180c42b0d5e46a2155c25300f200ba142c2ab14dd08a65dd822922ae14fc8aa42298a6e0c02016c285045200b4a4789330a8244fa016ce531d0a3964743855b005908a61149120860314e48ac42c59cc63fec02d8284857f3c6418d8f60845f08bc7b142a7a91e38d2142d0871cc624cc849422f863a4562114d11f1cfa404c18d904e83ab42ec84e8b211cd1074637486f126aa124c36741c3a142401c4418e6c837347ec31b8494836f0dbc1858e3683634fcc15f41ad9fde3dc418990e4834f1d7440a92f90bde3c2a049c85b0125049e42d8127046627fa0c6d02d15cd0626851831120cd05f67fb8311201105760028602824f216c0498a5282131c3428240c39cc639bc1888e5e817f416404f8eee81770d341d5404b96d6318c4f840058062100c00280730032012c05d854b0d8e1aec32180bf0b6214c40848353144e030c0184109806200641e8821107fa030e0b78734817f01cc01884910c861b1435d86c70a960a3c1468019000e16c40fa853106a649141e88d8304220ff40b7884121aa23540e480c28177012c0398031000a0a3c04a808f00fa006400f86b70d961b0405d85b10b7202fc1a9869912460424093815b133604740b88a1503aa2e6c60088bd0c4e184c3f18a58824f12540e7815712be327a084c095011e35bc5138a5f06020e1205fc00500e600c4047809500960a3c00f80bb0d961adc2a4828d0032))))) (q (q (q (ReplayFast.packedGroup 6 0x49541e281ed02ba00b41479266805b01342439255078a07b40ae83cb268a50fc0f093430a3614d40ad827b07a20244383802d0186019c0be831b0312016c2ad8da7291e00e43ea87df0fae1e1439f872b04da021c2bb865102f208cc042818a805b0f140f6804d02ba495413d837305aa4d349a2943f03de1b540a8802d071a2c340548b36805b0f140f781ed03c249540ae9359009a09ec1ae81d7090e00b41108077080900b692a83c503da057416a934d268a50fc0f786d502a207849ac83d10dce3464026827b06e60f2c9a18519003202b443e802f084a05bc02a83d9005a0ab41d8863b047613243e18b5485ab0b541e5c28924cd05761e2816d009a04bc243925505124d14a1f83c503de07b436a81e103ae4d0c29a835d13620f2c110815d1c22019c59d81b5066e0dca1e5c35d003201341e280ad06460f2c202412f878a0f2c92a829900320d740eb81e10c5a04ba1e5c3c501ae0d741e281d703c20bb400c84f6878b110492e427b869a499c51894c5069a09ec4b943b192920b8c5c0402b8faa1e1401543ad83de1b521bccda72141019e8499095212e40e4843908f1ff60f8c2ad8066845b00e4116406780ce1f521aec48f05f6326c06082b906fa0de41dd83b518ea0d7470883b086bb31d4a1980c105720de408283ad06ba0ec66a28d130622346a1aec2fb181a0d746ad8d4b19e246cca2e828f17d90d7617d86f70dde1b441d8835d0d461a94a618e1c8763303467b8d911ace46cca2e828f17e90d761ae83111a1d0d7660683b707760af41ae8b76875b0bec6068d352866341415e81051c123f84604800f051e35da1bec7010dde181a1bcd345138d03d607a8130833b02d40ce4377814250f21b9c1ab0c560de2199c3331c963f047da8c1d1ef90cce5de942d1cee34f4808430b80f60d6217eca17092a1dec20242f98666403a168c2d102d50b7603d829a85a30b7416880c1142e50fc17c8c8300f50be616882dd28ba1b0435b8359142e10142b2920e85bb50fc50b829b09ca0b7430882d1073a28ac56c802315ca225c56e42df853611e216eca17080a037416886c10d6e0b742b2920f07410b760828c0d05f635ec60e8bf085a3285c168889300f6490c1ac42d1942e0b4414d924309ca1274215840506ca4a6404c88c485a3139424e8a170a9a13fc14c842b109507160e28f62858300f4a34419b8a7a066c3af422b84561e8c7d8422ba19a0b041158d6125ee063401842c1a1b243b487594771ce600e4838822d8bda14dc17e850b292508ae50b8004831b0a3c03d41198e3e1c7482f40eb92f61bec08c4073831a2b4c07589cd15c64af456d845b15ce2b944ae863b00e6443a075c00f0456215c0c6905f15a62b8c4e680eb16fa2b6c22d8d93000a3862115c58f031a417c0758c44831b001c007812d085606349e6878d19f90636007812d04560c32075cae501d61c848c4859b00462b9c1cb863b004e27341168ae1031a0652075cae715c60bbc07582c1139a2b4c95e8adb08b64bdc57293bb0c7612aa160c0eb001e04b4115ca2b001e001c96e8243020a4bac571859b01ba10ac216802325160d940c6822b15b62b8470a87bf2052452482e91b31d2103ae0758243001e48642c793cd254903ae57392eb05de0d7c2a58ae30b36007c1cc8023139a2b8422e80eb15c90a161b98414834719ac5f140b9988a02e2010c35300420d6205cc0b903ed017e8418ec300be41d20cec37705a208920c7d43b26a6308a0bac13d006a15643f0880b05ba1de4a54847708122974221415f8a3a008a0abc3a912de0e8a095c51b0a2e11d2091d1fb28224e9a033c3db00cd0486013815c819f0eb417289a713ca277c4f489e102f208d427a81a31e75008e0118a1c812f09a48cb40818c62199a011ca8f1516057c5468023136e11745378be3106a1f441608a83050a02041b38a7e81032a2c537815f151a008c4db845d17c620d43e882c1150620bc3a788290f3208dc193879314fa130c09185c5249218540738c0b0102528c4a28120804729bc0678a8b11b6025c0ba8a8f0046090c14283cb29be0d9c3748a7f260a04ac673898501b60d1c3fc802e804705d45478a6f02be2a2c0118a830ca6055c67e826904e20c2a0bac15f151a033c545802308ae2a141d880f723164fca0afca8f05be2a2c0678a91150e04de11b864f0f11033e5378a8b026e2a0c0af80cf0fd6009c8ea415f826e2a0c38f8a8b00462a3c142815f124a0d9ca6f8a7f136e1e4c261415f804604dc5418a8b124a2a345f1882f0e9e20a43cc82850e3e1a5411b836729be29fc4db879314fa048c92484e1010217c483a4137951e2a2c38d8137019e025c0138a8d080a2a1c1f689a50bc904de5478a8b150e22344168e430e3608dc0bd864f031d048e53e84c324bd033e4db837d1515018e11a864f18a9008e50e8a8f1516001c0118a8d0b9a173c1ff8a85078a29f2011c007019e26dc576845d105e018c3a7802326e1033e1ee8a6e80c728741198a850bb229f407385cd151a001c2de88dd11b213bc5f190e3181620a441785710f321d3c924861500c6048c04f85830066016c06787950e821e14392819d04da0be43a64023800e08ec20891f7006603a438984ef0b7a237446c883d1c3620a405087990fee111402e8a1d0ca62a0c06787410f0a1c940ba8023026e) (ReplayFast.packedGroup 6 0x1dfc69d883f10863a940008785109a3384a2182bb033b15f462f41618bd62b8a09cca171c763d4409ac1291eb63c941168f5882533d147a88005020a285c71d81291ea60174a47853b1eb104a60028a171ea204a42a5813504023c1a09acf51000a285c71d80731e3a04148868c5b1e2e1f543ef91a70e920b04752842b1eaa475c21d92988253029471d810500f64bdc783910d1e2e489c1274125a1663b247cb903d022300f42a1818e819b28840668125080a03dc94c40cd824a4954052818d0531031e2a1853d217d029605294371a2d0296a1b86f70dde1bf41da80a506fa0da2052c027018e50cc0528c0d077633cc15e8d730bee2c5a063c0cd0dee1bbc37e83b5018e1c04377802703dd03360668a1706fa1bbc08840cd981a09a41dd83b5053200dc09489ce814b1bdc1db87010dde1bf41dd83b5014a34e46859433266a1804063c0cd06d1029669c8135018e30341db821304360eec1da82bd02722c3458783870712008c0528b1a8273031c6c84135818e0bec09a89c306ba30341db821304360eec1da82bd161a2c3c6c883870712008c0fd8b1a826b031c6c88c0d018e34e415e86f7076e1bbc1dd83b5268a2c3409a8b0f0da213ac0ce4135818e30341db83bb076a0af45878b0d16360e246c84111876a1bf437b8368819b285c09440c785f604440639345285a3302063c0c7018234e409a80cd198104d670b811128fe0c546ad41118222330464081351c2e522c1898d5a826b0444660831f1901044606380c11a7203366bd86f7076e1c0411186ef0dfa0ed4a3b8aeb07424a443008368818f34e460683b707760ae46248d5b2866342c15e87cd161902fe0038800817702fc05d9121265e4df411740bfa2aa0a2414790231d1a016c2ad80bf006a031c06682bb1f9e09aa066c11120b2031c1478e8d017e00d40ad82892046016c05d912101463bbc0e280cc8223031c1478e8d22aa0a24811855b00b6428415e86a105d5031e1478e8d05ea428205fcf6321420a3c74682890176448417d9343268a146c920818d001a3bbc088831121ae02440a582ad127e27bc31d92c513e102ee17d80c7037604e477780bf28ee3a3409a8289214204440b08f6326864d1428c924114ea06340db83ab091e49740a380ba836f28c44f782b70c7621ea0b0d0a1000e04e477780c703760bec0e3915302c21b241d583c912b10586a3b8e8d02723bbc09a90a10222031c17d818d02ca269a09ac0bf265e09847b18135248105162eb8358817f02fca3b8e8c817f04e4777803320b2093405f816120460a248508111036e09949168335228a435c1eb813b028a3d8c2439150836f058481190a1051204e477781110c06031c0dd81b703aa3d8c350880683ab0b4c14480c7037648cc028848f19d230841e383aa836f428496e86a10635058609c8eef2142455402d803320b204447e794ca8273031c0dd82fb22aa4954510804f05120a3c0c680e12142408c746800d0b5602cc02d855b1ec641648a3803502c204e2063c1d5051e3a34144902321424554063915914423bbc08883230046099c00a869d0f1652ac15d82b1056a0e746ef40c783aa42841478e8d0512408c17d8631031a031c777800d000e3d8c0db905905ae0af44ee82f5823645320dbd253026b29d418b90d6818f0bec0ea8631031a42841478e8d0512408c8aa81110646008c44f80c70142451c93589ef073a18ec4f840c78066156c02d824b018e1d043c2872529564ee409a82bb064e0bd40db90d6864700cc08880c120b202fca658745018d07560ea932f1ec507560ea90d704c20c5c92041d5a4aa3bbca3b826114ea416405f90a1049a00ec8aa8e8d0222031c3a087852996408c312922722a207548a240cd8e86033218dc60313ad0bf69358953097622e2041c11300661cfc3a48083001647b216ec45717c506761c3802281eb03d4945412784460672016c0f70059024e049812680e7009c03941038772040a16ac5370be90ace9028380855b1be4159427b8cf20a6a13cc35d12e907d62a581f484db3abca168ed883df001430041e1a586009c00c871d0d9a190c48b41d792e20d4a039c26d03ae07bc1dd81e1142e215c16e807283c30784136c1d705a1078642b81e104da10b40b5426da17242747cc8c5b0fbe1e0c50b869b1cd1078626381e104ab32fc91141e1898e4bac17781ef03c2075c50b8405025a10ac22892e507e60bf210ed1790a6609e418341efa79a05aa0f0c8a10b1e4f3450b92f52521075e50b854b0286087412a81d7025a4f3465f8a3f0b92237a0ebc54b02861aec35894490f8a08941af8569080906468d387d51b1d06260c88b2882bf13ac8bf415da32e15b49eb40319eea3d940188e4502ba5304788403180623ddc0af8f3480633d94018942d1e2100c6a1f8f4f02ba04b4018417d8a7605f20afc15f1ee905f6404948e82bf08b47b2415da3de0a3c7a7412f8226523207fc1fd02bd030e52d80b1086102a633a84c9130d021610c821103ed01de1d083a9076a2252033c1fd00450136276835d03c2075c00c80d7009a0c8c24781ed26b20efc2024055899e101a016c01906ba084410f80ad01fe13dc35f4021a5320d12006c01906ba013492a93430a3200b42d580b118be075c0f08075025e0a3c02a83cf005e5014006802080ab00b40b685aa805b)) (q (ReplayFast.packedGroup 6 0x1a243bb40e389d601a405a93ad04e24a1c1ef839d115d033e09280eb073a033c0f684eb0616006421b926b0cda1b5a067d245024a03ac1ce838300d213ac05a830b019e12548e687550325033e28c851b060a154412e81d5257a1b5c48480e30432087c0ac809d02de11f46dd82a7019e2d0458f836714790496075839d09d602d44578275049202d4075839d115e09cc18580190cda093a075c4eb0616007c36a4069831605340e98069024a03ac05a924509d6308414282111d760b6a142c1f7034a0a3472d418b83a6491418581f11c220e7409280eb0316073a0f8c5b7097a1052034c1d3073a01a40c5d1cd01d60fba034c12501d6073c034818b024a03ac18592451c2204040b78cde80d3074c0c5812501d602d4185924500d20d4c19b81eb039d074e0a692c4831716dc38e828503a618020afc5eb00720b52092c14d258a0e742759287016a0a240759245024a34041a98315069504960a692c5073a13ac94380b501d60c2c00c9245009e049406bc0d7057d04961448495239a5372088c16f024903ae0a684eb018a10e205ac111029a4914088830b031604440f8815f073a02d407582e1061d057e170815f03e10b8608880eb265e0c2c92281ed03160fa20f8c0eb061601340f8924506160b8418d80eb061f4cbc0dd8f8d210a3b0c81b8547013e0c3a18dd05f257e0d8a170c11101d64cbc1858019248a163c18d868924620e740a583e920be001c08c85b305c10c6e08880eb265e0c2c92281bb176e026c0c58d091d860c3e0e09074816b02d45db41f186160014088c111248a0d62088d2c501d60314997830b0d2a06ec1ce81f102323e3484290831d8600f42a38111206e49ac83c8377235d07c6922830b01d603141ce81f1061e06ec610932f063623141b18437257a03e41c7431b8dae0d8c02f430f83e2231a15cc005069103ae075839d06160064922830f20be0d8c003811919761adc15c82a5115e23bc2b5832e862b47341f7430fa48a03ac1ce84e906b2072e4aa809c81d74b1497b80eb061649140c5c5b720bd05361858004818b07b41d64097a2263efc18a90c881171c4c4d3823702f219440458097105a474426380c513e249140118165031639543ac86310f5e184482580ec818b47442638327152a132401189e9070a303c4f040978e2608dc192408b93c6025c4f88713046e0c943e5882d240a2234045871d0b6e32ea04bc65106c1022e4f68e1102de025c44c406f9022022c3f6806f029a1e9a045c7f3018a100c1f8406f81162884037414d8a7600e41f587df0f061a6a062c8110116031450b87ed0a760fdc3f087d518b64a8419140c590221fcc01c80c50fca1f843f887d5011613d427883eb0a121504206831b0ec5022e037808b102e124c0458817102201bc27884f325e21d8c0a687712986122c3d385f918b61f5440584710c1649420a6c7c71022022c40b877300de13c427781cb09a620943ed8c5b268a1e9a045c06f011617e42448773102200fc27884ef0f8e071c26988250931022e3b988110c36203439787f110461f6c1f3876309e213bc6258649084e30543e3406f9022022c271806f0ec614fc1878773029a1e9c0228344829b022c187877300de1d8c271814d0fe600e429f8345868a0faa0a6c30f0ee6022c271806f0ec6053440b91c9068b1f548d38c8b085219220a6c30f0ee6285c006408b89c601bc3b1853f061e1dcc3e38811195a351c2fc8821104a469c3ed8c8b07d6316c8e4864900721e9c40b80b30fe60944006814d0116003a187c06f09c61d8c1a287c70d3e0c3c408434589c601bc3b18345090617e21a2c811007e3332037c4e300de20442a287730cae192421387c70fda13c427788730fbe1f6c3c1882509a6071c40b94c3178e1e9a187c4f109de487c439406f89c60c3c21587b90c92204403791a70faa472462d881729861e9a191c7a7001a205a18dc42b0c910c3e9e684f509e210ac2288b4b197e10b497240c589ea13cc06241ab83560e640fc430b942e2eb217dca2126090bd61218a17242d05d611b817b0c9e1c4477a86e5264e20b4414805d10da1fdc0bd864f046e1b94536871127da1edc29393270c1e15cc01a8175184d06be0d789e285db001c36b8e1085c3248c17041cd84ea07320c9c921032600c4189822a83270c540c942eb82ca0002052c0a50615076605281d8831b02940c6407b814a01ea160c0a506f509fe052827e857302942d6414f814a053a15ac0a512c501a60528068855b02942c842a5814a2252132c0a51195098e0528958849f02941fa424d814a171a117c0a50ac9089e052857a844b029426f4223814a144a057c0a5015d0886052846c843702942354213814a334a104c0a505d9081605282268403029411241fb814a08820f7c02901ae037c06e81ef20be23120f7c5b50b5e00dc20280790ada4634194853283ab311446341cd8f4a118a0e2c0a5041106de2a68005053504e61878311006101fe0b2807f17e6081403e91c5039904d695986a88257263414c4129851204ac13140019ea204e40948f5b026a38ec0008f591eae17ac0db8ea5038a0a2c7928117063506de0db81c5a85a3c1a0dbc1351c760004145925480033c940948f5b1eb217b478b854100023c749a7883f23461e1415240019eb23c9478b855b02523d6c2f68541269e) (q (ReplayFast.packedGroup 6 0x21c08f40f581e60ebc04c80f1139a2b84576882908ba2b9438880b50bc6179c37140f395ca193c56e40f180fe03cc5728ae101e201fc9218ae7001e06fc01180dd112103ce5158ae500fe090c07980f7026103ce57080990bba2b6c70a82dd046e0e0c04c85dd01e6030407a8d9d1056218c90e882d10da1d743c883c3004600b457340f58f6e2b7204cc07f15c61c84690407f94560464013893915c2026403f871715ca17dc07a830127ae0fb43568b3e81eb04640138ae100fe28ac38b813480ff0464013800f12724fc40118b4316da1c5403f8a2a813304640138a2b12720264091827d02ba2d0c5b6871501ea009c5a1823f02490576570871715b204640138a2b026b003c49c93f1024b01fc011412382322b8404c826915ca40cc56a4119a0be180c08c836302ba191c0914119800a417c1b18119001e1e3401b4119a0be049409183630232065c09a80070856109c0b0862903022fec3b5926a82c3001c9de816105fe4bdc59d83a30a450586010814d801e101209ad3d708a2100c2158e2513990496690905e8247417c1b1936f0c06003c1ac8861139a37841c1850f287e07ba088c47d07f10086200856900410426084870d026901ce03992dc803b0074296410d8116277a07ec9ef13be022c4f540558c7e015450784cb142503e6034924301f2153c50b80e281f3250c50b80692486038e8bd892c80d301a407180f91442041407e806306720d0450b833281fb1af436480e30d661b1c03480f91442191450b862304ae19bc46f80fd066a0a542028359045e483a07eca1709fa1be40138349131a1452071c6c701c501a603480f98d921b1c21c40698c460c1c00b944104ce0e6c1b7839d0d92048c8c186c70706030403483530046009c14181651e923c8c7a685f3061a2db40c48b4281c701a46e140d995c2161457240698c8a188c0168441060e47e436486bd0d66095c217863900d2248c912840480d3095c1568a670809011ea168f9c805b011c016830b248a0d6406c806920f50366427905e80d3420c840860302c1011e03486c70d8a011c24881fc808f00b400780690d8e011c922814d03dd011e016937d00d100b603480470d8a1b1c0169345024900b6023830b248a0434071802d000a05fa016c0f9021a01a402386c70d8a0c2c92287ff0b6e07fc01680d881f301a402386c70d8a0c2c00c811101f203f427b87fe8223043407180690616006447c86d6821b0c2c03480470d8a1b1c8bf8111021a49140b3817f8b6e0bb4462416780321a641a9411180d2190c03480470d621aec10082230d8e1b140fe810d26b628a48c0854b0616006492285330ace0a4ca058352821b01a402386c70d8a46040fe854b061600642c7810d0c46460c1af81f51166159c15c410d808e01a436386b10d760c2c00c9231065a043447c8200821b163c2a586f90c3a07341af4103800a0a4a071c069008e152c35886bb248a4f3465f92310c460d7c13a84af06a60a4a037c06f0e99035e037810c819f01bc10540c580de1dba05ac06f106d018e35e86b30401011e05a804700d2190c32284eb061649140498631018a0acc3e78831019e22340e1816700c62d5a067c01902de4b5c510842f118a10645138352818b024c318809d9682278c5a1809d168902d61858047248a384403486430c8a006405a80c502de11440ef93d6818b0c2c526924500d236ec04986310f8603143f18b58818b0c2c4f340b5a48a01a4023830b1b76024c3188b4113c62d0c04ec45d069d011e023841480bf0a6c4d58294808f01a41858019008e17542e88530808f01a402f8a21008e001c462405f808e001c34a81bb00be0a4c275881f2472370483a9083206e3b0c2e5818e80bf011c0348007037609bc1338299002a2a6c02f40478df201a4922804709d6207c1a9809d268a0a241338d01002e3cf204ec4eb103e01a4185864503c2011c34a81bb000e0442023c4eb00d20c2c00c88f90716079c0ed806914420c2c0238295013a0a02023c38b03ce0c2c0ed9245008e0824112801901ad027614a8761015e040a034c4eb013a16dc06280cf013a05fc18a80c50616033c9228e1100d2073a04ec069018a033c18592450daa30841ce84151c2202748e681ce813b031424a4069818a033c034830b248a038c05a86d518420e7420a83091c22027205ac0cf01c601a405a818b0d821adc9bc937b002604ac143829883170314092c54d24a607f2071c0c5019e038c092817fa6b60e749e681fc824b0314071854d00d250fc9bc8d01002e0fbc8e68347068619742c6812481c7031403486d5250e0e7407192530a36013c18a834712e605fc0598495024b47d424040e39a0225541a340c5819e01a41859245037607c470880e30daa03141ce81250562017a092d245061601a406781f11c222312088c43524d60442075c39312e5038e09294c3019e03ac99a80e300d202d4185801907f613dc0ec829a824b07c4185801e81d707c4185839d003d038e067830b248a07c4708806920f60c2c0b740cf89d601a405a80cf0dd630842e9849d01d6038c9d5940304e202e4a61829281c713ac06786eb01d601a461080b5024a001c0718292824b01a40678007016a09cc16984eb0dd603ac24e824f0395038ea6183090139033e27580e3019e049496191f2824b038c2db80ce81d7) (ReplayFast.packedGroup 6 0x314400f40d3805a078c0f2824108620bf40da8b3b0a4502c6110847a815713944a54091874600b41d04063a986018c97582ef1c22000c01480ab0cda0242055d4c3016200142488202812307ac4938091000a4312031c0031c2202ac13880628157001c058891f029602aa031c5b1298600b47088003000e02c40148bdb015609d429883532189017e02f806281a3087c48a40bf845e14c2058c00300a2012414d80b10173124403d40b18162012402880030536075c0908e10813b027470840b180060144024829b074a02c400280be81630024001834d00a2012400981a905cd023613b81011cba04341718a371dfe2c2a01ec08d008a00f4775408d8e323f4a020c169011900ee1cf80411d6600ec784408ba0f2475c81b407581a61de202cc02716d90026001809d069a002403a8291020203440458b6914920164198802280b3000c039834d1656001c5c48a810482139c02c8b3905e602c4084811d000a037c485802f03f20f24113822b04c6377c0d680b909921b5c5b1821f0221047654081f72656255c0fe8a5f00a60a240d24109950200546aa89568163001c5c48073150219b427b86d70162001405e843680b32a041cc81b309ee0162045c1010522022c51c8b27046e068c0df87890bda008c36e810908aa0e3426384c9163a0e14592408b852201cc328808b023a1ebc402411d948a081c07682f112ce0dfa045c651011620f471f89f882032d9c1958b6c81a30a44039863b13de2da45958a4904760344416875d0f662d6c953889a81a32da4385850480eb000c04e8009069a01cc9e5816f12d6465c14480750c76292c5968b6f16d608dc068407580e605bc8cb8003000a0274003810123164af45be93cb00120d3408e843900ea016408d81b102d1046e5b389ed148e2ca408d89d2823b139c246848f00463fb488c8030813b01cc04e8dba823300b412d409d80e60274004825a81ef03dc4ef409d80e6294431d809d0b52279c1728b58813b278c11d809c80d339045234009a6de01a48cb8009005a01cc0b78a510372008c0a988350fa20b0c59f8a3d02ca149a034c0091d76000a004ca8100061c7c0048069023209d4144855112d1046638f8007001201a46c182d705b622ec093406980e60012004c71f0006001c11080690d8e152c1e88d83042209d40044069800e000c5c4871f069a00b4039811907a2360c10882cd05121b5c0348441170e21ac2cb84e526a901a6003871f07a2084436b80031b0609d40348a81055e14c2034c003000e1c7c6c1827507a2083c1068a810a621c7c28c868500d2080492581d10912014c47041198d92001c031839b0e3e0884001834d0232075429086608233000c003871f04420d34003806300060b5c13a866081b3058c4f740738006001c4788cfd00e60b3490c835280e7000c50b807305360bec0014073800e33f413480d9003604640398027262a291c5a18b6d1ad60e0c94940d980064c3c001800711e20d4c50b800700e6009c9f88023262a036208cc007000623c459582f5142e001c00188f11646001c00188f1164e28e458f8235004e2ca44868911020a193c0ba85f727e238cc70540f7963e0b9459440f3a4aa28840c6406782b6131c0e38066814b03cc08e80a5216103ce08e8119001d029684d8e67080a41ec0528f2d01e618c44be8da70fbe1cfc3ea880b0f0a00e41ea82f1132a03dc80090ad0496048c02d94ab027a470ca2f89330e4a021c0738233034103de8fd8995064e528c80040f3a16a1234510811e814b077483d8051090e42b484d8e671b4e1f54405840504a218c424790af01e62f6c518925d0a2241a40a38ccb027e0c4425090a9211a367c224824d078e029412240f3a136399c01c907b00a2121c856860f1b4e1f6c412848f215e03dc43281bb005a03cc26b812520d204a480081231dfe5052092c16d062242346d092d682471cdc6d3411f823e42d4764803b21360c5c2a288730faa1e1421c859b25ee29c41479001081e399c8588d3b282a5234a5194ab0cca06141b58d5c823f36b4096848d000a10e208cc28f20f503de34f9379216503d611081c481e70014078ca17004e03c44ae807a81e3285c013840525d6483c1ac40e9880a1e34a2b40d996ce2d0c48e8b6e81a7192c33986330e1202d495140c58c1a1572034c8192882230c03484b28133034c45e408d811a42e2040c27f029d01967a48f4700ca3d2c2fb8f2280cb019471c80811e9a3c8c001942d1e0a0a2c0628f4a80cb02040328f4c81030264751943f010102667a580e9013203647a640e99c72044c0be40d981b238e41168f2281b3166c50b8f230c064e62062cf470bd63c542ad80c50efe3a8a062cf150ab63d1c2f58f231c92358c42182bb057a213478d819d288502667a3937b010350b4782407f82ee0d0a032cf23045a3d2a02cc2410355000e04c85dd01e22b4c03f800700062b5c0328ae70d120162032c09901e22734570845d04762b9431d80d880b31c7c435839b0402360c8b5834106a9000e04c80f1139a2b842ee845d04762b9447a807f075e03cc07a86df0cf619dc33f867d15ce2b7c016871f0046066456e80030b36367404088a680072b7c576882f0e9e20a43fb883508ba08ec47988f70e2201642b9857111ae1de456d873901d24bcc62380c50eca1fd403280030142)))) (q (q (ReplayFast.packedGroup 6 0x15601d85dd0096019402a90fb285a3f7475a83e51f8101562ee8055285a066c88040558bba3f043d48fb480970424a168fdb1fce16647864049a0360014202800f0526023c01380110b5e16dc2da801900961c841e98c511a46030c0748d21041a083c0ab8a65128201241a1404b8b6e009c2cd809308de012c3e481ae8027001414d8c890026109c09284048027001414d8c89053216bc2db85b5004e00648c994c3080a004c2b6853300aa01fc6288d23017e45e40ab407f87560e5400090f300ce3b5a02ac5b5000a0a6414d84050ada464c0098c890862015420b840080ab001414d8c8912de530c0fe80851a0216d48c980150862101414c8bfb00a2515c95f8027000a16dc1ba81fb048a06ec287837120fe3b7488490ff037a4442028c4490836109c01380190b9a4e042d785b5000a00dc2b6853300f216dc533832900fe085c107833f1c0601542518df500a21b9c36c8b7c80a3109c2d785b5004e006400280370ada14cc2db8265016208e402883a32189015600285af0b6a009c00c80370ada14cc03c8329084e01fc10782171c0616dc999888b020203641d182c70db60154879407f8b5e16d40138019000a00dc2b6853300f201fc1a1862305fe125412a89a105360d5a092c4310b5e16d40138019000a00dc2b6853300f216dc24684e70802341c3c686050c124ccc10c80d9074e0b1c36d904921f243bc76b889d0c7a3432090c42b1912001416f8036823f0ba47b4411d921e40ca08dca170171045632182ee80c745ac03141119dfa0292086ca1700210426084914d000a43f2084c59b014a452c301801c82074c545274101a79a209a07fc1091c45008e00480231c2103ee0048c5e8133045407d8098816702cc23240fb82ca0192078c5f3005d03a699992a90fa503668bc868c81af04344f740d3872e0baa011c003001200bc011834d1cba036422e808c81871c8434540bf80f21c84303829f255200843e940958992178203bc5190a5216341d940298b861c5c70d40058036001200ec5ed005d006e00d816b01ba02541d5801b004e0254391816b01ba10ac50b80bf020a00a400e811101d20a5c80a8076803b00a401380950a3e05ac06a80db085a285c20280bf130a030c37c8349068e007415583930f81030e04a8a1702d60374215801b080a0d9494c8395142e02fc082829900060b1203bd0ef1cea0be46bc948e8037285c20280bf004e006c03b40bf81e2025601482d080ef4bac907402980ee1b1c01486b10d76285c2d880bf080901de013895c80af015c5b78b6716da1c4c5ac8a47046e18ec24f85ef0f61015e03b8b4300ae2d845b68a4716ce2d643898237034e20b4662802d004501de5b38b6d148e08dc5ac802f240a069c3e5405796ce2db43898b59148e05ec1a892450046059482d85270eb2015c4098f0b07da016650b840480af02ac0b7402f96ce291c04a805900ae008c0168b6f00060d449338241245e2db41c183990dd21b9c3c78b370992303c5b08b29222a107c1e68ce71c0600ba02cc057004600b45b7800306a201dc5a1834d16da040431d82150235015e0018231018627b452380d300ee2d0c02c834d0e26285c594807b02ca015a069c0c313da291c04a8059098a006c1c18b6f099e1e3a061ca47012a034c2678b6f16b205ec0b280c3098e08c45b681b92906035c3188611166d030e06984cb16c2133c5b781050006001c1c1807716862db48b580c309b60d34318811a81a715fc08281bb16da0554416875d20b502565a18077812a0ef407f802309962d8403b807301f6002426382a701a60724a08848700c901de04a83bd01fe008c2658b61098e08f438d8e1100ee040c1e087cb16da069c5ac41038706220406940ff805a2dbc2648b61005a2dbc1a882151c2203ec5b68a47026e2d6207dd2ed02dd025699f809528a1034e1de8aa1166e00b41c48b6e812b4cfc01680d280e3101400880fb0b1a10140078427085616ec2a692eb000a040c04780950032114c1088957043e35bc52f93d7052601c408e8e11075603fa08ec3d30dd21f0477d410381f616342dd854d000a001c53240fb800a006420e844f089a086410880fb0df21bac00f8103023a047c21688e518fd047e227821f042211842188279092a327c0c94103889a007c22780fb043e084410c891b27ae047c365810304f210c2081c6cb25961be40028495193e05341a3821b0205047e36588e308ca10c208ec54d0569044697582ef0a9a198415a410981ba013207ac31d1e41037e09c81728103020418340d38722008a022c039008a391a061c34d020101a603b806880cf030403340b78d7603d204bc0391a750076009801c80ef01cc1fe404984a60872008c04926f2003c047840300ee121c00280190922123c27b816d009a025c3fd93791ade10c406180b7118a4de40168007121200444b785db1cf209b451d863b022e27c2008c01f05de0bb41cc8010812f026c2a481bb048e070429740778092121c002800f02e212442888a3117b6123c0a484030cb24de403b82110542025c6fa85b707560e542914097946219642888019003e102c003809701a60a9435b86c10d3222a49eb859281a70ea4a0881b080ef121c9bc8393003200bc10280d3091e12440a4824501be01dc003840a80ef10c422988a926621bc4a08807681bf) (q (ReplayFast.packedGroup 6 0x9a410c821107a61b9c012863b16a22da401488e9010900960028a3b0a9a50fc0308878803b02340088005003a009403693ab257a019c0138eff00d10176008895d011a00140a1885700ba007c03a810d032501d600882ef06de1ccc45a87930609014e008895d000a01d4029885714ca0044046807500a6050c086805c80eb0134008943f12ba00145324053814a00444ae82ef011a001404780750876006491b854d2986014c20990750322022a047c0052109023697b800300e30014462401980e200642c5408595da08ec416875d010a023408e8b2501522cb2046cb6301522dc2042ca4b0152290a041c69503760ea2035c19f00d63cc2040c70505b2052c07f406b80d6029203fc0c70ebd012e02390a08037006c025407d803603f203dc01b01ad01de00d80988033006403b40798036027203ac01b116101c600d807080e7006c72e406d80362942033c01b01ed019600d808c80c70064055405f8036129a02ec01b036d013600d804c801b006c006401f8036007a02cc01b02a1015600d85a480a700640ef40498032248a01fc0190d31009e00d816e804b006c708401d803636ea00cc01900370c2c0128a170036007403d816b01e6009c1d580f901aa28fc14a88a31536017a013ca17243209ec202402582d6009c00d80f3142e007403d8025048648641a69243147e0a54036821a804f006c50b80b90039009600d816b01e6285c00e8295147e13f406a80db00b20aac01280e302b1009600d8a17003a121403d401d804a090c0138057003a2b8422b8a1709fa28fc1098ada804b0d6400dc01b004a0074013803f021500ee7ce937d218500ae024804f24a6146c028925521d2038422085ab015a00ac4518245010100ae070844123f20f1c1a68062804701249298051004600ac92a834d0a3650fc0068a21007643047988053062e07cc8368441060d00ee028925500560d341e38023109251dca1f8a2104520124006804f00ca015402e824b0ab600c48518e6f1112383c663803b0fa901960f980e123f21104031c183015d0176424943f00aa156c02e863b0841017602e80ba80571a540118051109251dca1f8a21045252540298055005602ec851805d8d3e427202ad00720121a7c8014053a17e430434f90b88057092c1f187dd0faa0f542ad8cc7084200ec31987750b3a00ac736403b87aa430c6a185df0075008e02892530a32322407d8023000e3224017805110924954a1f804914420b5c52a834d04ee18ec7f6808c8047001c028884924a61464644804900a60b5c0a8802d00450146a1f8c8900a24c5401740539912013c024947d023216aa028c049001a01949298519287e32240278a21210641d4021805128fa014c059923b0faa469c045843b01320292029d08500ca07cc1cc831712aa418a028d07507aa01240068a21210a50fc841908100ca08a402780511cc221bc18b87d50fb61f5c83188550e56008481b858300a607cc4e8907f110e16842b886350ab9014ea1f9083009e01240068a2101220d6c028907500ca4214730831720c6008481b8583045221bc3eb872b0fb621543ea91a72346495414c826900860f5484083ab01c202cc34a809b01160b5444382a90bd2198c2b880c501dd0146024800d00ca41d4021943f2106420492a828b1ff200de01b80a48097054431d82768093009c50b801d0036012434a812d01e600fc02590812106057c730404ba20603c483a403fa30a00ba00ec01d007e00140128111007e285c079812c803b01442a18259007e00140128a17004e04140258053014a01cc717801d10fe01748ad877d023d014e12c8a17014a0a540014051807e001402880532055014601f800500963dac18c9131063e458c18990df01f2457c50b8e95020a0144151915c80a700fc002915f0a7a285c74a81051a79014601f8a170efa48649f883aa809700fc052811b0005012650b812d142e03740669207075500fe01280a500364c5201dc59d00e900de2f58d3a804b009c02b4001a23e0094024913f000250fc7734001800244a4849912f223e012489f8011018200fc08b80a10862032c272874110ae468c8d3905123ae04cc21d843d057a449494c90188003424c024913f0a9a00ec01b858d0856109c77391390022019c2dd80630001012684980150b360db4017403b806e0124773800d223e00ec51091408093030402480051af90126002913f009245046d68e85223e150470687df0fb221343a4913f225e0db42d3808301a63d9a024d11f0077000402490f500963a142a2803a80930004024804b863e3f32024d47721e900ee88f912f062e434c61290190596424a01bd11f020a00dc80c8a171d0a006c6e8913e806f285c742807d223e44bc00d913f080a041494c843b06da203a012d42d1f99008653a9192802b0044301401380221534a5f401180224bdc008937b002500460028011246e16bc2da802700320044002800f006e15b429984a30b9e463403c8049007634dc0928025002a012c15b82ff00a20082025c00f000a07a401b402581d6009405e8908807700442d785b5004e0064002803b0096003c01b84a300a615b403c918d0b9e14cc1948025121202f4092404b80760044024c00f024100ee0088005246d004601385dd000a1014008804b0092109c215803b00aa41dc84087a920e9) (ReplayFast.packedGroup 5 0x5c0028c25001600dc804401180320074178801107060cec12c90a3218214ec0188043003649540289477051239bc804832129b6048c37094148037410c2c190a300863b4400d809f29b252e40e08677038e378c8c3925a803b0044821803104564214002800b0b06428c860853b00860074768801b013e53641ad8083038100760189085067651dc73780050016004482190a3218214ec1ea88492012156c95081230faa0bdc2ae401ba1461c9c7684011867600c4008822b0276421414e833b2146430429d803100860f540029477001639bc00d90090496016c9508d3b29b652341f087d50bbe17a411987850e4a048ca5580e5064a1e6c164401b86760a24428825f184a0cf406882cf02890066003800a802f05cc06f80f50455002e8508047002e39b400584fb2105005e005804b210646ac803800b0096003476790bf214225dc00b948c801742fc0058977003642841ea90831e6639b401a92a10faa1e1400c90c3063e3e7400f906f184a401c125805b29b6528ca558017282a0c9c15d80e71d9e061c00e80a300de1c940539040803f3ccc00c83172185006631889770036428479992a10fbe1cfc3ea878500160f5473680351a7e00647ce801f200e092c02d94db012e528ca558017010e1c4419386510576039c7678185030e007433480a30e4a21c482080a7019d007e84180191f3a18c4144803a803350b4850400b803639b40058f9d00321a6a005d083003e0a2400592551d9d002e00d8e6d12ee4284799948f0112002c064401f92ee006c8508e6d291a401a00ec13d027642dc8fd906e8037003c00e801b1f3a3ccc3ef878300fd00761479082803742847998043217e25dc1f540198f021f741bc40178ab6041c08781130066016c1258d3f12ee42841ea91d910de34ec1f087110faa1e14a51826b02f24ea442c885f0f66033c07681412959004e1478a2280230dbc18182b114ea09843c98090800f001c00b8070800f004c2d8800509ca16e40088007002e023414980b7003e1b0435b82a500922634330807d04ca0134086850e802f02340098011000a0064009808d0022007c36594c30d82005c00382650d6e08042a6800500c204ac01f8660802f0294a61943f011a004c00d8011003e1b2c24a86c10862004c002854d005a004403b806300c2464c2028017088e0b0200dc011000a006608a81c50541004e02e801100a600bc4ae808d000a166c00f8383003a006495e923700e6016400d943f0026131c27380550329007602980050022009c00e801b12ba443a00ec01100a6009c4ae805d003a007c1c1802f000e0234002859b27560b5c36b807d0522))) (q (ReplayFast.packedGroup 4 0x17dc0044005801e0014146828f00160424052942d1b7a00347f38f81007a34ea005c0050022002c00d801280230a3c0028dbd002900360848403001a3f6c7f380a50f52001c77e400d8072393c006849124290036008800d02220014a0e40118022121c7f14011800e3fac30784031fd23f9c7ed810907aa15646d987d50102157402f8f88801b00540524001800e005c527801d213e0044002800b014a150400e8e6b0002007c1448019002d000605280050016150443787db104a00e4510800d109243047989005062e5234836802108ba0c74000802b004606ec0f984d7008100860068f31218200140058021063a0002010c04f004600842af8583207d007e7358ecd025e401200ccc25000a02948b6800b0bd646ac9be806b062e4302008c0050016029420280191c8e3e447cd80450bd6025c7bc8f9b000a002c7c8923b0fae1cac2f582d50022141c31d84911f3d006600c801d800a002c052801b8bd6005a008c005001617ac91d82d50f3e1f543eb850d0aae1554405872b1006141c31d87090cd2004443888691062121494c843b0b0e117c11d91d1012a1a5c05a8c6508ee34ba00cd42d213d005600a802e802f005402b40098bd6002a001c0150006015c004807900e60d3403d845d00c9004619d90a3218200c402180111396) (q (ReplayFast.packedGroup 1 0x5a000c001000a005c081937b000e002400b942d00160422004c017000a3eec00680070011003600680071fe500367f385f31f35002e350909f0013) (ReplayFast.packedGroup 0 0x500060002002c0070206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35584 : (runProg 6 (evenMask 217) (s35584,get4 s35584 0) p35584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h28 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R (R Z7313 u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4856,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1817 u107 107),Z5999,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6667,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z152,Z3879,(R (R (R Z7509 u28 28) u88 88) u116 116),Z152⟩,⟨Z965,(R (R Z5076 u22 22) u86 86),Z965,Z965⟩,⟨(R Z2135 u107 107),(R Z6158 u116 116),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3149,(R Z6832 u104 104),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z346 79),(R Z4236 u20 20),(R (R (R Z7649 u28 28) u98 98) u116 116),(R u79 Z346 79)⟩,⟨Z1277,(R (R (R Z5308 u20 20) u112 112) u124 124),Z1277,Z1277⟩,⟨(R Z2477 u44 44),Z6316,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R Z7039 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4682 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5647 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R Z6492 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z7181 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R (R Z7359 u98 98) u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z4913 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1907 102),Z6040,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2946 113),Z6713,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3988 u22 22) u86 86),(R (R Z7529 u88 88) u98 98),(R u1 Z201 1)⟩,⟨Z1039,Z5135,Z1039,Z1039⟩,⟨Z2295,Z6192,Z2295,Z2295⟩,⟨Z3195,(R Z6887 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z377,(R (R Z4282 u22 22) u86 86),(R Z7695 u98 98),Z377⟩,⟨(R (R u26 Z1310 26) u28 28),(R (R Z5344 u22 22) u86 86),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u113 Z2530 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7082 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4732 u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5750 u124 124),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2774 u38 38),(R Z6539 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3545,(R Z7215 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R Z7409 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z787 79),(R (R (R (R Z4946 u22 22) u76 76) u86 86) u107 107),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1983,(R Z6075 u104 104),Z1983,Z1983⟩,⟨(R Z2986 u42 42),(R Z6745 u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,(R Z4078 u76 76),(R (R Z7565 u88 88) u116 116),Z247⟩,⟨Z1133,Z5184,Z1133,Z1133⟩,⟨Z2344,(R Z6222 u116 116),Z2344,Z2344⟩,⟨Z3218,(R Z6946 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4307 u22 22) u86 86) u124 124),(R Z7731 u116 116),(R u1 Z423 1)⟩,⟨Z1382,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2547 49),(R Z6396 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z7104 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z682,(R Z4762 u107 107),Z682,Z682⟩,⟨(R Z1629 u28 28),(R Z5863 u112 112),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z2811 63),(R Z6566 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R (R Z7235 u28 28) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R Z7487 u116 116),(R u1 Z101 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5050 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6111,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z6794 u28 28) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z294 u86 86),Z4132,(R Z7617 u104 104),(R Z294 u86 86)⟩,⟨Z1191,(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),Z1191,Z1191⟩,⟨(R u102 Z2383 102),Z6264,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),(R Z6981 u28 28),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4498 u112 112),(R (R Z7831 u104 104) u116 116),(R u26 Z465 26)⟩,⟨Z1465,(R (R Z5409 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2609 49),Z6446,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R (R Z7134 u98 98) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z708,(R (R Z4787 u22 22) u86 86),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2862,(R Z6619 u116 116),Z2862,Z2862⟩,⟨Z3642,(R Z7265 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R Z7319 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z735 15),Z4882,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z6014,Z1885,Z1885⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6690 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3883,(R Z7513 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z998,(R (R Z5083 u22 22) u86 86),Z998,Z998⟩,⟨(R u106 Z2168 106),Z6164,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3154 127),Z6838,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z356,(R (R Z4254 u22 22) u86 86),(R (R Z7669 u28 28) u104 104),Z356⟩,⟨(R Z1286 u90 90),(R (R Z5312 u20 20) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2510 49),Z6336,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z7043 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4696 u112 112),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1504,(R Z5661 u124 124),Z1504,Z1504⟩,⟨(R u113 Z2727 113),Z6504,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R Z7195 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7379 u104 104),(R u65 Z30 65)⟩,⟨Z758,(R Z4920 u76 76),Z758,Z758⟩,⟨(R u102 Z1959 102),(R Z6047 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2955 113),(R Z6721 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4018,(R (R Z7539 u88 88) u104 104),(R u1 Z212 1)⟩,⟨Z1049,(R Z5144 u112 112),Z1049,Z1049⟩,⟨Z2303,Z6198,Z2303,Z2303⟩,⟨Z3199,(R Z6894 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4294 u22 22) u86 86),(R Z7709 u116 116),(R Z400 u88 88)⟩,⟨Z1355,(R (R Z5349 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u113 Z2534 113),(R Z6368 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7086 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),(R Z4740 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5829,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6543 u98 98) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3551,(R Z7220 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R Z7423 u28 28),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R Z6090 u116 116),Z2016,Z2016⟩,⟨Z3018,Z6751,Z3018,Z3018⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4108 u76 76) u112 112),(R Z7574 u28 28),(R Z269 u38 38)⟩,⟨Z1153,(R (R Z5188 u112 112) u124 124),Z1153,Z1153⟩,⟨Z2351,Z6228,Z2351,Z2351⟩,⟨Z3222,(R (R Z6952 u88 88) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z437 65),(R Z4356 u112 112),(R (R Z7750 u98 98) u104 104),(R u65 Z437 65)⟩,⟨Z1392,(R (R (R Z5391 u22 22) u86 86) u107 107),Z1392,Z1392⟩,⟨(R u49 Z2551 49),(R Z6400 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R Z7111 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4766 u124 124),Z690,Z690⟩,⟨Z1645,Z5867,Z1645,Z1645⟩,⟨(R u127 Z2834 127),Z6572,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,(R Z7241 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R (R Z7494 u88 88) u104 104),(R u65 Z115 65)⟩,⟨Z917,(R (R Z5054 u76 76) u124 124),Z917,Z917⟩,⟨Z2095,Z6120,Z2095,Z2095⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6802 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4181 u124 124),(R Z7630 u116 116),(R u15 Z309 15)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5211 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u106 Z2393 106),(R Z6284 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),Z6991,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4530 u107 107),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1469,(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),Z1469,Z1469⟩,⟨(R u113 Z2634 113),(R Z6452 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R (R Z7155 u104 104) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z712,(R (R Z4794 u22 22) u86 86),Z712,Z712⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5975 u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2870,Z6628,Z2870,Z2870⟩,⟨Z3649,(R Z7276 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R (R Z7333 u28 28) u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R (R Z4899 u112 112) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z6020 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6702 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z179,(R Z3907 u20 20),(R Z7518 u88 88),Z179⟩,⟨(R Z1017 u88 88),(R (R Z5087 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6176,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6865 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z365,(R (R Z4263 u22 22) u86 86),(R (R Z7682 u28 28) u116 116),Z365⟩,⟨(R u26 Z1295 26),(R (R Z5319 u22 22) u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2517 49),Z6348,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),Z7052,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4710 u112 112),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u26 Z1512 26),(R Z5705 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2738 113),(R Z6522 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3519,(R (R Z7205 u88 88) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7396 u116 116),Z35⟩,⟨(R u15 Z762 15),(R (R Z4934 u20 20) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z6056 u28 28),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2965,Z6730,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),Z4038,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R Z5168 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2313,Z6204,Z2313,Z2313⟩,⟨Z3208,Z6906,Z3208,Z3208⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4299 u22 22) u86 86) u112 112),(R Z7716 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1364 u28 28),(R (R (R Z5357 u22 22) u86 86) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2538 113),(R Z6379 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7092 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4749 u76 76) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2787 102),(R Z6555 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3574,Z7226,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7441 u116 116),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2027 u104 104),Z6095,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z6763,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4118 u76 76),Z7584,(R (R Z273 u22 22) u38 38)⟩,⟨Z1171,(R Z5192 u124 124),Z1171,Z1171⟩,⟨(R (R Z2369 u38 38) u42 42),Z6236,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3226,(R Z6958 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R Z7757 u98 98),(R u65 Z447 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R (R Z5395 u22 22) u86 86) u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6410 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3397,(R Z7118 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z694,(R Z4773 u20 20),Z694,Z694⟩,⟨(R Z1656 u88 88),(R (R Z5871 u112 112) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7247,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7500 u88 88),(R u65 Z126 65)⟩,⟨Z948,(R Z5065 u20 20),Z948,Z948⟩,⟨(R Z2104 u42 42),(R Z6132 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,(R Z6815 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),Z4188,(R (R Z7636 u28 28) u104 104),(R u79 Z328 79)⟩,⟨Z1235,(R (R Z5288 u20 20) u112 112),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6298,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7018 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4634 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1479,Z1479⟩,⟨Z2652,(R Z6464 u28 28),Z2652,Z2652⟩,⟨Z3462,Z7168,Z3462,Z3462⟩⟩,⟨⟨Z716,(R (R Z4798 u22 22) u86 86),Z716,Z716⟩,⟨Z1783,(R Z5982 u28 28),Z1783,Z1783⟩,⟨Z2874,(R Z6640 u104 104),Z2874,Z2874⟩,⟨Z3665,Z7289,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R Z7350 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R Z4903 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),Z6032,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2930 49),(R Z6707 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z3982 u20 20),(R (R Z7522 u88 88) u98 98),(R Z188 u76 76)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5124,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2204,Z6184,Z2204,Z2204⟩,⟨Z3188,(R Z6881 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z370,(R (R Z4269 u22 22) u86 86),(R Z7687 u28 28),Z370⟩,⟨(R u26 Z1305 26),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2526 113),(R (R Z6356 u28 28) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7058 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4720 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,(R (R Z5739 u107 107) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2745 113),(R Z6534 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R Z7211 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R Z7400 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z6064 u98 98),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2976,(R Z6736 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7561 u88 88) u116 116),(R u65 Z237 65)⟩,⟨Z1075,(R (R Z5179 u107 107) u112 112),Z1075,Z1075⟩,⟨Z2319,(R Z6208 u104 104),Z2319,Z2319⟩,⟨Z3213,Z6913,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4303 u22 22) u86 86),(R Z7727 u116 116),(R u1 Z411 1)⟩,⟨Z1371,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1371,Z1371⟩,⟨(R u49 Z2543 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7096,Z3351,Z3351⟩⟩,⟨⟨Z669,Z4753,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5857 u107 107) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2796 102),(R (R Z6560 u98 98) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3579,(R Z7230 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R Z7451 u98 98),(R u1 Z90 1)⟩,⟨Z864,(R Z5033 u76 76),Z864,Z864⟩,⟨Z2039,Z6100,Z2039,Z2039⟩,⟨(R u63 Z3036 63),Z6782,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z284,(R (R Z4125 u22 22) u86 86),(R Z7596 u98 98),Z284⟩,⟨(R Z1179 u88 88),(R (R (R Z5197 u20 20) u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6248 u28 28),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3232 63),(R (R Z6972 u28 28) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4482,(R Z7768 u98 98),Z455⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5405 u22 22) u86 86) u107 107),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2597 49),Z6428,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7125 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z703,(R (R Z4782 u20 20) u124 124),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5918,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,(R Z7256 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3869,(R (R Z7504 u28 28) u88 88),(R u65 Z130 65)⟩,⟨Z952,(R Z5070 u20 20),Z952,Z952⟩,⟨Z2109,(R Z6143 u104 104),Z2109,Z2109⟩,⟨(R u63 Z3136 63),(R (R Z6822 u28 28) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4192 u20 20) u22 22) u86 86),(R Z7642 u28 28),(R u79 Z340 79)⟩,⟨Z1247,(R (R Z5300 u20 20) u107 107),Z1247,Z1247⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6308,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7031 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4642 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,(R (R Z5504 u112 112) u124 124),Z1494,Z1494⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6480 u28 28),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3467,(R Z7174 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z720,(R Z4847 u124 124),Z720,Z720⟩,⟨(R Z1788 u36 36),(R Z5990 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2880,(R Z6651 u104 104),Z2880,Z2880⟩,⟨Z3683,(R (R Z7308 u28 28) u88 88),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7316 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4857 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6000,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6668,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z163 u36 36),Z3880,(R (R Z7510 u28 28) u88 88),(R Z163 u36 36)⟩,⟨Z966,(R (R Z5077 u22 22) u86 86),Z966,Z966⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6159 u116 116),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3151 127),Z6835,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,(R (R Z4238 u20 20) u112 112),(R (R Z7650 u28 28) u98 98),Z349⟩,⟨(R Z1282 u90 90),(R (R Z5309 u20 20) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2478,(R Z6323 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3262 127),Z7040,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4684 u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1500,(R Z5649 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2707 49),(R Z6494 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z7188 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7360 u98 98),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R Z4916 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u113 Z2947 113),Z6716,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4000,(R (R Z7530 u88 88) u98 98),(R u1 Z206 1)⟩,⟨(R Z1045 u22 22),(R Z5136 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2300,(R Z6194 u98 98),Z2300,Z2300⟩,⟨Z3196,(R Z6889 u28 28),Z3196,Z3196⟩⟩,⟨⟨Z378,(R (R Z4284 u22 22) u86 86),(R Z7696 u98 98),Z378⟩,⟨(R (R u26 Z1311 26) u28 28),(R (R (R Z5346 u22 22) u86 86) u107 107),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u113 Z2531 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7083 u28 28) u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4733 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5823 u107 107),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2775 u22 22),(R Z6540 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3546,Z7216,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R Z7410 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z792 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z6076 u104 104),Z2001,Z2001⟩,⟨(R u106 Z2997 106),Z6746,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z249,(R Z4090 u76 76),(R Z7566 u88 88),Z249⟩,⟨Z1135,(R Z5185 u124 124),Z1135,Z1135⟩,⟨Z2345,(R Z6223 u116 116),Z2345,Z2345⟩,⟨Z3219,(R (R Z6947 u28 28) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4308 u22 22) u86 86) u124 124),(R (R Z7734 u98 98) u104 104),(R u1 Z424 1)⟩,⟨Z1388,(R (R Z5370 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u49 Z2548 49),(R Z6397 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,Z7106,Z3373,Z3373⟩⟩,⟨⟨Z684,Z4763,Z684,Z684⟩,⟨Z1630,(R (R Z5864 u112 112) u124 124),Z1630,Z1630⟩,⟨(R u63 Z2814 63),(R Z6567 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R Z7236 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R (R Z7489 u28 28) u88 88),(R u1 Z102 1)⟩,⟨(R Z913 u86 86),(R (R Z5051 u76 76) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6112,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3073,(R Z6795 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z300,(R Z4174 u112 112),(R Z7627 u116 116),Z300⟩,⟨Z1192,(R (R (R Z5205 u20 20) u22 22) u86 86),Z1192,Z1192⟩,⟨Z2384,(R Z6268 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z6982 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z470,Z4502,(R Z7832 u104 104),Z470⟩,⟨Z1466,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1466,Z1466⟩,⟨(R u49 Z2610 49),Z6447,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,(R Z7135 u98 98),Z3445,Z3445⟩⟩,⟨⟨Z709,(R (R Z4788 u22 22) u86 86),Z709,Z709⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5963,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2863,(R Z6620 u116 116),Z2863,Z2863⟩,⟨Z3644,(R Z7272 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,Z7321,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R Z4893 u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,Z6016,Z1886,Z1886⟩,⟨Z2912,(R Z6692 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z173,Z3884,(R Z7514 u88 88),Z173⟩,⟨Z999,(R (R (R Z5084 u22 22) u86 86) u112 112),Z999,Z999⟩,⟨(R u106 Z2172 106),Z6167,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),(R (R Z6841 u98 98) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z357,(R (R Z4256 u22 22) u86 86),(R (R (R Z7670 u28 28) u104 104) u116 116),Z357⟩,⟨Z1287,(R (R Z5314 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z6338 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z7044,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4698,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u26 Z1506 26),Z5662,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2731 113),(R Z6507 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z7202 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7381 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1960 102),(R Z6048 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2956 113),Z6727,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4026 u107 107),(R Z7545 u88 88),(R u1 Z213 1)⟩,⟨Z1063,Z5145,Z1063,Z1063⟩,⟨Z2304,Z6200,Z2304,Z2304⟩,⟨Z3200,(R Z6898 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4296 u22 22) u86 86),Z7711,(R Z401 u104 104)⟩,⟨Z1356,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1356,Z1356⟩,⟨(R u113 Z2535 113),(R Z6371 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7087 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R Z4743 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5830 u124 124),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6544 u98 98) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3564,Z7223,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R (R Z7424 u28 28) u98 98),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R Z6091 u116 116),Z2022,Z2022⟩,⟨(R u63 Z3019 63),(R Z6752 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4110 u76 76),(R (R Z7575 u28 28) u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1154,(R Z5189 u112 112),Z1154,Z1154⟩,⟨Z2352,Z6230,Z2352,Z2352⟩,⟨Z3223,(R Z6955 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z440 65),Z4438,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5392 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u113 Z2572 113),(R Z6402 u28 28),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z7115 u28 28) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z691,Z4767,Z691,Z691⟩,⟨(R Z1653 u88 88),(R Z5868 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2837 127),(R Z6575 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z7244,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R Z7497 u88 88),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z5055 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2096,Z6128,Z2096,Z2096⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6803 u88 88) u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4182 u124 124),(R Z7631 u116 116),(R u15 Z315 15)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5219 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u102 Z2394 102),Z6288,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),(R (R Z6994 u98 98) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4538 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1470,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2635 113),(R (R Z6454 u28 28) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7156 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z713,(R (R (R Z4795 u22 22) u86 86) u112 112),Z713,Z713⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5976 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2871,(R Z6631 u104 104),Z2871,Z2871⟩,⟨Z3651,(R Z7277 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7343 u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R Z4900 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z6024,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2926 49),(R Z6703 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z3911 u22 22) u86 86),(R (R Z7519 u88 88) u116 116),(R u100 Z180 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5098 u112 112),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u106 Z2181 106),(R Z6178 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3166 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z366,(R (R Z4264 u22 22) u86 86),(R Z7684 u28 28),Z366⟩,⟨(R u26 Z1296 26),(R (R (R Z5321 u22 22) u86 86) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2518 49),(R Z6350 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7054 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,(R Z4712 u112 112),Z618,Z618⟩,⟨(R u26 Z1513 26),(R Z5728 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2739 113),(R Z6524 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z7206 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7397,(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6060,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2966,Z6731,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z227 65),(R Z4042 u124 124),(R (R Z7550 u88 88) u104 104),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z5169,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2314,(R Z6205 u104 104),Z2314,Z2314⟩,⟨Z3210,(R Z6907 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7717 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1366 u28 28),(R (R Z5358 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2540 113),(R Z6380 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z7093 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),(R Z4750 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5836,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2790,(R Z6556 u98 98),Z2790,Z2790⟩,⟨Z3575,(R Z7227 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3817,Z7443,(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5008 u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),Z6096,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3030 63),Z6768,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z275,(R Z4120 u76 76),(R Z7585 u116 116),Z275⟩,⟨Z1174,(R (R (R Z5193 u20 20) u22 22) u86 86),Z1174,Z1174⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6240 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3227,(R Z6959 u28 28),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z449 65),Z4460,(R Z7764 u98 98),(R u65 Z449 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5396 u22 22) u86 86),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2594,(R Z6412 u98 98),Z2594,Z2594⟩,⟨Z3399,Z7119,Z3399,Z3399⟩⟩,⟨⟨Z695,(R Z4776 u20 20),Z695,Z695⟩,⟨(R Z1657 u88 88),(R Z5872 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2847 127),(R Z6592 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,(R (R Z7250 u98 98) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R (R Z7501 u28 28) u88 88),(R u65 Z127 65)⟩,⟨Z949,(R (R Z5067 u20 20) u107 107),Z949,Z949⟩,⟨(R Z2105 u42 42),Z6136,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3125 63),Z6817,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4189 u20 20) u22 22) u86 86),(R Z7639 u28 28),(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),(R Z5289 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6302 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R Z4636 u112 112),Z512,Z512⟩,⟨Z1480,(R Z5439 u112 112),Z1480,Z1480⟩,⟨Z2658,(R (R Z6466 u28 28) u104 104),Z2658,Z2658⟩,⟨Z3463,(R Z7170 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z717,(R Z4834 u112 112),Z717,Z717⟩,⟨Z1785,(R Z5984 u28 28),Z1785,Z1785⟩,⟨Z2875,(R (R Z6643 u104 104) u116 116),Z2875,Z2875⟩,⟨Z3666,(R Z7290 u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7351,(R u65 Z23 65)⟩,⟨(R u79 Z749 79),(R (R Z4904 u20 20) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1901 102),Z6034,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2932 49),(R Z6708 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,(R (R Z3985 u22 22) u86 86),(R (R (R Z7524 u88 88) u98 98) u104 104),Z194⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5125 u124 124),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z2211 u44 44),(R Z6186 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3189,(R Z6882 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z372,(R (R Z4270 u22 22) u86 86),(R (R Z7690 u98 98) u104 104),Z372⟩,⟨(R u26 Z1306 26),(R (R Z5326 u22 22) u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2527 113),(R Z6358 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z7070 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4722 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z5747 u112 112),Z1530,Z1530⟩,⟨Z2753,(R Z6535 u98 98),Z2753,Z2753⟩,⟨Z3539,(R (R Z7212 u88 88) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R Z7401 u88 88) u98 98),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6067,Z1977,Z1977⟩,⟨(R u26 Z2978 26),Z6737,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7562 u88 88),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5181 u107 107) u124 124),Z1129,Z1129⟩,⟨Z2326,Z6211,Z2326,Z2326⟩,⟨Z3214,(R Z6925 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4304 u22 22) u86 86),Z7728,(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5362 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u49 Z2544 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7097 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4755,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2801 u86 86),(R Z6562 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3589,(R (R Z7231 u28 28) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7452 u98 98),(R u1 Z91 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5034 u76 76) u124 124),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2040,Z6102,Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z6790 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4126 u22 22) u86 86),Z7604,(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),(R (R (R Z5200 u20 20) u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2380 106),Z6252,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),(R (R Z6975 u28 28) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,(R Z4490 u107 107),(R (R Z7779 u104 104) u116 116),Z459⟩,⟨Z1447,(R (R (R (R Z5406 u22 22) u86 86) u107 107) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2598 49),(R Z6438 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,Z7126,Z3433,Z3433⟩⟩,⟨⟨Z705,(R Z4783 u20 20),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,(R Z6603 u104 104),Z2855,Z2855⟩,⟨Z3637,(R Z7258 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R (R Z7505 u28 28) u88 88) u104 104),Z139⟩,⟨Z960,(R (R Z5071 u20 20) u124 124),Z960,Z960⟩,⟨(R u106 Z2115 106),(R Z6144 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3137 63),(R Z6828 u28 28),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4194 u20 20),(R (R Z7643 u28 28) u98 98),(R u79 Z341 79)⟩,⟨Z1248,(R (R Z5302 u20 20) u107 107),Z1248,Z1248⟩,⟨Z2468,(R Z6310 u98 98),Z2468,Z2468⟩,⟨(R u127 Z3258 127),(R Z7034 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4648,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,(R Z5505 u112 112),Z1495,Z1495⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6482 u28 28) u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3488,Z7175,Z3488,Z3488⟩⟩,⟨⟨Z721,Z4851,Z721,Z721⟩,⟨(R Z1789 u36 36),(R Z5991 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2883,Z6660,Z2883,Z2883⟩,⟨Z3684,(R Z7309 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R (R Z7317 u88 88) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),Z4858,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z6003 u104 104),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6671,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3881,(R (R Z7511 u28 28) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z967,(R (R Z5080 u22 22) u86 86),Z967,Z967⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6160 u116 116),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6836 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,(R Z4242 u20 20),(R (R Z7651 u28 28) u98 98),Z353⟩,⟨(R Z1283 u90 90),(R (R Z5310 u20 20) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2479 u44 44),Z6334,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7041 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z567,(R (R Z4686 u107 107) u124 124),Z567,Z567⟩,⟨(R u26 Z1501 26),(R Z5650 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2717 49),(R Z6496 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,Z7189,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7361 u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R (R Z4917 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z6044,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R Z6719 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4002,(R (R Z7532 u88 88) u104 104),(R u1 Z207 1)⟩,⟨(R Z1046 u22 22),Z5137,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2301,(R Z6195 u98 98),Z2301,Z2301⟩,⟨Z3197,Z6890,Z3197,Z3197⟩⟩,⟨⟨Z380,(R (R (R Z4290 u22 22) u86 86) u107 107),(R Z7702 u116 116),Z380⟩,⟨(R (R u26 Z1314 26) u28 28),(R (R Z5347 u22 22) u86 86),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u113 Z2532 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7084 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z643,(R (R Z4734 u20 20) u76 76),Z643,Z643⟩,⟨(R Z1549 u90 90),(R (R Z5824 u107 107) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6541 u98 98) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3547,(R Z7217 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z7412,(R u1 Z45 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2002,Z6080,Z2002,Z2002⟩,⟨(R u106 Z3008 106),Z6747,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z258,(R Z4092 u76 76),(R Z7567 u28 28),Z258⟩,⟨Z1141,Z5186,Z1141,Z1141⟩,⟨Z2347,(R Z6224 u116 116),Z2347,Z2347⟩,⟨Z3220,(R Z6948 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4310 u22 22) u86 86),(R Z7739 u98 98),(R u1 Z426 1)⟩,⟨Z1389,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1389,Z1389⟩,⟨(R u49 Z2549 49),(R Z6398 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7107 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z688,(R Z4764 u112 112),Z688,Z688⟩,⟨(R Z1631 u28 28),(R Z5865 u112 112),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u63 Z2815 63),(R Z6568 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z7237 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R Z7490 u88 88),(R u1 Z103 1)⟩,⟨(R Z914 u90 90),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2055 u36 36),(R Z6113 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3082,(R (R Z6796 u88 88) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z302 15),(R Z4176 u112 112),Z7628,(R u15 Z302 15)⟩,⟨Z1202,(R (R (R (R Z5206 u20 20) u22 22) u86 86) u124 124),Z1202,Z1202⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6272,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3247 63),(R Z6985 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4506 u124 124),(R Z7849 u116 116),(R u26 Z471 26)⟩,⟨Z1467,(R (R Z5411 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u113 Z2632 113),Z6448,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7136 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z4791 u22 22) u86 86),Z710,Z710⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5964,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2865,Z6624,Z2865,Z2865⟩,⟨Z3645,(R Z7274 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R Z7325 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R Z4894 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z6018 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2917 49),Z6696,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3885,(R (R Z7515 u88 88) u104 104),(R u100 Z174 100)⟩,⟨Z1004,(R (R Z5085 u22 22) u86 86),Z1004,Z1004⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6168,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6846 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z359,(R (R Z4261 u22 22) u86 86),(R (R Z7671 u28 28) u104 104),Z359⟩,⟨(R u26 Z1293 26),(R (R Z5315 u22 22) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u49 Z2515 49),(R Z6340 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z7046 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4704 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u26 Z1507 26),(R Z5702 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2732 113),Z6512,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R (R Z7203 u28 28) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7382 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R (R Z4932 u20 20) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1970 102),Z6052,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2958 113),(R Z6728 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4030,(R (R Z7546 u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1064,(R Z5146 u124 124),Z1064,Z1064⟩,⟨Z2305,Z6202,Z2305,Z2305⟩,⟨Z3201,(R Z6903 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4297 u22 22) u86 86) u112 112),(R Z7714 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1362 u28 28),(R (R Z5351 u22 22) u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2536 113),(R Z6372 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R (R Z7088 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4747 u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5833 u112 112) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2781,(R Z6547 u98 98),Z2781,Z2781⟩,⟨Z3566,(R Z7224 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R (R Z7427 u28 28) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4987 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R Z6092 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3023 63),Z6753,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4112 u76 76),(R Z7577 u28 28),(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,(R Z5190 u124 124),Z1167,Z1167⟩,⟨Z2358,Z6231,Z2358,Z2358⟩,⟨Z3224,(R (R Z6956 u88 88) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),(R Z4446 u107 107),(R (R Z7752 u98 98) u104 104),(R u65 Z441 65)⟩,⟨Z1425,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1425,Z1425⟩,⟨(R u113 Z2574 113),(R Z6404 u28 28),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3393,(R Z7116 u28 28),Z3393,Z3393⟩⟩,⟨⟨Z692,(R (R (R Z4768 u20 20) u22 22) u86 86),Z692,Z692⟩,⟨(R Z1654 u88 88),(R (R Z5869 u112 112) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2840 127),(R Z6576 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,(R Z7245 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R (R Z7498 u88 88) u116 116),(R u65 Z117 65)⟩,⟨(R Z941 u20 20),(R (R Z5056 u76 76) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R Z6130 u98 98),Z2099,Z2099⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6804 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4183 u124 124),Z7632,(R u15 Z318 15)⟩,⟨(R Z1207 u20 20),(R Z5265 u20 20),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z6997 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4542,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1471,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2636 113),(R (R Z6456 u28 28) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z7157 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z714,(R (R Z4796 u22 22) u86 86),Z714,Z714⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2872,(R Z6632 u104 104),Z2872,Z2872⟩,⟨Z3661,(R Z7287 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7346 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R Z4901 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z6027,Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z6704 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3959 u112 112),(R Z7520 u88 88),(R u100 Z183 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5100 u124 124),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6179 u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3177,(R Z6867 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z367,(R (R Z4266 u22 22) u86 86),(R (R Z7685 u28 28) u116 116),Z367⟩,⟨(R u26 Z1297 26),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2524 49),(R Z6352 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z7056 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4714 u112 112) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,Z5729,Z1516,Z1516⟩,⟨(R u113 Z2743 113),Z6528,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7207 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R Z7398 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R (R Z4936 u20 20) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6062 u98 98),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u26 Z2969 26),(R Z6734 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),(R (R Z7551 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z5170 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2315,(R Z6206 u104 104),Z2315,Z2315⟩,⟨Z3211,Z6908,Z3211,Z3211⟩⟩,⟨⟨Z406,(R (R Z4301 u22 22) u86 86),Z7719,Z406⟩,⟨Z1369,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1369,Z1369⟩,⟨Z2541,(R Z6386 u88 88),Z2541,Z2541⟩,⟨Z3327,(R Z7094 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5853 u107 107) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2791 102),(R (R Z6558 u98 98) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3577,(R (R Z7228 u28 28) u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7446 u98 98) u104 104),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5031 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,Z6098,Z2029,Z2029⟩,⟨(R u63 Z3031 63),Z6777,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4121 u20 20),Z7587,(R u102 Z277 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z5195 u20 20) u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6244,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3228,(R Z6968 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z450 65),(R Z4462 u124 124),(R (R Z7766 u98 98) u116 116),(R u65 Z450 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z5403 u22 22) u86 86) u107 107),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2595 49),Z6416,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩,⟨⟨Z697,(R (R Z4780 u20 20) u112 112),Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5886,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,(R (R Z7254 u98 98) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R (R (R Z7502 u28 28) u88 88) u98 98),(R u65 Z128 65)⟩,⟨Z950,(R Z5068 u20 20),Z950,Z950⟩,⟨(R Z2107 u42 42),Z6139,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6818 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4190 u20 20) u22 22) u86 86),(R (R Z7640 u28 28) u116 116),(R u79 Z334 79)⟩,⟨(R u26 Z1238 26),(R (R Z5290 u20 20) u124 124),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6304 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7020 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4637,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1481,(R Z5450 u112 112),Z1481,Z1481⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6472 u28 28),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3464,(R Z7171 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z718,Z4837,Z718,Z718⟩,⟨(R Z1786 u36 36),Z5986,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2877,(R (R Z6644 u104 104) u116 116),Z2877,Z2877⟩,⟨Z3668,(R Z7291 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7352,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1905 102),Z6035,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2940 113),Z6710,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z3986 u22 22) u86 86),(R (R Z7527 u88 88) u98 98),(R u1 Z199 1)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨(R Z2212 u44 44),(R Z6188 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3191,Z6883,Z3191,Z3191⟩⟩,⟨⟨Z374,(R (R Z4271 u22 22) u86 86),(R Z7693 u98 98),Z374⟩,⟨(R u26 Z1307 26),(R (R Z5340 u22 22) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2528 113),(R Z6359 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z7071,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4724 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,(R (R Z5748 u112 112) u124 124),Z1536,Z1536⟩,⟨Z2755,(R Z6536 u98 98),Z2755,Z2755⟩,⟨Z3542,(R Z7213 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R (R Z7404 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,Z6068,Z1978,Z1978⟩,⟨(R u26 Z2980 26),(R Z6738 u98 98),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4070 u76 76),(R Z7563 u88 88),(R u65 Z239 65)⟩,⟨Z1130,(R Z5182 u107 107),Z1130,Z1130⟩,⟨Z2342,Z6212,Z2342,Z2342⟩,⟨Z3216,(R Z6943 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4305 u22 22) u86 86) u124 124),Z7729,(R u1 Z415 1)⟩,⟨Z1376,(R (R Z5365 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u49 Z2545 49),(R (R Z6392 u88 88) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,Z7098,Z3357,Z3357⟩⟩,⟨⟨Z678,Z4756,Z678,Z678⟩,⟨Z1606,(R (R Z5859 u107 107) u112 112),Z1606,Z1606⟩,⟨Z2806,(R Z6563 u98 98),Z2806,Z2806⟩,⟨Z3591,(R Z7232 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R Z7470 u104 104),(R u1 Z92 1)⟩,⟨Z906,(R (R Z5047 u76 76) u112 112),Z906,Z906⟩,⟨Z2050,Z6104,Z2050,Z2050⟩,⟨(R u127 Z3057 127),Z6791,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4127 u22 22) u86 86),(R (R Z7615 u104 104) u116 116),(R u102 Z288 102)⟩,⟨Z1181,(R (R (R (R Z5202 u20 20) u22 22) u86 86) u107 107),Z1181,Z1181⟩,⟨(R u106 Z2381 106),(R Z6256 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3237 63),(R Z6978 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z460,Z4494,(R Z7780 u104 104),Z460⟩,⟨Z1452,(R (R (R Z5407 u22 22) u86 86) u107 107),Z1452,Z1452⟩,⟨(R u49 Z2606 49),(R Z6440 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3434,Z7127,Z3434,Z3434⟩⟩,⟨⟨Z706,(R (R Z4784 u22 22) u86 86),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2859,Z6607,Z2859,Z2859⟩,⟨Z3639,Z7261,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7506 u28 28) u88 88),Z141⟩,⟨Z961,(R (R Z5073 u22 22) u86 86),Z961,Z961⟩,⟨(R u106 Z2116 106),Z6148,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3139 63),(R Z6829 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4210 u20 20),(R (R (R Z7645 u28 28) u98 98) u104 104),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5303 u20 20) u112 112),Z1273,Z1273⟩,⟨(R Z2475 u44 44),(R Z6311 u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3259 127),(R Z7035 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4678 u107 107) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z5506 u124 124),Z1496,Z1496⟩,⟨Z2700,(R (R Z6484 u28 28) u116 116),Z2700,Z2700⟩,⟨Z3489,(R Z7176 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z722,(R Z4853 u107 107),Z722,Z722⟩,⟨(R u100 Z1797 100),(R Z5992 u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2884,(R Z6663 u116 116),Z2884,Z2884⟩,⟨Z3686,(R (R Z7310 u88 88) u98 98),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R Z7318 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R Z4881 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6672,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3882,(R (R Z7512 u88 88) u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨Z969,(R (R (R Z5082 u22 22) u86 86) u107 107),Z969,Z969⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6163,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3153 127),Z6837,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z354,(R (R Z4246 u20 20) u124 124),(R (R Z7653 u28 28) u104 104),Z354⟩,⟨(R Z1285 u90 90),(R Z5311 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2509 49),Z6335,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z7042,Z3264,Z3264⟩⟩,⟨⟨Z576,(R Z4694 u112 112),Z576,Z576⟩,⟨Z1503,Z5660,Z1503,Z1503⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z7191,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7373,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R Z4918 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1958 102),(R Z6046 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2953 113),Z6720,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4006,(R Z7538 u88 88),(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),(R Z5142 u107 107),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2302,(R Z6196 u98 98),Z2302,Z2302⟩,⟨Z3198,(R Z6891 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z390,(R (R (R Z4292 u22 22) u86 86) u107 107),Z7708,Z390⟩,⟨Z1341,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1341,Z1341⟩,⟨(R u113 Z2533 113),(R Z6367 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z7085 u88 88) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1550 u86 86),(R Z5828 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6542 u98 98) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3550,Z7218,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R Z7416 u104 104),(R u65 Z62 65)⟩,⟨Z811,(R (R (R Z4949 u22 22) u76 76) u86 86),Z811,Z811⟩,⟨Z2015,Z6088,Z2015,Z2015⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6750 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4106 u76 76) u112 112),(R (R Z7568 u28 28) u98 98),(R Z268 u22 22)⟩,⟨Z1142,(R Z5187 u112 112),Z1142,Z1142⟩,⟨Z2348,Z6226,Z2348,Z2348⟩,⟨Z3221,(R (R Z6949 u88 88) u98 98),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4312 u22 22) u86 86),(R Z7746 u98 98),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z5372 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u49 Z2550 49),(R Z6399 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R (R Z7108 u28 28) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z689,Z4765,Z689,Z689⟩,⟨Z1644,(R Z5866 u124 124),Z1644,Z1644⟩,⟨(R u63 Z2826 63),Z6571,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R Z7238 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R (R Z7491 u88 88) u98 98),(R u1 Z104 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5053 u76 76) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2083,(R Z6116 u88 88),Z2083,Z2083⟩,⟨(R Z3092 u44 44),(R (R Z6799 u88 88) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4178,Z7629,(R u15 Z308 15)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5207 u20 20) u22 22) u86 86),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6280,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3248 127),(R Z6989 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4512,(R Z7852 u116 116),(R u26 Z473 26)⟩,⟨Z1468,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1468,Z1468⟩,⟨(R u113 Z2633 113),(R Z6450 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7144,Z3452,Z3452⟩⟩,⟨⟨Z711,(R (R (R Z4793 u22 22) u86 86) u107 107),Z711,Z711⟩,⟨(R (R Z1735 u36 36) u38 38),Z5968,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2866,Z6627,Z2866,Z2866⟩,⟨Z3647,(R (R Z7275 u104 104) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R Z7332 u28 28),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4897,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z6019 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3886,(R Z7516 u88 88),(R u100 Z177 100)⟩,⟨Z1010,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1010,Z1010⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6172,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6847 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z364,(R (R Z4262 u22 22) u86 86),(R (R Z7672 u28 28) u104 104),Z364⟩,⟨(R u26 Z1294 26),(R (R Z5316 u22 22) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2516 49),Z6346,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3268 63),(R Z7050 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4708,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1510,(R Z5704 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2733 113),Z6520,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R Z7204 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R Z7395 u116 116),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z6054 u28 28),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2961,Z6729,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),(R Z4034 u112 112),(R (R Z7548 u88 88) u104 104),(R u65 Z225 65)⟩,⟨Z1065,Z5147,Z1065,Z1065⟩,⟨Z2312,Z6203,Z2312,Z2312⟩,⟨Z3203,(R Z6905 u28 28),Z3203,Z3203⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7715 u104 104) u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1363 u28 28),(R (R Z5352 u22 22) u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2537 113),(R Z6377 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7091 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z4748 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5834 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2782 102),(R Z6548 u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3572,Z7225,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R Z7434 u98 98),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4998 u76 76) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),Z6094,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6757 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4114 u76 76) u124 124),(R Z7581 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,Z5191,Z1168,Z1168⟩,⟨Z2364,Z6232,Z2364,Z2364⟩,⟨Z3225,(R Z6957 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z446 65),(R Z4454 u112 112),(R (R Z7753 u98 98) u104 104),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5394 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2576 113),Z6408,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,(R Z7117 u28 28),Z3395,Z3395⟩⟩,⟨⟨Z693,(R Z4769 u20 20),Z693,Z693⟩,⟨Z1655,(R Z5870 u112 112),Z1655,Z1655⟩,⟨(R u127 Z2841 127),Z6580,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,Z7246,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7499 u88 88),(R u65 Z118 65)⟩,⟨Z943,(R (R (R Z5057 u20 20) u22 22) u86 86),Z943,Z943⟩,⟨Z2102,(R Z6131 u98 98),Z2102,Z2102⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6805 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4185,(R (R Z7633 u28 28) u98 98),(R u15 Z320 15)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5286 u20 20) u107 107),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6296 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6999 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4546 u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1478,(R (R Z5416 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2645 u116 116),(R Z6460 u28 28),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3460,(R Z7167 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z715,(R (R (R Z4797 u22 22) u86 86) u124 124),Z715,Z715⟩,⟨Z1782,Z5980,Z1782,Z1782⟩,⟨Z2873,(R Z6639 u104 104),Z2873,Z2873⟩,⟨Z3663,Z7288,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,Z7349,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),Z6028,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2929 49),(R Z6706 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3978,(R Z7521 u88 88),(R u100 Z186 100)⟩,⟨(R Z1020 u116 116),(R Z5123 u112 112),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2203,(R Z6180 u88 88),Z2203,Z2203⟩,⟨Z3185,(R Z6868 u104 104),Z3185,Z3185⟩⟩,⟨⟨Z369,(R (R Z4268 u22 22) u86 86),(R (R Z7686 u28 28) u116 116),Z369⟩,⟨(R u26 Z1298 26),(R (R Z5324 u22 22) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2525 113),(R (R Z6354 u28 28) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z7057,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4716 u112 112) u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u26 Z1519 26),(R Z5738 u107 107),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R (R Z7208 u88 88) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R (R Z7399 u28 28) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6063 u98 98),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u26 Z2972 26),Z6735,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4054 u20 20) u76 76),(R Z7555 u88 88),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z5171,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2318,(R Z6207 u104 104),Z2318,Z2318⟩,⟨Z3212,(R Z6910 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4302 u22 22) u86 86),Z7722,(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5360 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u49 Z2542 49),(R Z6388 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7095 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4752 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5854 u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2793 102),(R (R Z6559 u98 98) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3578,(R Z7229 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R (R Z7450 u98 98) u116 116),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5032 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2038,Z6099,Z2038,Z2038⟩,⟨(R u63 Z3035 63),Z6778,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4124 u20 20),(R Z7595 u98 98),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),(R (R (R Z5196 u20 20) u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6246 u28 28),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3229,(R Z6971 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z452 65),Z4468,(R (R Z7767 u98 98) u116 116),(R u65 Z452 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2596 49),Z6420,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R Z7121 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z702,(R Z4781 u20 20),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5890,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,(R Z7255 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R Z7503 u28 28) u88 88),(R u65 Z129 65)⟩,⟨Z951,(R (R Z5069 u20 20) u112 112),Z951,Z951⟩,⟨(R Z2108 u42 42),Z6140,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z6819 u28 28) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4191 u20 20) u22 22) u86 86),(R Z7641 u28 28),(R u79 Z335 79)⟩,⟨(R u26 Z1239 26),(R (R (R Z5299 u20 20) u107 107) u112 112),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6306,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7021 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4638,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1482,Z5453,Z1482,Z1482⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6478 u28 28),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3465,Z7172,Z3465,Z3465⟩⟩,⟨⟨Z719,(R Z4845 u112 112),Z719,Z719⟩,⟨(R Z1787 u36 36),Z5988,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2878,(R Z6647 u104 104),Z2878,Z2878⟩,⟨Z3680,(R Z7307 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R (R Z7355 u98 98) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4910 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),Z6036,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2943 113),Z6712,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3987 u22 22) u86 86),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z200 1)⟩,⟨Z1038,(R Z5134 u112 112),Z1038,Z1038⟩,⟨(R Z2214 u44 44),Z6190,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,Z6884,Z3194,Z3194⟩⟩,⟨⟨Z375,(R (R Z4272 u22 22) u86 86),(R (R Z7694 u98 98) u116 116),Z375⟩,⟨(R u26 Z1308 26),(R (R Z5341 u22 22) u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2529 113),(R Z6360 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7072 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4728,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1542,(R Z5749 u112 112),Z1542,Z1542⟩,⟨Z2764,(R Z6538 u98 98),Z2764,Z2764⟩,⟨Z3543,(R Z7214 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R (R Z7408 u88 88) u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1980,Z6072,Z1980,Z1980⟩,⟨(R u26 Z2983 26),Z6744,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z244,(R Z4074 u76 76),(R (R Z7564 u88 88) u116 116),Z244⟩,⟨Z1132,(R Z5183 u112 112),Z1132,Z1132⟩,⟨Z2343,Z6220,Z2343,Z2343⟩,⟨Z3217,Z6944,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z7730 u116 116),(R u1 Z421 1)⟩,⟨Z1381,(R (R (R Z5367 u22 22) u86 86) u107 107),Z1381,Z1381⟩,⟨(R u49 Z2546 49),(R Z6393 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7100 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z680,Z4760,Z680,Z680⟩,⟨(R Z1627 u28 28),(R Z5861 u107 107),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u63 Z2808 63),(R Z6564 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,(R Z7234 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R Z7486 u116 116),(R u1 Z100 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z5049 u76 76) u124 124),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6108,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4128 u22 22) u86 86),(R Z7616 u104 104),(R u102 Z291 102)⟩,⟨Z1190,(R (R (R Z5203 u20 20) u22 22) u86 86),Z1190,Z1190⟩,⟨(R u102 Z2382 102),Z6260,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R (R Z6979 u28 28) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4496,(R (R Z7830 u104 104) u116 116),(R u26 Z462 26)⟩,⟨Z1464,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2608 49),Z6444,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3436,(R (R Z7130 u98 98) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z707,(R (R Z4786 u22 22) u86 86),Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5956,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2860,Z6615,Z2860,Z2860⟩,⟨Z3641,Z7264,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z146,Z3875,(R (R Z7508 u28 28) u88 88),Z146⟩,⟨Z964,(R (R Z5075 u22 22) u86 86),Z964,Z964⟩,⟨(R u106 Z2119 106),Z6156,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3140 63),Z6831,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4230 u20 20) u107 107),(R (R Z7648 u28 28) u98 98),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5307 u20 20) u112 112),Z1274,Z1274⟩,⟨(R Z2476 u44 44),(R Z6312 u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3260 127),Z7036,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4680 u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5639 u107 107) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2705 49),(R Z6488 u28 28),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,Z7177,Z3491,Z3491⟩⟩,⟨⟨Z723,(R Z4855 u112 112),Z723,Z723⟩,⟨(R u100 Z1798 100),Z5996,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6664 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3688,(R Z7311 u88 88),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35584 ok35584)
