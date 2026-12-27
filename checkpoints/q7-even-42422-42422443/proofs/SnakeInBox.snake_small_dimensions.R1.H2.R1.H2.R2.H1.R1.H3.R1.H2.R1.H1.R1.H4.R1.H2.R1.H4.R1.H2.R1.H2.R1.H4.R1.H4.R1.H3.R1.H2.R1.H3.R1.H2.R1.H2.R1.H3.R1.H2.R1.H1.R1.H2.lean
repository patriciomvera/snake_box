import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 882798990016725028) (lf 90117)) (node (lf 127005875298439) (lf 94567664025616) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028197556295) (lf 9298167918430513791028) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 1004411580903374904) (lf 1974505) (lf 1974505))) (node (node (lf 13624254603) (lf 3449251) (lf 91266713354278) (lf 13624254603)) (node (lf 32439284441139) (lf 9150404801462079504412) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777753) (lf 1135026961187029076) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 1004423676470984774) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1728659) (lf 13087653934) (lf 8560172056890246201400) (lf 1728659)) (node (lf 66524816023605) (lf 117659958689846) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 122604942032908) (lf 1827031) (lf 1827031)) (node (lf 140754468896988) (lf 1099005860212703327) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10478164998020239958028) (lf 1080971125167358006) (lf 9003056050843736145988) (lf 10478164998020239958028)) (node (lf 96718788228421268288241696) (lf 8855274919476792344620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 120959097602084) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 9002893888271801679880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3359063) (lf 882806686598234148) (lf 1204359)) (node (lf 129205167038635) (lf 79170474868752) (lf 129205167038635) (lf 129205167038635)) (node (lf 1843345) (lf 102260219052090) (lf 1843345) (lf 1843345)) (node (lf 2007157) (lf 111063492804668) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743115) (lf 3473791) (lf 7969885246033140170794) (lf 95117487743115)) (node (lf 8929061901273753084066) (lf 963856087936303132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 120959097626716) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 1044946171204460618) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237139) (lf 1597524) (lf 8560262128882793775160) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 688192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 828737101985251336) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 113260637044800) (lf 8560262138778398425162) (lf 778255)) (node (lf 1630279) (lf 1135001672419541036) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 882810541465698342) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 9003056017858387312648) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 891820483057057828) (lf 13221568645)) (node (lf 33538124849165) (lf 10469507100) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970752647314) (lf 123151745450048) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 134155384815676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 89619862028304) (lf 882803388063383602) (lf 5301985295)) (node (lf 11363716799950966136868) (lf 11543248940) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9224371956933029609626) (lf 105012487749640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266875) (lf 122609640243282) (lf 8255266875) (lf 8255266875))) (node (node (lf 1515681) (lf 878304193461829676) (lf 1044943972181000252) (lf 1515681)) (node (lf 33539064504349) (lf 16107044948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1044957718492545036) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 6789203534629336137736) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 119857706909780) (lf 1044953868054364248) (lf 2214830097)) (node (lf 7047012361) (lf 819754093865517108) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314407980) (lf 882810541734133802) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375413) (lf 765688909715030028) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1044953867785797668) (lf 13356032135)) (node (lf 16040452263) (lf 8264916049926136627228) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 8043744299713359953998) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 1044957722250641476) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187983) (lf 89620667334684) (lf 9002983983354093436978) (lf 1187983)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 972852292678778888) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 1099000919121363032) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 878301994975412276) (lf 7969885260326791331908) (lf 12550643867)) (node (lf 95509714830349899919687724) (lf 138555109113976) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 134155989721284) (lf 14965768228) (lf 134155989721284) (lf 134155989721284)) (node (lf 3285391) (lf 9002839845076273135624) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 1080983770423492698) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 7896134304032744914996) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 891810589130145842) (lf 16040943823) (lf 16040943823)) (node (lf 3440961) (lf 7969876222341210996748) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3359055) (lf 1044928579017981988) (lf 90119)) (node (lf 1035927981061849222) (lf 9664200720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197967) (lf 9150422830154240180278) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 990896933730746424) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 3187075) (lf 9002812842170206535722) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 8264979100320919928860) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510288983) (lf 8265123247394833252438) (lf 6510288983) (lf 6510288983)) (node (lf 113643491687329514818043960) (lf 108858899685446) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161240211) (lf 13087703092) (lf 8117459206319666413624) (lf 14161240211)) (node (lf 1405189058732695604) (lf 136351656640566) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12986944728738600517664) (lf 860285394758287372) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056863) (lf 630578717038575624) (lf 1056863) (lf 1056863))) (node (node (lf 14832378013) (lf 927848738104918074) (lf 9002956972751445442630) (lf 14832378013)) (node (lf 565315) (lf 963864884029161516) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 127550328922148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 891787500258377736) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1044936275599491108) (lf 1335435)) (node (lf 6862972516324592599178) (lf 7896134284241535614992) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 1135009369000771642) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 122609640030268) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86321394720901) (lf 1335363) (lf 8117540263416377835562) (lf 86321394720901)) (node (lf 1482805) (lf 1134992876326518812) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 105012487553032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 1098989372571549770) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159251) (lf 14631329882) (lf 9003002001051137835064) (lf 12282159251)) (node (lf 138001260109979) (lf 16107044928) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1004413776973873164) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 972852292208590856) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 131952334995520) (lf 9003002010946742485066) (lf 1319055)) (node (lf 127008023109831) (lf 9298140892434703007788) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 882782497342259212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1044942872669356068) (lf 1105927)) (node (lf 11611234445) (lf 119857237147676) (lf 11611234445) (lf 11611234445)) (node (lf 64327403610195) (lf 1117010363385823296) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461493) (lf 909834889686761540) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 97863783120946) (lf 11745222795)) (node (lf 16443187381) (lf 119858310889516) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057755) (lf 882780300131205128) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 990910678095855704) (lf 16980599003) (lf 16980599003))) (node (node (lf 1777849) (lf 1008900885470511148) (lf 1044950569250865212) (lf 1777849)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1098955282677751820) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 7969795155348894924808) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 131954482479188) (lf 9003056064037875679324) (lf 6509830161)) (node (lf 7047159817) (lf 7896044232040197341236) (lf 7047159817) (lf 7047159817)) (node (lf 7584211051) (lf 972882534281707562) (lf 7584211051) (lf 7584211051)) (node (lf 3277113) (lf 7969822179145682452492) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188959098322862084) (lf 3457393) (lf 120953527566372) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 6715425576528734748700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 9298122896727891165262) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1098986074036666436) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 981874339434151964) (lf 882806686598266936) (lf 1187981)) (node (lf 135802102669479) (lf 113261777895476) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 1004423672310235144) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 120959097733212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 107214463991860) (lf 9002902928456405270596) (lf 12550627467)) (node (lf 1564735) (lf 6715425585324827770924) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 108864469516324) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 945830694041911304) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599370608674) (lf 1117015863829921888) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663173) (lf 963869282075836468) (lf 1663173) (lf 1663173)) (node (lf 16040714415) (lf 1004421476105519154) (lf 16040714415) (lf 16040714415)) (node (lf 3547567) (lf 8117459182130410602508) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3539279) (lf 882803388063301668) (lf 548883)) (node (lf 58827831894059) (lf 131951059927056) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 1116992771199598646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 122607895412792) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 3416479) (lf 828755797172748330) (lf 24740957921293)) (node (lf 100617462112403) (lf 963856087936139292) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769429) (lf 8855446081551400173658) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554777) (lf 945866978798223434) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286277) (lf 13087752250) (lf 7969903268128231079992) (lf 1286277)) (node (lf 16711622837) (lf 12482936890) (lf 16711622837) (lf 16711622837)) (node (lf 15101305049) (lf 1004403881369075724) (lf 15101305049) (lf 15101305049)) (node (lf 974959) (lf 7231754255613330292744) (lf 974959) (lf 974959))) (node (node (lf 270359) (lf 981886984287633466) (lf 9002983994349209714758) (lf 270359)) (node (lf 1614019) (lf 1116987273641459756) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 14966161444) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 8117540244724680163336) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3178845) (lf 108856349261860) (lf 872488965)) (node (lf 8633913991695749628042) (lf 1134986279256752144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 1008908577555513402) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 120959097602108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11611021453) (lf 734172510832263184) (lf 828760191998033970) (lf 11611021453)) (node (lf 33538661834789) (lf 8855446047466539712540) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139035) (lf 747672311309844488) (lf 138003542139035) (lf 138003542139035)) (node (lf 9187586568371679461560) (lf 1004421478253002834) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429905047) (lf 16107724912) (lf 891820483057057852) (lf 14429905047)) (node (lf 1126004372998078618) (lf 117661569302606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 972882532268441612) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1098953083654012936) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 963883583041880142) (lf 8560262143176444936274) (lf 1269903)) (node (lf 1035941177349128326) (lf 9298276000423524368428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 972868785353195558) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 1044912086343516172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 990900775847247908) (lf 9597689991)) (node (lf 61026049810471) (lf 138548935098396) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076869) (lf 1080987063388209216) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135041812513980596) (lf 945863680263340100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892968591) (lf 774708756574732316) (lf 9002893911361545863218) (lf 13892968591)) (node (lf 31339772796951) (lf 138550008840236) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 1004411577682149384) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1044953867785855064) (lf 16846250203) (lf 16846250203))) (node (node (lf 14564139145) (lf 878304193596047406) (lf 118754504278076) (lf 14564139145)) (node (lf 35738221912093) (lf 123159932829786) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 105014769303588) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 7231952413996934955016) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813469) (lf 981902379597906006) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 9297996781644673400884) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 122606955888682) (lf 7449960527) (lf 7449960527)) (node (lf 3473723) (lf 882782497342455820) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 801731997163995174) (lf 1006739467)) (node (lf 16174653585) (lf 7896017197248293535772) (lf 16174653585) (lf 16174653585)) (node (lf 135804116164807) (lf 9298167932724164952142) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 909835982755938374) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1044936275599523896) (lf 1204243)) (node (lf 9076653869361651925158) (lf 123157382692916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 105012488142856) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 1098999268176199772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1135006070465789987) (lf 9002956971651933814852) (lf 1286173)) (node (lf 516143) (lf 7896017206044386557996) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 111057050353700) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 74774038937608) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 1135039058432458864) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 1135006070466052148) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242088) (lf 122607492759602) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293509) (lf 972854492574449676) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 990889780730806308) (lf 1204357)) (node (lf 102816082665643) (lf 810727102059282448) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079631) (lf 1008906378532257846) (lf 16175079631) (lf 16175079631)) (node (lf 16577880243) (lf 107758515421244) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605194) (lf 3359103) (lf 93465736609834) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 1116978477548437532) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272279) (lf 9298276029010826690656) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 1004421477716131914) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 98966516678788) (lf 1597504) (lf 8117513249515194957880) (lf 98966516678788)) (node (lf 67624059232307) (lf 131953878499386) (lf 67624059232307) (lf 67624059232307)) (node (lf 876645) (lf 882810539720867852) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 8559919828922833928200) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 1080966176089964602) (lf 1044943972449714246) (lf 221199)) (node (lf 1613893) (lf 963864884029325356) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 860280998456541222) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195173) (lf 8560280116893024223240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 120952453562404) (lf 4630618117)) (node (lf 59926403964965) (lf 95667980976156) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 963883575726948416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 127558314950716) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11611119757) (lf 837759150552727568) (lf 7969822200036403380274) (lf 11611119757)) (node (lf 64325524332597) (lf 95669054717996) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 1004400582565707784) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615723) (lf 1044950569250971730) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416376969) (lf 16913031292) (lf 1044942872669356092) (lf 12416376969)) (node (lf 35738222026797) (lf 136353267253326) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 990868890211549196) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 7231889363602151653384) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 9003056058540317540434) (lf 1564823)) (node (lf 7047012421) (lf 1008901980485582894) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930605) (lf 105014501408806) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 7231889365801174908940) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 990902974870536228) (lf 11208351879)) (node (lf 11745452199) (lf 774704902110019612) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731908) (lf 963883575726997582) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147447) (lf 990899676537126980) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 89620667170844) (lf 9002920932959310135346) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 113261375242286) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 945860934235734024) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 122610042896472) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 1098999263142838332) (lf 6107144219)) (node (lf 68723570810925) (lf 136354475212896) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 122607492284452) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 7969822176946659196936) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 1008905279020466228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 122607492366386) (lf 16175194347) (lf 16175194347)) (node (lf 3277117) (lf 1044912086343712780) (lf 3277117) (lf 3277117)))) (node (node (node (lf 5033517067) (lf 3342709) (lf 8560118003799113007142) (lf 5033517067)) (node (lf 131953073684624) (lf 9297969746852769595420) (lf 131953073684624) (lf 131953073684624)) (node (lf 8191327264458147414166) (lf 1117010363385823316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 972886377539240006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 7453367412465659838520) (lf 5570453523)) (node (lf 1515577) (lf 102266795671606) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1098953083654496264) (lf 778327) (lf 778327)) (node (lf 140754468946164) (lf 127550597431391) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10478164982626875817996) (lf 107214598209590) (lf 9002983993249698086980) (lf 10478164982626875817996)) (node (lf 35738222010401) (lf 837764092986343468) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577781959) (lf 122609640030244) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 7969876220142187741192) (lf 3375377) (lf 3375377))) (node (node (lf 10847144912192639614982) (lf 702640711002193936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1810573) (lf 8265123228703135580212) (lf 1810573) (lf 1810573)) (node (lf 1657395039200706664) (lf 122607895019576) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227975) (lf 9003056020057410568204) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 891806189405683748) (lf 155653)) (node (lf 819750800901554310) (lf 98965710602256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339945998) (lf 9298239976024551850036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2105585) (lf 972882535221231672) (lf 2105585) (lf 2105585))) (node (node (lf 11476787339) (lf 3473785) (lf 7969885243834116915238) (lf 11476787339)) (node (lf 32439284424723) (lf 837755296893321244) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348821) (lf 1117015860944044116) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 1044943978019749958) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 12080021539) (lf 882806689282687032) (lf 12013723795)) (node (lf 1405158271937331252) (lf 119858981978166) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 1099005867393450088) (lf 1056891) (lf 1056891))) (node (node (lf 10537361549) (lf 1135014320695902262) (lf 7969939304621831503942) (lf 10537361549)) (node (lf 11806492703664705601568) (lf 9297996777246626889772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 120952655151140) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 7969885227341442498568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3408215) (lf 891813885987192868) (lf 1335431)) (node (lf 129204227498123) (lf 1008885487811166224) (lf 129204227498123) (lf 129204227498123)) (node (lf 1974417) (lf 963872580610555962) (lf 1974417) (lf 1974417)) (node (lf 68727597867123) (lf 111057050353724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95118293049483) (lf 3506559) (lf 8560181056392919564330) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 981870486714220572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 860264503768612872) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 1044957722653294666) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237127) (lf 14362632278) (lf 972878681830260792) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 14362001472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 1004411577950584844) (lf 942115) (lf 942115)) (node (lf 2056439) (lf 74770817515528) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 5637668899) (lf 9002983996548232970314) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 8265105209906579554348) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 882796792805621798) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 765688905285795852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3473761) (lf 945863679390810148) (lf 1155205)) (node (lf 59927477723173) (lf 113260167282716) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 136347495596096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 891820491177246788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 107212048072720) (lf 945853783786094642) (lf 9731956875)) (node (lf 12416622771) (lf 113261241024556) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956382669815962) (lf 74773166522376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1098993770618060882) (lf 8255135803) (lf 8255135803))) (node (node (lf 1777825) (lf 94568939257900) (lf 1098987168514752572) (lf 1777825)) (node (lf 68723570860085) (lf 16643981396) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 105012756578316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 801715504489578504) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 119859854393428) (lf 9003056061838852423768) (lf 4362346525)) (node (lf 7047159877) (lf 9297978767246163886132) (lf 7047159877) (lf 7047159877)) (node (lf 13429788191944845590572) (lf 882798991828877354) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424565) (lf 9002812825677532119052) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 118754504278052) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 8855211860285916020764) (lf 16040452239) (lf 16040452239)) (node (lf 65426915254355) (lf 8265105228598277226574) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130791) (lf 107764958199876) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 85767544659996) (lf 9003001997752602951730) (lf 9731940489)) (node (lf 101717107957911) (lf 100067638165556) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 1004421473286946824) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 1044956072647655516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 98966985769012) (lf 8117459212916736180292) (lf 14698127515)) (node (lf 95509714830349899919622172) (lf 6641611587432091074604) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1892455) (lf 107764957872164) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 882780298319200264) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 15772377291) (lf 8043708256622689763380) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 909824987639660594) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 8560172032700990390284) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3440975) (lf 93465736462372) (lf 155655)) (node (lf 8486322024707295297670) (lf 113259361976336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 9297996782744185028662) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 1044940129259290680) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 3219847) (lf 828755793951522858) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 8855274910680699322396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769431) (lf 8855419057754612645974) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 122608834936902) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 12215148598) (lf 8560181064089500958776) (lf 14161436819)) (node (lf 12416639157) (lf 138550679928886) (lf 12416639157) (lf 12416639157)) (node (lf 106390194929471084095537184) (lf 801717705861644300) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 6272523563778688778248) (lf 1007735) (lf 1007735))) (node (node (lf 14832345229) (lf 102265520816186) (lf 8117540278809540624454) (lf 14832345229)) (node (lf 581699) (lf 981879282807078956) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 127558314950692) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 9002902895471056437256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3359067) (lf 101162317971492) (lf 1597579)) (node (lf 8633913991695816810658) (lf 8265069165716397735952) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 7896134307331279798330) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 118760074313788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743109) (lf 13086916643) (lf 972870985248866346) (lf 95117487743109)) (node (lf 33538930286643) (lf 8265105201110486532124) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 74773166325768) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 1098989367538212938) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429642899) (lf 15033720928) (lf 1044936275868319800) (lf 14429642899)) (node (lf 138001260044443) (lf 16643981376) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 945860934504169484) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 990866690986508296) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 136350381572160) (lf 9003056054142271029322) (lf 1564833)) (node (lf 118211393151111) (lf 8855446056262632734764) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 909832139229970470) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 891789696731217932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 107759387836452) (lf 2617319431)) (node (lf 11611226252) (lf 123155772080156) (lf 11611226252) (lf 11611226252)) (node (lf 51132995625029) (lf 1008926169741606976) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 909834883244310596) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 1098976173398392882) (lf 13892706443)) (node (lf 134152768102578) (lf 123156845821996) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555816989) (lf 1004410478170505224) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 990910671653404760) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458889) (lf 1008913530458210348) (lf 1098993765584617532) (lf 12416458889)) (node (lf 35738221977645) (lf 131955757547606) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047258181) (lf 105014500835364) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 8560090965708674318344) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 136347495596067) (lf 1098999263142969436) (lf 6510092321)) (node (lf 1477237858288320580) (lf 8043618184630142189620) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7584211047) (lf 1004423674591936554) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 8560117989505461846028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 1098999263142838308) (lf 9731907719)) (node (lf 11745468561) (lf 6862999529118679597084) (lf 11745468561) (lf 11745468561)) (node (lf 135804250415315) (lf 8265123242996786741326) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 1098986069003329604) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 981891931620196380) (lf 909828284765143096) (lf 10805715081)) (node (lf 100617327796375) (lf 12080283700) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 1044940126038065160) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 120953527591004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 963877534721294388) (lf 7969939303522319876164) (lf 14698111115)) (node (lf 532543) (lf 6862999537914772619308) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 108858027065380) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 972852292208787464) (lf 3211529) (lf 3211529))) (node (node (lf 10773348923200854310916) (lf 1117015865977405536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1810635) (lf 981883680853753908) (lf 1810635) (lf 1810635)) (node (lf 8855513644349823500462) (lf 990896933328093234) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178821) (lf 8560181039900245147660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 891810587452260388) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 136349106503696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843407) (lf 1135007169977516086) (lf 1843407) (lf 1843407)) (node (lf 16443662547) (lf 1098983324787834936) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 972870983906459690) (lf 80999653353768227677749252)) (node (lf 133602945179827) (lf 981870486714056732) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901717) (lf 9150593986731289870426) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554745) (lf 1004418179181199434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1482909) (lf 524323) (lf 8560199078488010473528) (lf 1482909)) (node (lf 136351858475188) (lf 117660227125306) (lf 136351858475188) (lf 136351858475188)) (node (lf 17248821465) (lf 105012756185100) (lf 17248821465) (lf 17248821465)) (node (lf 974943) (lf 7305541231908302716936) (lf 974943) (lf 974943))) (node (node (lf 270351) (lf 981891933633462330) (lf 8560280150977884684358) (lf 270351)) (node (lf 1630403) (lf 1135001672419377196) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 134153237332004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 8560262102494514708488) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 111055640952868) (lf 2483101701)) (node (lf 1417261) (lf 8855419019271705673744) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 1135009369000935482) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 120952655151164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049477) (lf 10939924496) (lf 7231952437086679138354) (lf 95118293049477)) (node (lf 64325524299827) (lf 9150593952646429409308) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 1004393985495842824) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302006923448) (lf 990907373118521426) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237129) (lf 16644333688) (lf 945863679390810172) (lf 1237129)) (node (lf 1126004372998013082) (lf 119860592590926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 972854491702034444) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 747672308961034248) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 981897981551394894) (lf 9002984000946279481426) (lf 1564827)) (node (lf 1035945575395639430) (lf 9297969756748374245422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 990896932522786854) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 76973061996556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 1044943972181000228) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 6641602571436743295004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672078421) (lf 1135030259721961536) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982748852) (lf 1004418178778546244) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 7969885250431186681906) (lf 7600842263877932630150)) (node (lf 65424767508531) (lf 98967723868206) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057749) (lf 909832137216704520) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 1044957723592818776) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878685320429704) (lf 927848737299611694) (lf 1098997064119550012) (lf 972878685320429704)) (node (lf 68723839311917) (lf 131956025983066) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 93464864047140) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 7305739390291907379208) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319057) (lf 1008923975214694486) (lf 1319057) (lf 1319057)) (node (lf 12175328519692063694914) (lf 98961684168756) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927759) (lf 860288695843356722) (lf 7449927759) (lf 7449927759)) (node (lf 3506491) (lf 891789696731414540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3228021) (lf 828753594928267302) (lf 1812045835)) (node (lf 11678351504) (lf 8043591149838238384156) (lf 11678351504) (lf 11678351504)) (node (lf 118211661586583) (lf 981902372551442516) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 1004413780866187334) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 1080953531236483100) (lf 101162318004280) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 131953475846196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 74774039224328) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 1098999263142862940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537319477261) (lf 1135006070465912884) (lf 8117540277710028996676) (lf 33537319477261)) (node (lf 1564859) (lf 8264952087519248678956) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 122609103093796) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 1098953083654209544) (lf 3244301) (lf 3244301))) (node (node (lf 30239724199943) (lf 1135039060579942512) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832722061) (lf 8043744285419708792884) (lf 14832722061) (lf 14832722061)) (node (lf 1657386792662171752) (lf 1098983324385181746) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342661) (lf 9002983962463372509196) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1044932977064558628) (lf 1335429)) (node (lf 96218878664843) (lf 810727103401459728) (lf 96218878664843) (lf 96218878664843)) (node (lf 15101190289) (lf 8265105215404137693238) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 122608700391484) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 7305793452179133595690) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 1134992876326354972) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885015) (lf 12818571300) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 990902975072010314) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237015) (lf 13825761358) (lf 8560235107285029503032) (lf 1237015)) (node (lf 32439015923739) (lf 136351925076026) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 882782499154460684) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 630578721870413832) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 1080971125435793466) (lf 9003056051943247773766) (lf 778267)) (node (lf 6778691653) (lf 981879282807242796) (lf 6778691653) (lf 6778691653)) (node (lf 136355549880550) (lf 860285396503117862) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227941) (lf 990866692060708872) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 127550328635428) (lf 4630814725)) (node (lf 33538124898317) (lf 98966515908636) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970954113218) (lf 1008919572671742016) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676543674628493180980) (lf 7248535612) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6346382602072256233604) (lf 878304191582781456) (lf 8117396152626348228658) (lf 6346382602072256233604)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675210) (lf 860288693024784392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1044957723190165586) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563860617) (lf 810742495423397932) (lf 1098986069003108412) (lf 14563860617)) (node (lf 35738222026781) (lf 138552290541646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1004423672578670604) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 7305676339897124077576) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 1135020368882270286) (lf 8560280160873489334360) (lf 1826967)) (node (lf 4765294601) (lf 7896134300734210031662) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314408036) (lf 122606687453222) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 7305676342096147333132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 990907372917112868) (lf 13355835527)) (node (lf 11745452175) (lf 7600833263271384809500) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262711230546) (lf 981897974504915022) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7986896951) (lf 1004423676336767044) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784712) (lf 927831143905607708) (lf 9002956961756329164850) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 11677630510) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861204) (lf 945830694914506760) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732084845) (lf 1098997064119550015) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 127550597431356) (lf 6107389979)) (node (lf 68723570810909) (lf 138553498501216) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 105015708942372) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8117396129536604045320) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 1080962874132135988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 882810542271004722) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 76973062193164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 882796790993616934) (lf 9597722763)) (node (lf 16107552912) (lf 6863008536317934354460) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571222) (lf 1135024762163740756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 1004421477447696454) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237139) (lf 11544059948) (lf 7748515317645549535288) (lf 1237139)) (node (lf 35737953558581) (lf 12214337590) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1099000913752653832) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 127558314983528) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164998020239958042) (lf 963877534855512118) (lf 8560280149878373056580) (lf 10478164998020239958042)) (node (lf 70922862567481) (lf 7600896322462261133356) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781927) (lf 118760074313764) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 8117450172732132589576) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 702640712344371216) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832672909) (lf 8855419039062914973748) (lf 14832672909) (lf 14832672909)) (node (lf 16175194345) (lf 882810542673657912) (lf 16175194345) (lf 16175194345)) (node (lf 3424585) (lf 91263491948580) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 972870983906312228) (lf 286725)) (node (lf 1035927981531652258) (lf 100065222246416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339913230) (lf 837769590544482358) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 972878680957845560) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 3506553) (lf 8117540261217354580006) (lf 13624270987)) (node (lf 63225878470707) (lf 837755298235498524) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973401685) (lf 1135030259721961556) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943288) (lf 1044943972181205062) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 12080930868) (lf 9002893914660080746552) (lf 14161207443)) (node (lf 11511308769138242404404) (lf 123157516910646) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1843297) (lf 1004393985764278284) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 134153237332076) (lf 1056887) (lf 1056887))) (node (node (lf 14832345243) (lf 102265520652346) (lf 8117513257211776352326) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 927836086473326636) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161895) (lf 122610311200804) (lf 7584161895) (lf 7584161895)) (node (lf 3473693) (lf 8117459179931387346952) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3424599) (lf 972878680487821348) (lf 1597575)) (node (lf 102816082649227) (lf 1134986279256588304) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079569) (lf 1008908577555349562) (lf 16175079569) (lf 16175079569)) (node (lf 66528306159701) (lf 122609103093820) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537246859) (lf 3539327) (lf 891806191956049962) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 1008892084881096732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104575551798932480008470554) (lf 630578720997998600) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185305) (lf 111057922941002) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1499287) (lf 14362894422) (lf 9002983986652628320312) (lf 1499287)) (node (lf 102816351084699) (lf 14630469696) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 909832137485139980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 882780298319003656) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 5637693504) (lf 8560280153176907939914) (lf 1319067)) (node (lf 6912860231) (lf 9150548925446248644652) (lf 6912860231) (lf 6912860231)) (node (lf 7449960523) (lf 1004410480183771174) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 828739301008506892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 972885277557686308) (lf 13221601413)) (node (lf 59926403915789) (lf 10469670940) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076883) (lf 138546787287104) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028021) (lf 891820484734795844) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 972875381952970802) (lf 9731956871)) (node (lf 134702591025331) (lf 11543412780) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 122604673794056) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1098993765584724050) (lf 16980599027) (lf 16980599027))) (node (node (lf 1515657) (lf 107213926957100) (lf 1044946171204288572) (lf 1515657)) (node (lf 33539064438813) (lf 16912449620) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 76973062479884) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 7231925392399170682888) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 123156241842260) (lf 1098997064119713880) (lf 6509830173)) (node (lf 5973254153) (lf 837768491032854580) (lf 5973254153) (lf 5973254153)) (node (lf 13429788193594314358828) (lf 1004410480452206634) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359031) (lf 828739301277106188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1098997064119549988) (lf 1122313)) (node (lf 96218744414351) (lf 9150359765465805717532) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 8855401038958056620110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 107759388057668) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 107212853379100) (lf 9003056040948131495986) (lf 9731940489)) (node (lf 135802102669491) (lf 102266661453876) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 990896930509520904) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 1044956066809110620) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 98961684070435) (lf 8560181070686570725444) (lf 12550627475)) (node (lf 95509714816837451367415836) (lf 6715398563727063498796) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047274567) (lf 107758515421220) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 891787497708158984) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 8265069185507607035956) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 972882534818578482) (lf 16040911055) (lf 16040911055)) (node (lf 3506497) (lf 882782500026875916) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 828760191729549348) (lf 155659)) (node (lf 1400875) (lf 9664364560) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 100061195796534) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 1044957721445335096) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7231952432688632627242) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 9297996768450533867548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901719) (lf 9298140915524447191126) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955257345633878072) (lf 1098987168514957382) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286291) (lf 13087719478) (lf 891813888537444408) (lf 1286291)) (node (lf 136901614297269) (lf 12482773050) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 860288693293219852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 6789032397843495747592) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084556) (lf 107214866645050) (lf 8560262136579375169606) (lf 990879889489084556)) (node (lf 614467) (lf 1008900880973955116) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 12818677796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 8117513223126915891208) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1098979471933243428) (lf 1597587)) (node (lf 8633859947400709554314) (lf 981863889644453904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026200147) (lf 8265069188806141919290) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867061) (lf 118753631862844) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95118293082253) (lf 119859854393379) (lf 990885383758381098) (lf 95118293082253)) (node (lf 31339638579237) (lf 8265123215508996046876) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 122604673597448) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 972892981051457618) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159239) (lf 15033983072) (lf 9003056044246666379320) (lf 12282159239)) (node (lf 855786745484361882) (lf 16912449600) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 945832893937762316) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1044909887320260616) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 138549404860480) (lf 1098989367538319434) (lf 1826977)) (node (lf 1035945575865442498) (lf 9150593961442522431532) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 945860936248999974) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 972854491231846412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 1098986069003108388) (lf 4764803079)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 1080983764853276736) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863540) (lf 1004413780731969604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 11745222791) (lf 10940022812) (lf 7305793456577180106802) (lf 11745222791)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 891817738707189768) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 1004423677678944344) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942537) (lf 1080958479508570156) (lf 990910671452045372) (lf 14563942537)) (node (lf 35738221977629) (lf 136353804124246) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 91265840758820) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 9002812823478508863496) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319069) (lf 136352529055828) (lf 1099005860212736104) (lf 1319069)) (node (lf 1477237858288320520) (lf 8264979113515059462196) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7584211023) (lf 1044940128319766570) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 828739304498331660) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 127550597431332) (lf 79174032212100)) (node (lf 16174669997) (lf 810733699129049116) (lf 16174669997) (lf 16174669997)) (node (lf 135804250415303) (lf 9298140911126400680014) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1099000917779185732) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 1008892084880695324) (lf 972878680487854136) (lf 1187977)) (node (lf 135801968418983) (lf 117659824472116) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 1044909887320743944) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 122610311331932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 981891933230809140) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 516155) (lf 810742495222071340) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 122608834625572) (lf 16040927463) (lf 16040927463)) (node (lf 3227913) (lf 990866690986704904) (lf 3227913) (lf 3227913))) (node (node (lf 10773348927598900822020) (lf 1135030264486920288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663117) (lf 1008905279020630068) (lf 1663117) (lf 1663117)) (node (lf 1974385) (lf 1044940128856637490) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 891789699281633292) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 945853783786012708) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 138548129792016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974479) (lf 8265069186607118663734) (lf 1974479) (lf 1974479)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 990885382684377130) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 1008892084880932892) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120967257) (lf 9298167939321234718810) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456473) (lf 972888583004946506) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1482885) (lf 1335360) (lf 9002920936257845018680) (lf 1482885)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 76972189777932) (lf 15101272225) (lf 15101272225)) (node (lf 909407) (lf 7969624018563054534664) (lf 909407) (lf 909407))) (node (node (lf 778273) (lf 1008908582051905594) (lf 990900776921169990) (lf 778273)) (node (lf 1663171) (lf 8043708252224643252268) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 134148203995172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 972852293551194120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 115454224334884) (lf 4630585349)) (node (lf 33538124898341) (lf 9298140877041540218896) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 9298167921729048674362) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 122610311200828) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 878297594512916496) (lf 7305739413381651562546) (lf 10537246853)) (node (lf 64324987412517) (lf 9298167905236374257692) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410684874907) (lf 860280996443275272) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854496202495295672) (lf 1004423677276291154) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1515671) (lf 16644595832) (lf 972885277557686332) (lf 1515671)) (node (lf 9224227823600260169882) (lf 123159127523406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1004421473555382284) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 6789167505832317108232) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 8560280157574954451026) (lf 1826971)) (node (lf 8486466157489704943750) (lf 837765193840148526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126030764498567338) (lf 1004423674323501094) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506479) (lf 6789167508031340363788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 108858899480612) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 6715389547731715719196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 1135039055815114816) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 972885278027612228) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 837759151358033948) (lf 8560181060790966075442) (lf 1187857)) (node (lf 31339772698647) (lf 102266258800686) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555767837) (lf 909801897895477256) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 118760074477656) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 107214061338670) (lf 1044956066809086012) (lf 1269787)) (node (lf 68723839311901) (lf 136354072559706) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 122606955348004) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 7453313342881852227592) (lf 17249018081) (lf 17249018081))) (node (node (lf 1843361) (lf 1008923977362178134) (lf 1843361) (lf 1843361)) (node (lf 12175256455500754599946) (lf 963869282075672628) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 972854491232043020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3277173) (lf 7231952430489609371686) (lf 2885787659)) (node (lf 16107552940) (lf 8264952078723155656732) (lf 16107552940) (lf 16107552940)) (node (lf 135804116066455) (lf 1008923970718318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295481) (lf 945864779774967878) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422773267) (lf 1080971123422527516) (lf 1098979471933276216) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 136351522422836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 122604674187272) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 1099000919389798492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 878304194132918326) (lf 8560262135479863541828) (lf 51131384569869)) (node (lf 1564855) (lf 9297969755648862617644) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 115461539381284) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453))) (node (node (lf 56628540203047) (lf 85771570872336) (lf 56628540203047) (lf 56628540203047)) (node (lf 1810629) (lf 8265105214304626065460) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 1099000916571226162) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162439) (lf 8560280119092047478796) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1098976173398310948) (lf 1597573)) (node (lf 129204361732267) (lf 9297969740255699828752) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174932113) (lf 8265123229802647207990) (lf 16174932113) (lf 16174932113)) (node (lf 16846315699) (lf 108858027065404) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605188) (lf 3408255) (lf 8560172049193664806954) (lf 9887652997286160605188)) (node (lf 133603213598867) (lf 7896134290838605381660) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950553) (lf 105014501302310) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283577) (lf 1004423676739420234) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175955) (lf 13826023502) (lf 9002956965054864048184) (lf 3691175955)) (node (lf 67623924949035) (lf 138550948364346) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 1004410478438940684) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 765686706262540296) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 1135009371618508858) (lf 1098987168515063878) (lf 188431)) (node (lf 11953940565910645915652) (lf 1008900880974118956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880548) (lf 860288695038050342) (lf 136355549880548) (lf 136355549880548)) (node (lf 3260709) (lf 9003001974662858768392) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 7248248868) (lf 9463472261)) (node (lf 59927477723179) (lf 100066027552796) (lf 59927477723179) (lf 59927477723179)) (node (lf 981902380672499858) (lf 117653516222528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 14966161468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 89619861864464) (lf 8560118010396182773810) (lf 3154255887)) (node (lf 64325524299813) (lf 100067101294636) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 828737104602660872) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 115461539594322) (lf 8389615675) (lf 8389615675))) (node (node (lf 14564139159) (lf 878300894926897196) (lf 972886377069330492) (lf 14564139159)) (node (lf 68723839311931) (lf 14362001492) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1044940126306500620) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 8560054936911655288840) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 117653516222531) (lf 990910672525819992) (lf 1564815)) (node (lf 7047159879) (lf 6863008549512073887796) (lf 7047159879) (lf 7047159879)) (node (lf 110016824881924623630630956) (lf 1098983323579875366) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277107) (lf 7969759128750899150860) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1098993765584617508) (lf 11208417415)) (node (lf 16040452267) (lf 774704903452196892) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262711230532) (lf 1008919572671791182) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7986798647) (lf 1044942878508122180) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971768328) (lf 927848736091652124) (lf 8117540267814424346674) (lf 1224996691971768328)) (node (lf 65424633258007) (lf 123156980039726) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492374438441861148) (lf 1004418174752014344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 1098997069152944216) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 1099005860212703292) (lf 10537361555)) (node (lf 68723570745373) (lf 136355548954736) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 122607894986788) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560117987306438590472) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 1008926174237950042) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 1135006070465888308) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 882803389875388466) (lf 16175194319) (lf 16175194319)) (node (lf 3375425) (lf 1098955282677465100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10403029131) (lf 3408249) (lf 891803990382575654) (lf 10403029131)) (node (lf 16107536528) (lf 819740898383806492) (lf 16107536528) (lf 16107536528)) (node (lf 9076798002144061472918) (lf 1008926169741606996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 990900782491205702) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269907) (lf 13087637548) (lf 7969876246530466807864) (lf 1269907)) (node (lf 66524279136309) (lf 113261912113206) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 105012755988492) (lf 1843423) (lf 1843423)) (node (lf 140754468946140) (lf 1099005860212703295) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85837127663781805736280076) (lf 981891933365026870) (lf 9003002007648207601732) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 837764094328520748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 118753631862820) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 8560172030501967134728) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 8264843985735028801552) (lf 127005875364007) (lf 127005875364007)) (node (lf 120959836651660) (lf 9298140896832749518900) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974511) (lf 882806688410271800) (lf 1974511) (lf 1974511)) (node (lf 3162443) (lf 828755793682972708) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 990885382684229668) (lf 548869)) (node (lf 1035923583015338118) (lf 102264245534736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 837769591886659638) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 1004421476508172344) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3539321) (lf 972868786225610790) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 7896044218846057807900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882133) (lf 1135043453861691476) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 108864469827654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 12080144436) (lf 7969885253729721565240) (lf 12013756563)) (node (lf 1405189058262908980) (lf 131953610063926) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12987084341976450695256) (lf 860280996711710732) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056879) (lf 134148204101727) (lf 1056879) (lf 1056879))) (node (node (lf 10805813389) (lf 927843788759089210) (lf 8560235114981610897478) (lf 10805813389)) (node (lf 1597507) (lf 94563637657644) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 127556167467044) (lf 8121032807) (lf 8121032807)) (node (lf 3490077) (lf 8560181037701221892104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3473751) (lf 990893079265738788) (lf 1204363)) (node (lf 129205167055019) (lf 927820693713305616) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406352) (lf 1080966172667019322) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329415253) (lf 115461539381308) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11610988683) (lf 89620667195420) (lf 8117477213021594533930) (lf 11610988683)) (node (lf 8929061901273685835922) (lf 1116978477548601372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1004379691844468744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 122609103372362) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1761431) (lf 14631067738) (lf 8560280143281303289912) (lf 1761431)) (node (lf 138001260109995) (lf 15033172032) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 909804096918732812) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 891787497707962376) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 123156241842240) (lf 990902975944425546) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 8265123224305089069100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266859) (lf 891817740720455718) (lf 8255266859) (lf 8255266859)) (node (lf 3326247) (lf 76969840771084) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3514795) (lf 990899676335603748) (lf 1613957)) (node (lf 59927477723149) (lf 117658213859356) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933972369477) (lf 1008923970718318656) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 1004411581708681284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 990889780730888242) (lf 11745239183)) (node (lf 16443154611) (lf 117659287601196) (lf 16443154611) (lf 16443154611)) (node (lf 53332555817045) (lf 882810539452432392) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 1099000918718709842) (lf 16980599019) (lf 16980599019))) (node (node (lf 1777801) (lf 927836092177694764) (lf 990907372917112892) (lf 1777801)) (node (lf 68723570860077) (lf 119861129461846) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 1098983321835044876) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 7305712368694143107080) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 123158389325908) (lf 1044956067077619804) (lf 4362346513)) (node (lf 7046995977) (lf 837768492375031860) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 1004418177033715754) (lf 1957999) (lf 1957999)) (node (lf 3227961) (lf 7231952416195958210572) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1140924423) (lf 3441009) (lf 1044956066809085988) (lf 1140924423)) (node (lf 131403384938639) (lf 9297933718055750565916) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 9150548944137946316878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 122608700719172) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 963877533110681628) (lf 1098976173398786098) (lf 10805715085)) (node (lf 101717107859607) (lf 12080119860) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 990866691188293640) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 1044957723861254236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 98961684193332) (lf 891820485607211076) (lf 14698111123)) (node (lf 95509714830349899516968988) (lf 783720897457799212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047274535) (lf 122608700391460) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 909801896486076424) (lf 3326211) (lf 3326211))) (node (node (lf 10773132750418740527108) (lf 1080987068958376032) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 9298086853637220974644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 972875382422962226) (lf 16040911023) (lf 16040911023)) (node (lf 3522881) (lf 7969885229540465754124) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3490127) (lf 97860561813540) (lf 286739)) (node (lf 32438747504683) (lf 123154966773776) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 1008906378532094006) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 101162318291000) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 3391869) (lf 7969822195638356869162) (lf 1155085)) (node (lf 102816619602099) (lf 85767544635420) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510288981) (lf 9298167937122211463254) (lf 6510288981) (lf 6510288981)) (node (lf 136905775554793) (lf 1099000917913403462) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1482899) (lf 12483584058) (lf 9002902921859335503928) (lf 1482899)) (node (lf 16711622839) (lf 113262180548666) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450662432) (lf 828739303625916428) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007711) (lf 630578718649188360) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 963877535123947578) (lf 972886378411655238) (lf 270363)) (node (lf 680003) (lf 1080958476085624876) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 7248535588) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 9002956938666584981512) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 107756703416356) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 1008885487811330064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 963872580610719802) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306045013) (lf 122610042732604) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537279629) (lf 138551552344099) (lf 1044928579286925354) (lf 10537279629)) (node (lf 64325255864371) (lf 9298140883638609985564) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 860278797419986952) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812229816) (lf 972892974609006674) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429642887) (lf 16107462768) (lf 1098979471933669432) (lf 14429642887)) (node (lf 1126004372998078634) (lf 13825114190) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 1004418175020449804) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 74774038741000) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 113262784577614) (lf 8117540285406610391122) (lf 1269911)) (node (lf 963883583311200390) (lf 9298167914032467279916) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 972882534013272102) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 990868890009763852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 972886377069330468) (lf 4765048839)) (node (lf 25841409253391) (lf 136349911810076) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 1135026961187029056) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498612) (lf 945863686705791044) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706439) (lf 13087506460) (lf 8560172053591711318066) (lf 13892706439)) (node (lf 31339772796967) (lf 136350985551916) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 891787499385962504) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 1044953873624399960) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139169) (lf 878301994572759086) (lf 1044953867785797692) (lf 14564139169)) (node (lf 68723839311925) (lf 138552827412566) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 122606686879780) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 828737102253850632) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813393) (lf 138551552344148) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 8855274923874838855732) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 105014769844266) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 9002839847275296391180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3539313) (lf 1099005860212703268) (lf 1138699)) (node (lf 16174669969) (lf 810733700471226396) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 9150593980134220103758) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 909835989198389318) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 1008895937198424092) (lf 990893079265771576) (lf 1319057)) (node (lf 7010591510958326464662) (lf 119858847760436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 1044957718224109576) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 1098999263142838335) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8043618171440365453450) (lf 1008913530995081268) (lf 8560235113882099269700) (lf 8043618171440365453450)) (node (lf 516151) (lf 810742496564248620) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 111063492804644) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 1044909887320457224) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 1117024662070427760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832722117) (lf 1080962874132299828) (lf 14832722117) (lf 14832722117)) (node (lf 70926084186217) (lf 1044932977064927282) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260741) (lf 8560262104693537964044) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 972875381952888868) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 774698305040252944) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695889) (lf 963870381587464246) (lf 1695889) (lf 1695889)) (node (lf 16577880275) (lf 107764957872188) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 1044928579018129450) (lf 9887652990688889487364)) (node (lf 133603213615283) (lf 1080949679992602652) (lf 133603213615283) (lf 133603213615283)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 972888576562495562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147990661) (lf 548928) (lf 7969939296925250109496) (lf 12147990661)) (node (lf 33539064487979) (lf 123157785346106) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005191840) (lf 122604942229516) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 115457138689183988937637950) (lf 8117197971152999383048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 1008913531397734458) (lf 9003002008747719229510) (lf 221207)) (node (lf 1728707) (lf 8265069181109560524844) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 134155384815652) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178789) (lf 9002983960264349253640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 118753161871396) (lf 2483134469)) (node (lf 24741897609229) (lf 94568469331996) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 113255335444544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389300) (lf 127556167467068) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11610988677) (lf 878301992559493136) (lf 7748461271151486107698) (lf 11610988677)) (node (lf 33538930286629) (lf 9298275991627431346204) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855771) (lf 860285394489851912) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 1044950575089516626) (lf 2056315) (lf 2056315))) (node (node (lf 1777815) (lf 16912769148) (lf 990899676335603772) (lf 1777815)) (node (lf 35738222026805) (lf 131955220676686) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 990896930777956364) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 765686707470549000) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 9003002015344788996178) (lf 1237135)) (node (lf 5973270597) (lf 9297996778346138517550) (lf 5973270597) (lf 5973270597)) (node (lf 68727060930667) (lf 1044940128051331110) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 765688906493804556) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 1098987168514752548) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 6862963500321660567580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 1135043453861691456) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 1004421477313478724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 878304192388087836) (lf 9002902918560800620594) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 11677466670) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 1004413776705437704) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 118754504335448) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 120953527566396) (lf 3959660571)) (node (lf 33538661785629) (lf 131956428636256) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564517) (lf 105015306240036) (lf 7852564517) (lf 7852564517)) (node (lf 1157563659344281824) (lf 7748461248061741924360) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1335331) (lf 1080981571400237142) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 981883680853590068) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 105015306321970) (lf 7449731119) (lf 7449731119)) (node (lf 3178813) (lf 990868890009960460) (lf 3178813) (lf 3178813)))) (node (node (node (lf 5033271307) (lf 3309941) (lf 7969822193439333613606) (lf 5033271307)) (node (lf 131953073684624) (lf 8855247889082935050268) (lf 131953073684624) (lf 131953073684624)) (node (lf 9076798002144061571270) (lf 1080981565829988436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440164409) (lf 1004418178912763974) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5570256915) (lf 1134996726765027356) (lf 7305793459875714990136) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1098983321566609416) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 127556167499880) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478020867438799962124) (lf 927848737836482614) (lf 972885278900027460) (lf 10478020867438799962124)) (node (lf 1564847) (lf 819749694476828716) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 115455096930340) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 7748515291257270468616) (lf 3326221) (lf 3326221))) (node (node (lf 10847144907794593103878) (lf 6641530507245635469328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613965) (lf 9298122882434240004148) (lf 1613965) (lf 1613965)) (node (lf 1657395039200723048) (lf 105015708975160) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211591) (lf 1044912086612508684) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 101159096746020) (lf 1138823)) (node (lf 102815948431499) (lf 837748701165731856) (lf 102815948431499) (lf 102815948431499)) (node (lf 1974497) (lf 9298276005921082507318) (lf 1974497) (lf 1974497)) (node (lf 16309182643) (lf 122608834625596) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 3441023) (lf 882798992701292586) (lf 86321394720907)) (node (lf 6863008549520194945170) (lf 8265069172313467502620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354476007638) (lf 107764958093380) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 1044946177043005514) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838921751) (lf 1335380) (lf 8117540271112959230008) (lf 5838921751)) (node (lf 67623924883483) (lf 13825065024) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 891817738975625228) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 801715503818375176) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 1135014320964337722) (lf 9002956974950468698186) (lf 778263)) (node (lf 125357547602052) (lf 1116987273641623596) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 105014501015590) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 1044909887589253128) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122437) (lf 3408225) (lf 134148203708452) (lf 1122437)) (node (lf 59926403964941) (lf 102265050841116) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089988771729391762) (lf 119852807913536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 134148203995196) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 9002839868166017318962) (lf 5301739535)) (node (lf 11363716799950966136882) (lf 102266124582956) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675162) (lf 1004403881100640264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 115455969452114) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319049) (lf 837764099630121004) (lf 990900775847247932) (lf 1319049)) (node (lf 33539064504365) (lf 15033172052) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 1044912086343999500) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 765686710691774472) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 117660831105108) (lf 9003002018643323879512) (lf 8191210140627507527822)) (node (lf 5973270537) (lf 819754092523339828) (lf 5973270537) (lf 5973270537)) (node (lf 13429734148749317144620) (lf 1098969576328912934) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309875) (lf 8117333081340843999244) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 990910671452045348) (lf 13355901063)) (node (lf 11745419407) (lf 8043555121041219354652) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1135020364117213262) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1044942872669577284) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 85767544397852) (lf 8560262125584258891826) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 972882532000006152) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558077) (lf 1098997064119607384) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 7748524331441874059332) (lf 10537361547)) (node (lf 95507501207548606221221916) (lf 138554572243056) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443547845) (lf 12818284580) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 828737105475076104) (lf 3252619) (lf 3252619))) (node (node (lf 417827) (lf 1008926176385433690) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 927840484922605620) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 1004410480989077554) (lf 16175194287) (lf 16175194287)) (node (lf 3408193) (lf 7305793435686459179020) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476770955) (lf 3424633) (lf 909818389160493094) (lf 11476770955)) (node (lf 1466419) (lf 819740899725983772) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1117012562409111636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 990900776048754758) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1466515) (lf 11678277678) (lf 8117450199120411656248) (lf 1466515)) (node (lf 66524816023607) (lf 12214501430) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 76972189581324) (lf 1827035) (lf 1827035)) (node (lf 139105000128732) (lf 1099005865245966440) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10478164998020038606860) (lf 1008913531129298998) (lf 1044942872938086468) (lf 10478164998020038606860)) (node (lf 11806492703664705601592) (lf 8264979109117012951084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 122610042732580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 882780301003620360) (lf 3522833) (lf 3522833))) (node (node (lf 127005338427527) (lf 9297861653864642740240) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695823) (lf 8855446060660679245876) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 1004410481391730744) (lf 17248952553) (lf 17248952553)) (node (lf 3195211) (lf 93462515236900) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p34854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe940029247224a44440408fc9006e1d8483b925d0f521d6c3cb923ea4bb0014888808b211e168c92381d900de007c2978527042a09341034761800a02047e480370116423c2d1924703b2007c2a2852d0a4e159c8eb87970eb6212c292838b220e0f841d84005800a14bc29683a5224a4094936926b21fa010401780f1224607642a2852901fe42e4304925d0f2e1d6c3dc828d062a49cc84782310ec2096483b4761874a4494002902524da14bc296926b21fa010401780ff217207643048545224649743cb875b0202445c3b0844d223e212c1c785670a4a16841f79110a4e740940ec83a5224a0014297852d24da49ac87e8041005e03fc85c860901e21514891925d0f2e1d6c3dc828b059a040488b884b071e149c2d185250ace082483b525d83b249740f4526183b200dc12281ee8ec31e743b0887524c243b2938c5a10b7d49b6297852d056a42e401f80ff005d49ae01f90250076076400283a5224a1514297852d005e49ac3f887650f3e07b415a926ca4df076415e823503dd49b607f90b8a4d70e241ce844f0202445a931c5a3047e16fa92fc6e30b81001689190ed24be423c9318057220e159402a907700920084812823d0b4600040ed83a5224a1514297852b057a07a43cb875b0f461ea43dc81f9042e00141668315054e42e292fc05520ee076c1d291250a8a409415e912324be090c0f452658176060c0c381bea4c7498c9329024a4d31fb4933c87b10b1499602a907703b60e9489285450ffa07b20f5c1db0a8a40940f59122a4c74094010804900ae441c1dc90fd22461e5c3ad884b0f521e8c02a907703b615941c583a5224a1514297852b03f20b34931908f0b4608e4292860921720a9c18a821700ea01e47e483f12221498e891925f8a5214bc02b91070aca015483b87970eb61e8c02481db03ee093411683a5224a16042a2925f0ac1498615e86e30c75497e119879b0ebe216487683e90dc6489c8885251a4a21ea2925d25d22450e961d2924a83d707ac92ec24321d90e962af83a521f949663f887650f3e475a925c55f21fa156c890852f0a5a149c7018e0707720f1c8838f5900ae0ec401f840d005e04fc07d52498ec221d431d523f83b215140f787fd857a43b2314c67102620bca1d2c3a52222022c040908f1f9218a411b90248c530e9488892490fe21d943cf854524950e9692c83890a8a149c037802b003e48fc3f587ed0fe21d6c3af87650ffa212c42c879f24ba44842ad9025224644940ec92470b42170c0f783d70c520ffc29283b1074a441a92ec01f002e0f1c7ac925b81da01b292cce031c0e00e401a8fc91eb248f603e923ca47f0e242a2852700de00ac00f923f224a156c8919121204a16841dc9247220e0ec41ff83d70ffa1d6c92bc79723ad48fe1c48545073a14ac01580271c06381c22b844f223e445c220816b24b2441c1dd9257247d4966015852b004e11040b584a1087e0e242a2852700de007c00b8e031c0e0ec423983ff019606fc1ea81890ffa04643ad82a90f2e409489181d9248e07ba92bc4a1071201bc1dd8f59248603548129123248e168404b877107b149261c485450a5600ac01380811f9200e41ce9249220e0ee4890855b224a115c227911f24ab445c2558440a493149c015801f2491494e3fe925191121faa927c75f10b2170c926c6e321d9492e0408fc90072022c84781dd03d64092924c4070761491e11c8245211e01fc7e45245a24616841c690250abe44942a2852b00de00ac01383f71f9209141fa911f0dc2489c42b875b0ffa0f6425084a30882445a921c01f002e01b2920c7fd11121e5a91fcfc91eb248f603d923b827e04cc0df52398c3a1b5415252378ce204c423d5235838a068c285878b113620f2919c09b0ee31ff44448770a4631a3c34c8734a45f01fc05d522d8b2648ae34a86a50e6917162b982e700ba08222e0c5c50a321702914c141026a06fa913c5a10b85489612c822c81f703f407d81bea447140c2f484108e0308f480346ff8dfe1c6438051e583ca0b1c8f247a7847a48623b4c7690f4d483690687a8a4431c5c2fb8899243f226c431521591121ff23fac75b0fe9001600280030566485290ec8890f51486e0138118a433001400085a30429215609381be902f1d8440b475d8eba215290bc6e30b85485618b860905191ef63b087bc8fef1d743fb5213900221ec40a52118b86483e3fe920d9112215a905c73b0bed48263008596a40f03fc08c48058eca2012902c391073d480e44487a2a4031eec43d87aaa3ff040408c51fd908647ee435877aa3f304ac097802ea3ef04b4094802ea3eb048c090802ea3e71b240b184bea3e302f406d51ef80c208228f6c7cb113622321c1c36b070547ae041825b0461194e16180ff05451936329852b0c992c268f5830105f62c228f5cb2b05fa2bea8f4c33f1841479e8f3844508a243ea8f3d0fd0896445a8f2c0ff0c2a0a8a8f1c1a7035e06328f0c1cd024a054a8efc7210e3e06140c481bea3bb06a40d8818ca3b744a415e9026a3b30ee41e383c31f05475e0ec81eaa3ab40348ea91d7207e0ab4865500da01a0ae415582b72039475e15782bb201d475680691d4a17f03fc017853f0549403685f82b3057a403285fd02d056242fa8ead01f21620ad487a51d380b201740df51d1808604628e7c1cb0701) (ReplayFast.packedGroup 6 0x119e27c8466880b13ec20243d5871a0f521ecc38d07b10f4e1c683d2886f0e3c21b450b89ea142a283c4f50a0d142627a8508a5f3078c97c52ed83964bb296cc37325b10e7e1c8839ea573078495c52978a024a5a960c1e325814abe1b992aea54f02bc95352bd872e4af2981c1c925154a4e3a592448f1716a494940cd819a1e2a93fc61f24fd49862a99260a473079491c522586da4892980c55d240947ce27491f284d30ddc13444118a061042114c1e3045108b60f1822c8457078c11544bb89fe12ea1f3c39507cd194e0f2865285e30dd417842f586ea0bd217bc37505ed10ee1cb843a866b0dcc19a432f86e60cba196c373065908260f08208840b0784102420b83c2082a117c1e3045d47ae0f191ea853f079414f42a383ca0a8a221c397088510f61cb843c8407078410143b387260eca23fc50108fd11f6280847c88f7140423d42ef86ea0bba179c37505e50a9e0f282a68543079415042a583ca0a92118c1e304610ed61c983b487630e4c1d843ad87260eb21d7c393075d11061cb844088ef140423b44798a0211e228bc4fd0a2d130e27f84c2897f13fc25f44bd89fe12f2260c4ff09814bce1c992f2a5df0c3c97752b7872e4ada950c1e3254148de28092368f5307943d4462986ea18a22e2c1e10b894bfe02c82068f1b1e340d14829908e20a297dd2fb0c714bf610c832ca5f71fc443b52f984b6020c11652f780b24bc410352f58af615cc35642678e6a099c0df52f380c215f41da52f1819a032401752ef86ea199c09282f2a5db13d43a5850aa5d70cec973443f872e10fa974c35125cf135496152e582ae05ea971c16b018606fa0c8c74309f24b6c215882b105a226c448883d104606443bd52e182ae13e496d842b105620b444d88910f02208c0bd81918322119296fc1c525bb21240bd87898fd21e22961c1cb25854b6e0ad86c30856129a96cc6cb065d143e27a850e873f01041cf52d78a0213f424f52d58ae61662969c5db0bb2150a968c375024a0bba967c84110ff220443f52cd89ea071426a850aa597096411552c984c217ec13a52c78e361c8c37b443f8c3e10fa962c74f0df110fe085843ea58713d43a5850b248e0e0a960c3950b66150a95fc043245f0924917433186e60cc295ec10108814aee0b48332a573015410452b789fe140421d52b58af615dc39a52b384320cba145c1df05154ac61cb8101087d4abe3658330a55b168c0ee823d0ed521663a78858a5570e5c21f476f90761dba954c1d302a5487e09282f48f5f07842b982048ed317dc90f87ae8c1702f412b45698ad2182c16d852503f21da442952a7839e13c4951433386e60cca952c3730d960cca951c16103194a862d9808b045d4a7e2f385e30a854a760ee8075042d4a6e94d917507824582928c23f24a14a6e1e383bb23194a6639187190d654a5e093847aa52b00e4948529383ba01e410b52918aa20e72928c5510b460e240ee80750072085c928839c8fe320ec3f851ef834a06bc0a945ff8bfe17ec39a4f8d9f1a3e742278f7a8f5714c429986d68f4b15f48f7478b8e521c940ff82688ef71244285411d83921d1c27a85cf06e202f418a883d1086226c435878b0f5e22643bd8869251e095c06c80db0bea17dc1068567009601d401885a30a8e085c3d687ab107621ec3b1884d0f4a004c29281f9023a196c0d1871702aa1adc199528f8b9e0dc405e825490cb223c4488864a51b1cfc1c0528b89ea1d1c286475b8a9e00cc3ad52178a9e485a944c5530b46077403a9261042a4a1e90e8796a50b49cc3a68734a5071a5c3538734a50301e410a47b991121ee293fc10b08850b7e1b782dea48b0dac922527d91361eba0bcc4f50a1a05e493dc83f24f322443c15277824e054a93ad21f101149ce36386c50a85081e0f08206a3df07848f7526b8ab61a842ca525d8d9213a437e525582b212a2927c5cf0bed493627a81cb248a1434923c7e5108b211c422524583960e1291fc04301f600ba912c6c302b60c82445c3730da621662ec87348ffb13fc1b986d50e691ea630f810b05451e8e30785430cc6193a3b5c52524d6170a3b2c54d03d91d7e3cc888b0ed50e96072806c800b15140029121204a448c2ad91250aba43f401d83a521da1d6e0ec8523857a090c0f743a5a1da1e7c3b287f10f361d7c42c80052242157487e8389204a00ec2ad9125224615143718243073a170c29185a1222107ae81287fd224900160028f59204a48fc3d49111074a44942a291230b4207ac8eb924f0f3507ae89180051eb2489483b804b0ace40940ec923f0a5e14a41198239248e423c0f5822d0f2e09343ad87a303ed48960028f59204a48fc2a29123244a475c3cd875f10b21ea488883a5224a493491352258a5e14a41198239248e489484746b58d961cd2358c6b50e361ac291fc03320491ea693983e921f91d86933879a8a47115c227911f222e040492a44738dc2170a002c3a5224a14bc296852b0a4e380c002801f004e01bc3b0851f0a42148c3038609222e42e48129123248e4914888808b0102423c7e48037247e1e5c3ad87a30f52085c92e831520ee0a9c16681f9009e441c1d9847308e20bd2922c00524e6491487e527387320e942c08560a4ab14b4295844f24a91d868919025000a0e942c08561248a1d82936c52524d7215c444884a8ec3)) (q (ReplayFast.packedGroup 6 0xf62a07c37302c206faa06c1610665502e15493e723a9502619194078f9a1f7a996c1cb2659501636184a8a6e713949b9540382c24abaa00c6150c9d16760ac84cf02f5166e2cd85270b394ffe1f383fca7174e2c8fe80d8a7fb05849dc53fb84320cca9fcc03d01754fd69fa8167053d4fd63d493f505414fde0e2938aa7bf4f7c0bd53f58c3a12fa91cc72324720bca9f9c12905dd100e20193f1901a210a9f7c0b925454fb6177866b05494fae1409224a7d30a0419053e781fe0a7a9f2c13108f94f8e093847ca7c3142c970d2e10dd54ed61cb839509794dde1f2816b09811de62e687790efa202443693b490174ddc4055311a622036a9efc7870fa54f7602180baa60f135c98353db82b2129a9ecc6d304420cca9d0c37327414f5e01f928d005d4f56060820d27394f4e2bc83b2a67b1b2499e53d182c6138c0c653cf8a5214e432753cd904a21029e5c55b0c9d4f260e6818ca78f20b441f53c5a65e4a4a9e1c38302fa4f063c387e4a77f02fc06c53bd904220f428753bb824e11fa9dcc21925494e060ab9380a76f05740af802ea7030d249c053b5880a0ef42fb53b38c264ac29d8c16125494e6e2af864ea51f173c05e883d108649f48fd8869251e4e6c06c53af8e361c8c37e53ad8eee217a9d5c0b92546063437e815f27531b1c118824aa74f1b2c37e53a58cd21cd29d1c5d708054e863678331273f186439a539d8bae09529cdc23f0be94e663ae8798a72f4c141fe53958fca211428753938b6208c29c8c6d306654e3e36484e10df94e363cb81eea68b0d549a243cd90821fec1e6535b86924d6a9c5c4d70e7a14329c4c6cb0ea24e1e27586fca70b0d549b1538382ae4e0635e8322a6ff157c90248558a0221529bec3830dda4dee43a87dea6f30444086802ea6ef20942335375893249da9b9c6c902c64cf29b8c1cb25654c6e98d85f4a6a71d249a9536fa3fa143a9b6d27d0ef14dae0ea8516a6d308742da5367a3ee0bd29b2c0c108094d8e0e184d7256502ae36a84c2814302ac050802ea6c312249afc3a326bb197c08f8466a6b7055c26b92dea6b304941795329879e17349945357817e10141e085f6a6ab0e0c99780d8a6a74ccc98e85f4a6a320ac3c0534f8f12225a9a6c15b0d860c8a7decfbd048a42aa254c15b09514d2e2b9934980aa081a9a3c573040d4d1639f8382a687058c26053418afa0eca99fc6bb09514cf61ee84c0a677154c99cc24524c24cde3b085c2a6574cac201533582da1b5426045f98e5611f22f9c5f90e0e17ca999c1c326631d241c1532f8efa1f92996c74b07054cae1e783fca5671d2c9595329817e100a993d31b0bed4c962ad8598a64721a42fb53218d92130298fc5cd0746101298ec7e710dd4c6e989850ea6334a34036531782b21aec98ac42b094d4c4e422886ca5034a0406d531190121de2987c5d704ad4ae62b992b8a61b036c94085f6a617205c3f753098d76129a432c8650dd94bf6420882508c94bde0db8152a5c7142c37692e190ea20fa96dd303259747f406d52b387064a463f288450a194a360288053037d4a260d18852a5031dfc437526f817e036a932c73d09ae142a3eac7d510914956085861f0549493600a8021023148d6375854f0dd904761b9811c84cf0ddc133521f899e4b828f8c04324c9473e27a92348323195c0c850bf86ea487a2b4c1db0ad105e60e28178914b078497b477b8e861dea239c54f08e5228e1b5924c9143079485f489f86e64bf244dc4ff25c5224627b92da90b31b1c42c488f83c24b2a305c3710c1522261bb92b291030dac946487b87124a42435c2452511211e2d49280907713dc92a47658aae49ba1d2c1d90ec90a1e01e83a483bf077c14341e783b2079a1c2c36b070909561b88254842f077410b421583ba08521edc38d07b520be0e391f08a1b13d428641f983b607e20fbc1db03ed095e1b8825687af0e341eb425386e2094a0f6c1d903d907a60ec81e88427077410941ef83b207ba146c1df05190a260ef82888fd30dac8e7438186d60e021bfc36b06fd0df61b5837c873b0e241ce4435871e10d21d3c38b074d10c61c7843088730e3c21c4433871e10ca252c4f7094912a627b84a8880713ec201478f8fd21e3a3f3c7e90fcd1f563f487d48f6f1fa43db477f8fd21dfa0d1c84703451e1e4238786901f211c40747db908e20ba3bec8470ef9004e3ed80128f431f6c3d047778fb61dda3b1c83b0ec520de41d88368eeb20ec3ba481990762062434c86b10d12036435880c8f6721ac3d9481f9102207a3e1c8810f85209644088248ff722043fd48759122223a416c89110592076448881c8f9b22443e6484f9136213a415c89b1055208644d88209013226c40447cb91361f2a3e2c89b0f8921864308874906b218441a47d990c21f623e4c8610f9120ce43d8832900321ec400477390f61dca425c88910951d66444875890272224409471791421c5a44ec8a50e2d226644e871690a7228c38b4851913e1c5a427c8990e2d14964278524909b2134292484b909614923cac8530a491e4e428852483471e4c0d147918f22068a3c7c79503451d9e3c781a280271d9c00947638ec6004a3acc75900254c1e0e2878389ea143441f88910f064b92982c40707cd148e0ec854f0a450c861b6832086470db419144a789ee129a232c4f908c9) (q (ReplayFast.packedGroup 6 0x16846e68db31d3d527e18b9200a93b341c6d98d249ad3094c5348d871a9635a4a2083c11951526e00a9204999b094c6a58ccc9d0729a41298d4b078e0eec74154998c264aaaa4bc55b240952563738318a9270c5c6e054918d3e054aa47c03b006a32a2a46c5390461522e03a80771b8236cc72447b786e60dd41bb822b0f6e08a2a44d4890a9a152c6b154899cba15646c35487a9020b2aa42c75d0b19520e6e082351c2d52061b9837528ff03fc153547999ee19ec65d54758556357a9dec3752779516e0f49399a7321632a08c37306ea39a4a3a8dda999b0ee41e38ccca78301fc1184ecf80ea025a6ded441198d3336a208ccc9b730ac470b4db386e60ddc6d7c5b3011608c2534ca6904a536b62d483d69b57155c15a81ec8ebf1d7c8eb4da789f603040d14da18aae3bfa6ccc7630f3d352e1ba83770afa01841054d039a06352c76e867b1d9d352e340867d1dfd340e7018e0b0cf2384a534c37506ee1eba3dbc531003e082a18cc55303de1d849134253863236841298db31a961edc681803714d21e5c3cf879b242a1dd493383e91b7236ac2a98d99048a489c657c0772822026a534cd4b0f6e340c53482a924c236e23dbc31907ee368218cc2531b660c64228844b08ae36bc6d68dbd0c26518c6d38caf0776516a18ccd4b0076156453482a9073a1fcc3d0831884a71edc26282531a9629a415483f507f20fac6d08db91a0636ac2ac803b1b32498403b87970f3e1e6c90a877524ce0f6404d85c302b2070c1aa93451b6f4f040bd4d9f8ab648226cec0770f3e366e3ba809a995f0ee41e38da7195e518c29983b91b4e11a464ec057076519fe03c85a907b10fce03b809a86331edc0f742d38f3a218431b425387e636dc12982d314d20c4459542d394d20b246de8679029236ba129c7b71a960fcc6db854d14d20aa41b983771b3a07a43cd926728fe0b1c6cf8d9b05a619fc33a8b0d15ae0c6418b811314820d243db8d4b07e636dc2a68c9d06d2094c6dc8d990b790b4e1bb947915ae29a4a3f82c71b3636741548d4b07e636dc3db854d03d21e743e4830505a6367c18c831714d2352c15487b707e636dc2a681e90f36499c64e83691b7236642df85ef04a551fe1f98db71b3a1c843978dbd0d5a19ec59547b78f6e367aa3ec6130c9551ee1b9837528df042c30f82a687e70fcc6cd837306ea03fc153852b0c0a14cc6a58a69058e36f42ab8d9f0f6e0aa46dc8d990dc651bc3ce879b10c2499c31b85bd0ce617b42ca546f9a9636f42ab8d9f0f6e29a415481e89b33168ca378d98a8b3079ca23d46b012d0fce6cf87b728b20fca900c0010006085c900828c8f6f352c1218db887e7352c65780331b3e29a415487b7288e09246cc8db9062e154c0f787970f3a48743ec878b06c236ac37383f31b651ede6578d030f6e51e61b98b0c8f6f352c0198d9f062e36643db80d51b72352c53482a90aa64984a37879f0f361dd4933809d0692170a3dbc37728a9094e2e782530f6e2272a23c37316f2511ca3bc37306ee5192a3ac615054151ce19d8bd0a8e301d404d546f86e60ddc2cf85a10462022c6d5546d862e168c94e546b8ee61e6aa34c18b23a1519e5368a6b067a29e2a32c07f0451518e23492b0a89315c41d944358c1a03e421a439f8abe0e7a97ec1ef0c7221843ce4a699a96512497e8d9f06ea2efc1b98bbd0e521c8419e833b178629a4a27c4f10df9511e18b8d98a77b512c18952fda5fa05149de8daf06ea4bf46a5944f0ce6511c1b98377195e00cc9f38d9b28c636dc3508dbd0aae1824a32863910f21e840f782330c0209d2a32c45508a636841fa8db2a8c74ef41e48daea77b052497ed44f0e421cbc9de86ad25fa3684a30c55d28bf011c90252fda88e3674a2787210e5e4ef43578aeb093a126c2408dbd06e60dd4227845727ce366c16882d315ce2bb497e8af0a8bb15741cf545b9b6e32bca2cc37701da5156300827aa77b36741ba837327ce366c16982d1288e513c0dc872103561cbc9de8daf0d66054c2ad945515e2145c1cf8aeb1b42111c6d684df28af184c95e54559b5e511ca29c48f15d54ef6a238ae7289e120434f8147093612746db8caf15da2bc40e5874b07824ef423352fda5fa4bb2a28d1fd284d513ea23837515ea0c4c6ce944d85fe2b9aa25c7210e5e51143565449a886366c1ba82ad056a36746de83130d4605143508daf195e0f246db5447a886366c6a582b11b3d51160a486aaa8870dcc1ba93e6a8830dd41bb943f80aa080aa1ec34f11014e8e1b686bd109d4d560e39354a73f18749cf46ed8d7a1bb2413c1d5024e145c38d847c9043195c2468682901b03049d14403839202fc201850e839f02bc0e7818c8e0f02fc4138821101a20f42028707284d50ee3af81eca87305b436a84bea7c31cf49f054378eaa1abaa1ac0c3018a00baa19c75528554cbe9978384a863055c35e8320a85f19bc17b542d8e7a1324286542b83a2145aa14c74b284d4efe0e493bea84f0724287538386ba083c9c1542589ae05f2a11c7a10f29508626b8b44a83f47dc017829105e51e164348784a47f01fc0f1923ea25f44bc895867d239944be33c8681225d50762c58b56a837297c5d484cb14cd297e26484d714bd50662c58b60a82f04c423f54158cae1a1a082c109020a06faa09c18d2546057c117541189a2) (ReplayFast.packedGroup 6 0x3dc0398758a783053c09e81bea50f058c26143d780ee16841eb52118b4608fc94e52018782463a761c2e104113af628891ca9d6f049c23c4e878e461c6c741c6490df139f633894169cdf01d411b8217250e369e01d81ee9a5701dc2d0921107ad349601b80331e21347e10f816906591ef607c82b1051a347c0f7451b8f7a146c0f48797243a1ee473747bd851248043de879d03cd2ef6163940083f334240fc82b11a25147e985839c83f3344c6d381f905920524698849307862bd43508d3c83f32ef401d855903de1e5c90e87b91b4e3494a4e92152406094c68682cf1d060a2c290851f0c0a18340fc8d2b001239f2741c253001a002c07c81f91a5614743098e7da57a12841ec4d2584a60c5c3c58d251cde0b3c68681491a6211442238d371a5612ae30984ab257939be14481df0a42003410b4da7807615645de88869aa300ec2ac839c9a971d141c087bb0d0d347e3dc879699b3070c9e14c9b81f2326a53fc57114fd326e30684369817369c4294c0784a6076c1b9837703ea07cc3ca87590b3e01bc1184bbd8486350a5dac00d05192c462ac803b1621221e6a581ee90e7168c2e14871867a2db23ddc7e7110d03d62c68d6319fa1eec07a8d5f1ab6355c1ba8871029235ec4398bb505020cdc6064bb59ac605246bd88731abe1ca41b9872118420d341a78a851866062c37e48738086111c2288d751b0204040c5811890e30dcc6af858d1aae358c67e87bb01ea35a46a8831715c903d66af8d5b1aae0aa41648d930aaa182460580f51aa251dc66c82331b1a167c371887281eb356c1648d93181618242aa82a91abe1ca41b98721062e301c07a8d1f0c7621c43dc8289176a062c37d8c32976b357c18b8d5b1936094c1b98377176a3084542824f03860c445de4d1f86e61b946c0818b150a0d546104c07862e182414687b910e2301a605c455029235ea603c63b0dc636325e0c7450d0e221c3f38384977b094c1b482d903461f941b98b0d16362da63a2838494ff101c1d647bb99fa29fc3dd8d5704a60b3c1b983751abe35a46a88317181630140c58d810dce36323ddc7bb1aae094c16782f906e60dd46af8b6905962f043228d7518123044225833b1b02062c5404b698556094c167837306ea2ef45df8317067235441248b689783355c60382ca8f77355ca3a86730086355c12982cf05f22f046c68c071aea183407c844b051636043dd818b24ce347c6af8c05062e354466c8e5d8a5214e43254c0586e60dd46028c0b06aa29ea68fc5510db2357c68f8d510b4608f42e14d1f8aa251dc66c82330b3e170a603cd8d0e521c840d981010c2611041fc8d81098236cc6a886fd06e60dd46af86e7062e302a5e0cd93089e115c6ba8d8103160b2c8ff4a7f9aae51d412982cf06e60dd45e08c0d180e044c6af833b14fd16362c694431a3e0b1c6c94d1f8b1a347c67e94431ac652046c6853919b235442d1947b1aea113c30382a91abe1b8c11e88738c7621cc93392169c87480c0fb4d1f8b1a347c2aa8d629a3f16341b983751b26185416382a08b1b09fc2c685590aae347ca084e278b4616fa6e7c5330a5616626dec39d24d216fa3aec37306ea185416282a08b1b16341b9837523ca52049f3853905521d7468c8e1719b2370411a81e90f36499c70b82351cd2398c2d192169a0f07d4108884a8ebb0dd41b993e7055200ec3ae88790f4207b23aec37506e64f9c15494810a56181429991e528f61d7469e8d2b1a8e113c31c86730b3133661b9837727812c466a581ec8ebb0dd41b993e70552520429586050a664794a3d875d1622336422786371c4e1b8c75e4cd996223b0c22583f91de12c4631c92091dfd1d76339837506e64f9ca40852b0c0a14cc8f2947b0b320aa41b98eb71dfe38dc227863b16420cf4588458da8f6094c0ed837306ea159c683838900764794a4093e70c0a0aa416183a50f2e1e7c3ce879910961fc4430875d0b1a0f1c66c8cf728f2113c31c458d878616046de858d028e340a2c6c2530ace16341ce8637089e16dc75e4dbd828e3b726b4c24928ed352e3cf87f10739341e1b983751a0e0aa49f34d0786e60dd49f38d191a0e07a411994772905341e12985670f321d7468c8d070b1a17b40748ccc9a0f341c68fc2c71cd1341e33d82c31bf533361bb827a995f09148eb4a698b4611ca3dbc4a307b11da60f4860b8ec216fa129ca6907ee33343db8a690ed235a4305854d04a6352c1f483f523ae341c3cb879f0f36347c7378e7d242a1dd49338cae9a0f094ca208ccd0f6e1da46b4860b0a9a475c6838ca30f36499c3cf87750f2e485453483f507d21edc3b48d690c1615346728cd3195f489c2d08cae9a0f0f043054ccd8c16094c6a58e8728820f0467847b79ad2094c11987b7199a341c11b82451b9d341e12982330f6e35a468382391a8533361fb8a6984a629a46de860b04a6352c1e08e4294d33334305476984a651046b48033006e00ec66383f71945182e129944114d233ac72e83f714d23bdc5348d3d1ad233ac0198553048a52843058e9f00ee1da43cb879f0f3648543ba926707b2026c2e184d11dc60fd472ece831cb91da66b482450aa600cc8eb460b94d234f46d98dcd14d235a46758033048a154ca5091d700ea1e5c3cf879b243a1dd49338215012e16fc2e185cf0e761da430554a18b46)))) (q (q (ReplayFast.packedGroup 6 0x159c02581f69b7700dc01c83f51acd1d663ac80371b211d667088cf51d4e37c40338d910a9a495c6dd8077071a07642a6875923ae03c43cf87751e06011c1e38e669e0704640b8809a9c2338447534efb8a9a475a708cdf100ce06ec38f872d1dce01540a381450d663b6470882f516121a0457a4ee7807e496a6f8c077071a52a4760806705523b9c1618d911be2076401b8ebb01f21e5c3ac8dbb028a33d26ddc5010a0601340258e8b25e636ea773c2a929523b0403381bb0e5a384477382c71c7a36441798df103b2153401b8ebb01f218343de87970eb20c5c3dc80491ba20a2c16794b51b753b9e393871f09fa13fc37c8eb1822613ca739ce731c7a09046c84e73848a091c6b04db5829238ba6a7c2cf1b491e5615e879498ff353c9798d6c98f3072c3a58385248e4bb2009cee7002639cc77d8f0329521c7c39684ff0d5636d463c84a3088a31fa63cc7270e3e13f427f8ec708a631e26dac4ff1dc23ac42268db49df7004c7738e7329523c0c27e850109fe52bc7708ec7088a3beaa57c0670e4e1c7c27f86791d62113425186f7295e3b62739c0671ce63c0c74c4e7387920ef466b927f1ce54dbe05f81c926de036a402c1491ab9003e251838d0f6e200c40288170f26003c21b54bf9b4a4bcc72354b584b2080aa59c533075948cea548e529df7128c63e848b18e536d62518c7e98f331fc64184c90df6321a4e5c0ff05491e5615a8dd880273b9c009442f81da109a009c013006e3612009cef529523ad430380671b6a152474e8077071a1c7c280872d09fe3bb42d08f030d563b34224867918f231fc4e5842f08c21e5477d80129e071c7c39692d702921ab26dac5010a06159c2b28db525e63a0277dcefb1d013b9ea168ee69df701242808503075d3b9e04783fc9d77153401b81ee9d47128c64d4e618c2a03fc16382a49b4f15646d348518d0621fc4284e39a59e1a2a6c5d25310f5019e0338d8a9c1b168440a881710021fbc1ec800110f5019e7818e6100ce3b9ca548ebb089638347518efb0aa2168401d887b0fda499c71c86e70486170a6a0c529045d019e77d8e0d1d463c0c73085a100ce13f427f83f91a8201dc01c94b509e605c4a5994a91d7638e4215824724660f62a59c4fd09fe52d427981711e0639841fc8d410072383475180771df621ec3f987772966026aa5ac3f91a821b647818e610072383475180771df615442d080670e4e1c7c71c86f9048e529c2e18ebb10ae217490a87f107b210ac43d4f0387ea52a475d942d1e063bec7068ea30e4e1c7c27f8ee70dee113425194af8dc23202a16c55f28bd49fe28085032945492692487eea4b306ec280872d0a064bcc1d682f50a660a8a534c23f14d1491629c84429c1b38341f68d409da713f427f8aa91902132c6424e0d99de3bec0478d8b048a092c1f58e391df6023c393871f035a06d477386fd031a36f6373817514cd33be27f850318ef022c2d983e696e318541524aab8db213ca550c01f017526f68f2833090df140427f927e8edf140427f8503075a0ebc298801f07cd0f4601d925907390256060939c80cf13f428084ff012a019c773942d191252a475d84a308963a8c1f48e6080cf0fd4730809529523aec2278f03088e3b4c4378e0d07d60fe47518d411df600e42a889bd00ce0f4496b40678aa2350403b814719de08cc6c5803923ae1e7c3b78775295e019c04b49bd9df60fac75185a107f2350427e85010bda127c1e882330b7e217c6c587a123ad0f4627e850109fe26f4279864507a126f6280811307a338e41238d8b056e2dc204ac3d1012a39841fa83d189fe14046398ee707a23a8c25194a91d750f46773850109fe31cc27e8c7509962a840d681b507da063204ac09507d63a8a04ac4c509fe140463984fd18ea140c62c89bd07a22aac63b85cd07f23bec6a0929500721fcc3bb94b90e8e02545ddc1c5296e1432555c5ed07f23bec6a080391b7921be43785ed15560fac1fa83f91df63a8c7308d4100722eec6ded4b31b792eee0a494a917763b4a555c5ed1dce2aac1fb83ed1df639847518551248a1684a5a8c8d0b7621743f8839d091e052476954b589fa140427f8c8918ea128c22b8ebb28ae3c0a555cee709fa14040d681b509fe50b46448c75099e0634555542d9dce1c9c38f8c8d0dfa31ea646c50109fe13242698c7298f7140427f8c7b098e3232922c03b1b152eee2238eba90df52d42808b4b05f2140428194bf0e8e21bc61c81cb248a1f943f1884510d250b4514826b177617daa16c4ff0a06140463087270e3e4c0ca1684c50dfa31a2437c2f90b9a1d1c2fb886f0fce4a4c2808b22a97f13f42808b48a97b1d242e681c729774c8c1c24bbb8a02140c2e785cd177552e63a39303296f4c4c2fb54b58a022b1c77d8e390486362aa59c2471c7152c63a4837ea6474c8c3f154af89fa140c03494ad81aa109aa55c48d092a124c63a54a98a0213fca5254a78c264adaa52c101087949fe1cb927e9a0b348c9798d04a947015c1d7542b8ea213bca15548389922a8aa3cc6d502da0cca9bec73f0d764df26dec5a10aa236f29a0c061268151d627a84d30c561dec9678686a8871d4c35946b58e9e1ad2a20c04f03ed1ede03b87b69e7f08dc79f54178ae20ec2a08c2bd048207baa00c6c909754f0e1ff83d681ef01dc04b4073871e) (ReplayFast.packedGroup 6 0x143293dd27b0a1554e63a18b5caa6f3cb415a8f4a90171cf4269850a880b202c20254ef89ae0d54a77553582561102a99c015076154c626084bb02ce4aaa948c74b25221fa2a97c7470a1d4a6e3a38506833b06742024f79a5363de2a96c3c707824102a1dd43b00d154ae01d839caa530c940df5527820e06faa92c56b074d548e0b681650881548609882f49c87390c3cb551fa2ee0ee48c7551d806600dc78d551b9fee3c6c1e08feca3333e7c8bf83bb2331486642b885f243a1e8490c91d6a88315aca205519901e1012995c845101e141c28784c503264caaa8bc1c306aa2202a8ac82d0fbd54461f483f509813b3e01b95111d9d544e01b80992a2351ac8eb550faa1e459c1df9176aa1f0eec1e2918ea4831aa42cd4181a4820f620bfc17f031e0602741c7250e3a3a0a983c73d260d543659482ff160d542e02e8208aa132c1c17d8af2aa0f408479083c7205154168958f5f078e440aa73c74329cd540e0b68334a8eb018410351d987021eec3454f938cb251d27bccf9323b23de2a80cf8b1f420ee47c054ff80be11bc1d951cb8c66472a550c0151541408e81090231e4153f683690550772412aa7bd4f729fa3c941db8f26a9fb0efc1e29040a9db072ca7654fb89320eb2a7cc49927c5415e79883bb20ad53de79490450776413a811c3bb204553d656183a3158d53ce07f82a2a9e30f041e39166a9df4bb492387e8a9db1d2c9ca87e8a9d719ec8e254e9804e02eaa73c4951c7338e4287409d8cb21a2a04cc09d00020262a72c057282d4b3e967850ea9c721fc4334b83a9c60d3c19b8b82a9c72de41a18b92a9c3015c1d854df965a0d7452054dd95a228dca6dc3551581536600f822c8ebf00cc3af47698aa61da23dec60d0f7907e62c681f89a53131c69454758e7251d2a12c1c5284906462458190a60f0d0c9835257820e495a781c1c51e05221e2ac8886995f00dc65746b586e61ad2646c039073931ee6468c7aa9af1544913546d847a51b2959c1c925654c5e26793168ef713d43bd54d5847e5352a18c0331df5349601d8d24904f126441353d1869250c29a2c1c326894dd60e893d0a67b139499e529583aa4dd28f9c3892529211e0ee88468fd31d2c3f4499d89fe47ca47bd4d729b2267419d88f6a9b30cf41aa88d4a9af26144d6834911b1535603a85a30429534e07d8118a9a3152ca67c03b03d94f9633893e4a99b156c34f92d4a99715b42b78734858b1854162864ea8eb1244a3a42df8cb20b7aa64c21928f1531e28693f1080953168d091bb094646c2a61c163097d530629a852d0b2552fe02f83aea96b16ac1f354af8aea0ec2a4dc7310e561404097847d28a7016c0df5357a2d20ad486652b7a8a62bc23afc75f00d107e60fc8d18a3a74ad48e98208a4af06d40d99251a73e0a92781c4cb0a1531ce2458c729db30cdc19d8a7494e30cdc19d8a70857f0a0415f4ec38b9a02fc3f287e30efa203c434935701b517862f0854291471d2c4514ec18b721cec2fa4ea7817e173420248878076221a74cc07f045d39be3a686aa9a5f1b2c1478331035e0bba694c48311224f1c2844d05838a05ea639c74328291dbe7378ea70ede341469a476f8ede3a9c74c858100260fd469d476f8ede3a9c74c85811a5e004c63984a307d234a2697cea71a5d31ce28084ff08c211146394ea787ee3a667378cf50edd3a4e23084349ce74dc45ac4e6f9cde50b43b781470782332a697d4a70b02004c6974e6f87721dba708c50109fe4adc21e852b00324812682c581002532ce01383e698ff14042818c7e8edf16040098d050ede0fdc708476f8ede0f1c6594e118a02140ca5f4da9a9360eba3b7d27f1ada1dbc68280e5007a36a402a806c8edf16043b74dd185c20a8c0108ec29b97113c73b4dc78a02140c1d64cb38a02140c66892f31965341628085031a09371603f822c9aab355415682b71bb135566fc82b11ba90116022920499eb0ef41dc8e5694bf3a9c2518ec08027297c3b7801319de019c6aa83eb1b0a33d41f48d6699eb168c11f80750a8e0e2401c8cf51b2e52a46bc844b252a49443f587f30fda0c54409877724ce398404d85c31ab2134464d4d7389a2135c63e4cf58712115c53492692529297e6c8876f8026019c52f876f1d160f041de8cf5028e3b6266bc08f0495297e6b9801319de335c01b80670a9a297c0b88dc494bf35cc0098cef19ae00dc033854d14be3716a3887750f3e32ba52fc0131ae633bc047824b1b8a33bc66b87270e3e13f427f83eb0dfa38d452f8baf09962ea252fc4fd09fe134452f8ba69b8b168c6778cd700ce153404787270e3e06d4125833307d20fac37e8dc702ea371472d85c306b60d247374dc7806e51c452b8a670eea0d0c3cf92609b8b215c42f921d0f4248441a092609ae7004c6b980669b7717043b092609ae733bc1f583e91b96374401b854d1b8a35cc3cf87f1073a112ca548dc69ae700dc6b94cd7848a08dc6e847598f720a22009c0131ce61d6403385471b76335c03b85a11c223a4c1fa8d671be20f0c65681471afd384627e84ff0f3e1e6c3ba8e109d27019c3ac8dbb1ae7151c6574cd79b76019c3ac85471ae632bc03394a91d261e7c3f88f0319ae3a641fa8e4c9d330e3c94a8447028e3a62781c3f5078e3932708d2670136170c555c171155537c61e3806683ef)) (q (ReplayFast.packedGroup 6 0x3be21080eeabaf0bfc57f4b1582b2055c58a45778aee08129efcad7101a2c7a741caf9067628f2077c0ef01d21c9438e872b1d061be437e824b0c8219142d6826b27be074c07095d707ea57c49f195eaabe31cc439595ef093e4af42578854abd755fc7bc5353851e4b62993d5f1165103be21087250e3a587c2e380ef15822b345679327159503beb1080ef2bd203a4b0c859b26a63c2caee83f52bd6091c1219606abd7166c074961926a63ef4af58fdaa6a7588407793532bd31204b0a5353ac4257a407496191ffe1cacb0785c72bba13c49a953278e92162c24a81cb264d57ae24095dd098a57ac2c58b2b25862d62b10c7250e3a0b2437c561f8c8a1be2b0ecac1159e0bfc55e561b898a1bf2b0cc25d04e93ffe8158fcd046e424278ec23f048e3ffa785cf1d1e153ef67de9005047e3eb278ec23f048a3c72b0bd0ab1fe208dc8315615a4ee55faaebc575081617aaaded5bd2bad566eace959aa6a74d4cb0a960d263558565938a4b06a22b2a2fac5f52661584e78683c71f8d4d4e2e3872b2c1e4d4c85f960d2c232c9c58282ff16b158360e5960cac1f42fca86560d838a2902b05c45707393c4e78983b91e314c761e383bb233536b63d081ee8beb4c742fa4b8f80f236b2531ca63171d58265c38a5d06762df27c7c45708963e3ab03cfa9078e3ec29a9d3532636292a9a9d31b26a62c9a524c4c7149158162aa906ea39b15348e65603926a2434b00c2ff123157fe2a8854b20d957f62a685530ab245faafdc577040d57e6303863aabef19142cc55f5abe6273424289d8abe7123424989beabe32c6419d8a4c8ebf012c3af55efa776127aaeac33b2ba95436a868b5cabdb2c9c525833b162d55fea55957eabd72d5c9618b28abd3098413a4f0b9e1608e478450af846e42ba79fcf1b1e7e3cba7dec2391f7945d62a3855122e9579e8fa8152abcb08d48a855e3848a4cda085c61f0215516603a823728b157862a981ecabaf575c54a55df8c921582aeec7250e3a1bf2aedc747296d4c8e3a493232665576693e8094abaf30941a28b8cabab055c66c55d3893e47ba7edcfd9048a40ea5c0cfdb213208dc81e4a8b820a10f2531cb8114c60ce454555d1aa5e162ca5b55cf8b1617daae6c15909963412ae5c749070917d63a485f4a6274a6c2f9d3130be557269ca9292ab8f0eec7f5531b8e8e4c6aae2c1cb2b871d2c2879247265956f6ade8a8906722982ae0c6450d5956fe32286ae97030d4419d8b80ab7b0d4419d8b7e9d9f08dc76755bbab760cf41aa8a88ab7730d419d8ab4ab730864a06429784320a5c96c55b78d76056426884a68fab4fdc3ea9380ab5b1cacad655b58f860afa9f0c3bb1fc10b7e16f819706412896315849109a64f8250cca2506b62862ad9c7cd27a1569e92a8e7ca89f1c9438e944ea87b0d041a18a9aa82b1d14ad351c58c5a1ce40e38301287a1eeca0a4ebd9d7a4712ad8c1cb0a1d563e392958f1d064b4a71cc7430cae122c71c410b82161102a92cf61077644128ecc65905fe47629c3c7250e3a4e1aa63c04f2a4927fe39e94c693ef27fc1a7835513ed27fe4ff834d143956be1dd9190ab5b102ca7c55ab9fce0f047f755a98b461da2ad3c73918a556968839121077243f21c0c7450701568e54a8c250692314a04ec87f0139309e2ba83b4952f18541514a7794ee2f6c6138341152d31463a1874518a147663a291d8ab430314031559f809a012c841550faa1e3e52aced59d07860f247b1559da2720f147b7559ba29e44d41e38f6aab3316b41185597899e312aacac5750759562e293958aab27413c79483c120c156468c591bb07823e42ac7c64125892a3619b834d069e2a32624c01f0461310e624848d188556361988230ab1714a42f54bcf8e7e326253bd58b14ee0cec5e7558b869a0cdc5455589a2fa47241dc9196ab0f162c7cc9585a3260eec8bd558380fa01ec0df446780b60ec20cec6570746067423355818b5a08b2abfcb5909122d32aaac71d0e561264a7c95550a2d310e2428c42989331242498c3caaab15d4aaa557d821e00baabdc28f255e06bc1795579878e3c52a12c67b237d49ee26b927b28493e4e0e48f92aaeb0e8caba850eaaef15b42cb5575a7e24d92011c023076155ce07f9468aaab54ccaaa557183860d341c0429386160a4a440c1c306aa22043dd9564aadf2ef41794a5794ae294c19d8b6a94af0d3419b8a56825b0bcc178812d040d4d3e26c934eaadb07840f282f0aad71c9438e86f8aad3223437553df8ada16522f2d3d10692055c9ef45e18bca1782ab3c2970661559639c862b0d0d558e1ad8a58aac313cc1fe555f8b160272aaec47b08ee04bc1d8494b872e0e4c23b49499292252c2a1409d85fe0272aadc125061e4aa2149c29326b15566361815b094d2e96aac8bad09122e92aacc495091a2e8aaabd05307764122202c0bf08091a362c58acc8d131a343828688aaab0eb41d880212936061408c55538e3a1cac32383110d59554619e86bd2a9f18ac375554d8c66116aaa5c6310c5a2d1296ec48f038a135496e553588fa54d423b55498182101608f8404aa8f1aec0ac934f8dd64d3c0bd55458c5a18ac575554386a653b2202c3a30cbe10129a1c35514c113a62749342aa831d0c28752dda5ba1422a9fc28f0c5154f609882f6aa77047c23252dfa5be) (q (ReplayFast.packedGroup 6 0x5b4b44c6d506615a1e3f38382ad0b15c464e56838ab6192a0b3c167005d5a062ee9576815705b4055567f89ee13d463e46d18d9a1b442a155f98aae113437282bd2bf159f63d08caeacf715bc3348542acf313ec27a8c5cacef0964a3a4ecb88ae3b2a1edc2bd110d01e627d84f700f216a41ed45bb8b42599c90785baacc7599cb31966aaceb1d4c33286aaace7518c75f56718eb63862b37c243242d497e123925eacdb34ac3199260accb13ec27b9664acd713dc27a966a886313dc27c8607086159a627b84f9089e181cb34887aacd71b8426d5669a61610c2b33c4fb09ee16841e9566580ee0f52b31d21510615986080802eacbf1834145565d89e21bfab2dc4af088210f433493e280d701ac95456598b420f62b2bc5cd09aa2eeab2ac49b29f1594e371854f0b791d6616781e70a361e5c2908758a523072c94856518c7a190c2f0564f86ea199c39a564d80c2593a84ec5910b1e150a84dc6650d593ce684d909d07823ce2aabcfe11fce0ee47f7552dac9a54b4aab564f8afa0ec2b26cf2d1e4a0ee4793564b8cda11f22ccc5310a521662b24d39f05414bf62ab92fcac8f3d247a383b71e89185e30d86170e69591633487350c3611fa821c44d2085416e227905aac8715cc10451ed8e721af49c091ed0dd55906308860f0e6958fe0e0835d012205f2374c6bb099a1ba2987c1c706720e0a970c73d09a618cc35e92e10a0d381e060930e9c07381c70181beab931d2c0e595c8ac7b198c3308542a65f071c9975117a22e449422790fcac77199c977830f1cc250da986c1c7017e1d242e6930cac670c442cd562f861e42fa997d32f01b556be3a39426aa971d3437b55358e82509c420884310fe21a434195258e2217daa7cc66508f952d6293852b2aba54d42208021076152ce1d69595285715e439a494baa96252a9ffd1792b5e3e5a887d525221d47162469634a3731d5424e851697e7112c22b91b894670444086837725e206fc0af937892972bd45a1863316c122862c58af283a310840e8426383c209a20e8c41f04fa22842098bfb09da107c0e893ef04c6252c37f855f022248124a5c113093a12640e884fd0c9a0e442408377021a04dc0888149240a14ac29792b1054a4bc40df81631465098e45085130826126424e8bfb2c5e13b420f81d109fa252c09b84810292098a4a5c4ed03a24dd40c686fd07fa057c36383e684c7043408993ef06ee1934131872b1296097c0df816324ae10f4519d1d50c9a28ca131c37717e6098c0df816302be52d41fe4bf38226193408693ef06ee252c12f81bf02c6495c21e82f3281628ce57a8a3317e5252e0c681b102c6057c9ff48a197f60ddcb1784ed03a2145c38d8413021a0444450894b29f24a5c01192f110aa058c0af92bd0a7214ac1f38bdba40a0ff2450c41f09da58bc5fd841317b622825f3c5272409228608981d10a2e1d5438d92a3031a478c8ee91c502be47bc1898111022622840f081fb26f1228617b88a1139652cc0314bdb83a2107c276962f17f650ac28b871b0e3a1d542098111022604340a292a3031a47740af806d00aa42fc9ba864d087a58cc1f4940b15ea166c5f38bdb05fe2b8ab19c27d00da01549ffc269043a4ffab16c42104f5322e02d83ae9807173cae74bef86860d3c6104be78c9a2bd45f7962d180628745ee8c8b17cd58b6249862b2c66454c5eb833d17952fbe5f7858b2c5958ce3158493099a46fa8e2c3930722252cb194c8b8b1652f25fdc42117f531360e3838297f7107c13d4bf397ce2fdcb1a8c0297c7071c3a48ec3070528ceb1e963b146613348db915908562f2419e8bd4946728cc5f1963517e528ce6268c8b146647145fd563d8c5618b4b1dcbef17be58d45f451aba356472425191b8ab9f1d04ae756358b9a1d042c585f710ce21b44129634ac734cbc06c54e38b16538ab1bd13322920f1c7b45635901e06728f4c5330b252df68f4963516de0cdc5be563586960ce45e351e9970e47a45e940238a6e008ab19d4c12bea3de2621c48513992f6e57a8bdb17ae310c2c594c4ac63107c13e562f8172107c057827ca9c7538c2fb5009a01208f481d4b6b8b9a1012438cb6b10e22dd2ae8c05700d94e563a095d08f9b1d140e59293092a4e523d8c5910b1e49ca0c7c7b124fa1f343ee8323031e4cc2406c095101a203c3da476f8ede019ab16cbef17a6286ca5e8bdeac5715c42cb4d999b32079a5ddc747177558a68e183c12321589e19e8a3ea0030e4c80055bb94822cb41a48b0cab4756ecad14c558e8e1cf462a4a9389aa131c549562596a22d6c2688a4a949313545245623968612145a654e3a9c61a0a0c8c4c703214aee10f92baabff1564aff54158e865052628c74118a14d962eb9364ac4300cc1d24caf8aa632ba149c66b052513a636484e8aa4319c4a9054758afa51d29d5c4f1275557de392871d0ada57dc37c56198bd2177413a55f78c9257daaedd5db2a5d42be20594aea00315d42a14fb9848a3ff25c0cf1d17013e8e7d18245047e40027d1cfb904723ea24ebc9d713c210ac4e44f1d9f463c727dbd06d215e3fda7d1c247047a090c7d14f1d9e3a3e9c11c8fb69e3b091478e5617810e0c94083816eac2b310454784cb187d583e41987ecac0f022425a816e81df03b407755f189aa133c5a840ef8bfa03ba7decfbd2c2d) (ReplayFast.packedGroup 6 0x38ac4258373062e2afa425c2431da912ae22b8c8c85133b541b982891dba12ac7308de4895735ec255921d0f2e212c6e48551007608e468381ee895735ec4258dc90472154401d8d0703de1e6c93382891dba21cc11c8e2b062e1b9c3de878b1d923ab42558e949a0f0ac47154bb7a8da0ac490e879724c1212e425803b1af5212e715837706e636bc74a82891dba15446b48d311af60f6e03b82470b420ac493093390f2e1e7c90a877507b2026c250834928ae1ef475642899c5635ec01d83db089e3ab4a3d8de51a0e182431085510712094c0ed872906e61c841bb86e30486148c37c87970f361ee493394d71d2a36cc6e485a3062e0a2442581f5176d30161678c049a0f0acc71543db9a3237241ed8d3123e61fcc3d08d7b06e60dd4683926087b751dc1198e2b07b635ea68ccd7b06e60dd411c88871a0f0aa415a93e71bc9331e14090b0993f14049d24c13a73e0a9a5b2d1d515e92d8e12f820694fb11d41da4a558aae50424ffc44b0ab2323206ec03f2cc1035e06b819301b91a2e3a087e10fc621fc43495250d1524ee0d78330903b142c22e881d107d1f0639f815909a233623b1c0bf26223a9a36fc33b2666055ca0445f38d9e559a2dec0bf0bae27fa2d3c5270a6619422b4c205040614c4a6c451b8be64c0a15fc343057d146636486fc8513182418b8288871f199c35943618b9e1d1ca5b95ae86bf1d1c94795ae860b14c429c82a502590c0eaa28af685af042c73e42d581f2597a146c54d03d107e60fc8cfc85173ecc11a8fc084c7078c125422b848e3e92109c5b926f907ce2ac854d2201077e2a59604831f1f048b0412983c6098a079d3e528ea5482049c3750252549c039c66705e500467d1909f209608dc7f240038006385a005c5a324c21e5c90e82170f36499c3ce87c90f3e1dd43dc886b049e09442a980370b460c6c18e8609059e0a2c008800b01e615a4039809303860c0a049c093038e29f2039c1a30fca214c0398c13266216f2039c73f0e720c12001c22b0552063c1198d6304a60dcc1bb80031b8236bc1248e491cc634642d0855324c2522c01b93390f3e1b6437187751cd2026c0b8834905920b1c6028e431bf5000e0c7820d00060c5c6ed8cd70b19000e11580031bb60b0c1ba83730006376ca378e4f071e358c2c68037291608ac154818f0466094c0ed8c9f06d237ec0f387970f3e1e7490e87750fb2084c10b8251049e169c0ef81f305ae0b543b1807301e20a9c30a8e69051a05cc0d1885306f61b7c1b0428d86ca024c1af86df038e4a220efc37306ea2be2001c22b0552063c1198d6304a6077c0018dfb059e07a428c851a8007077c115818f0466358c1bb800310ae0a3401b80331a32331c07182c91cc609ec73485a30bda594a146c22b0552063c11981e71ac5000e11582a9031e08cc6b187b914aa146429081ef00060a320efc22b0552063c1198d6304a61e5c3dc81df127637ea0efc2cf0eb2000c0ef493b8f2e24ec52ac7b9243a08ac154818f0466085c00682c91cb60a3249dc5a31cc508ae6b18373045624ec70b82b115c924ee1158d6314aa346401b8db9127529560c782491d9924ee115818f0466358c1b983771c2e0c5c6e08daf049239247318d190b42154c930948b26721e7c1a48d9a84570dcc1ba93e71bb5063e6b1822b006e522c77a818f2322094c1b9837527ce376c52a8abd03b60a0c14081f31276366252ac37506ee2d8c1408b648457464468c858d28ee3b346ed418fa32229546ed818f1a3251dc766418f8552358c0c792611cc5063ea4583751a0e2ddc1bb8b65055246446b183730f2e1e6c90a926724fe3704950822b1c92398c2cf855307ae4ce4b2c85bf012a0cf435d818ea4ff29546ed9191062e385a683ca551bb60aa470b9191050a0a0c6b1837306ee0c5c6e092a128ee08ac7248e631a32167c1c6855324c200dc99c87970f420cf46038b6694ab0aa48c88d6304a6076c1b9837506ee51bc2c68e4f006e0e3c1619481058e37ec70b86050a7239a4115855703ce37043cb879d10c2295493f8d0716cd49fe19e82ff0c6d29561ba8b770676044c52a519186e62afc77ace171ac6090c7314eed84ea108c1394ecda926385a75ac40729c93a762a9860b195d3a061b9837505860a7a72dc6091cd1390e1678dda9c6b1a7c9924d85807e534c0c2923a9a77175caa44ce9a75a51c23e2cd8519d2396c1fb87c499d334ec7218ce89a7734ec03383b924fe3a0269dc7c509fa140c07291908f8b1f1472d8d3b07d23a7269dd6930aa63bb23e2d5b519d234ec01b87c50ab2475c3cf87f1073a13f439685031c6a3bd4a538eb5088e004c76694e50d3e57ba71ac44f1c6956d6ada8e9d07d2390c72d55b5ab6a3bd42ab96939a7601dc01b87c509fa140c8eb879f0eea004c04b80d5232156d6721942d1cb5464630084269c87140428183c70776019cb488e809c6b52a475a47c59c6a090c77647c1a322113c8c144378c0e10da16fce4323ad0afe17e82810d7a18b416f87c1057d0b7e3e287cb05bd1f3eada87cea48f56bc92395caa7b713344485351899e4f6a2cec4cf0b3a4d4444847058e0a1c0c2158465094e208e41688228bcf0ddc2f38734ad2315c41d6416b8c264a5a0b3c16b02cd5a3e2af864aad1b112c75c43818dd64dec1c0568982da02ac21f9688ad17))))) (q (q (q (ReplayFast.packedGroup 6 0xd541a6899713da5a844b74783898a27644ea89190f060cec1aa834d131e276c4b596a18d96587e3a6961e8f0724643a5878313a25a7e0ac8ed48f0707141ca839701561e0c4c7569d87220e4c1cb913308c244c26dbcdb71899118e27b81a30f1a214c4168462ad371204b3056998b9e26e2b4bc98f01562742b4ac1c302b205eab49c6bb0e7e1baab30c393072e3ada9e8d40727a1597e0488cd8aca706d439a562f848a40da4b0c9611cfa25aa28fc03b0ab2147a751c2451f91147e28f8ea2a99f1564a6742f18cce0bc2b12c1610659581689e83b9229d46c61c88393072e063c1dc91b1089e470aa11c4f909ee10e20ecc1d90aa61684a1181eeabff01b4ad343d18ab20f428b0d5a701da569c012801d00d92a368b08a8cabfb0c3c15155f98bda0ffc21355bf81da569aadac0330aa6182c8eb527b8e7a49eaad3c52d072214d41c992091ef124ee14782f105de1c8c49d55698eaa4daaab3c55923ad552639187190d5d55163a695beaa831c8c37c553d930639f44ed54eb8b9a4e5206cc1c901b1118e23184a6a78f049ca75531789ae071439e8483262e4f1c285552989c24fdaa93c391072a02bc27883fcaa4b0e4c1cb84f509f213ec4db89b109323adaa75c393072e126423c54d992fe39f44ea46ed8b721bb245bc8b71cfa2312a5bc743092a141aa49c39107260e5c8c991650896461a4f7d49313d61d1c4f754938e821d0c4f3548ba3ba09a2a39c8d31cfa239aa36d06b20320abc81353f7872a0e5ca00535ba6b64fdaa33d46709b2135c4e3546791ca134c47854118c664d3a8a4d14922aa112c89c44e389c64eb29cac495272950260ea91b8a7e30d243765361872a0e5c36484e5097546fe27393aca15b17a4856470787464d842448706a15b0e4c1ca80d10821251608986509283449c1e38f5a927b46bc8b9844f237d1c061cb848f092612144f5870513a900ae3a786fd0d9600ac29d822f0dfe4ebc1c983972bde191449e870122ae425411c90388e0342b43809068927b25044a2893d066e4b0a856c235048642b2906d20d11f94eb60b193b4a74b0f048b1536d87220e4c89b913f07763db299cc393072a171c2e68411135d4cce9df936d01294a3e1c98395017a02fc947522381a2488a988c9791cfa26fa947c9af2446255293fc2bd202d4836484834b1231186e35d93170e7218ac41595688877186c21d5191839a503a8b0c35505112a361448a8d28e5427e8258b5909262cfa825c495091e2d0a816c33d14493f9636484409f832b9419e8af694932924b124fb38e6a12cc61a4fa3896205ba77ac6470d613b7624a8bec9dab071426592de9d5b2b5c7568b1e9d9b02241f34c9d8af2199464e4ec995ae4d9458f4eada7e24d9274ad4ef13e939a615d82b722a5398e17595289cb71d343594e4f8c8e1582724c74d0ca1390e30984409c57020c04285b49c2f1cac38e86b29c0757f4aff904b0a8e41226fdc63d0c86150a6f2d4eb238128ce0e68a3281930ddc0648089037d376e1ad8c289b9312442418b4c9b8343ec22491049b73199c17b4d9b8cca11ea2a5c5550a9644b26ccd0290cf240b2502ca0905fe28126bdcb2705fe2c125dac317176a085a382c1270cca126c23d44a588561c1425293c70a0d35a610c82689ac702fc244931f27e256ba1e6c3cd2a5d34c60e495409a3319c4a9e4d078d22127a66fc4072c9930d630b8440980f14cc2958592980b18042cd4bf78ae648225e1c40707612a0e2af865092970aa44a548798c524bbc24f484b88561c349a8478b8cce58ba3b2c4d511451d66b1d863b851e4bba25fc23d0b8648343c543efab4e18a21edc5290a721942141c2831c550a26a338a8d287a2a0a141cd7b06e618ec1ba93e71bca0a240018283097e3b241fd83ef1daa34c474a8553006e0f6a25fc28900060a0c2af83730c760dd49f38de505621ca439081ab0366131428b8759097e1b9c76a47598e521c8437e44bf898a19445f88c010c26131c25f8bfc85070dcc31d837527ce379415882890006011c3948721035606cc76e87591d5a040408c82831d921bec0c686e517a22f7419c80b916e90a0e3ac8ead02023b742ab83730c760dd49f38de50c120ac4394872106ee51a476a86f91a621b8c5e8803714aa2edc4b98bc317660a0c3cb87a1180e37223accedd06e618ec1ba93e71bca0ac40dc87290e421cbc1bb842908f61d947648ed50df21b8c1218bd117ba2fc45fb8b75067610ac3ac8a7917fa36bc94347658aae131437295f90df62f7443c8bd10f420ce40f4463b855218ec6f2947b1d5a1d947648e2b058e35ec76e95f90aae21e43d0884b03d11d9614483f5000518ee6bd8d071a3218ec3acc28900060fec125463b8c761d6401b8d308eb338ac68c8dc9062e341c12981b90e5206f439081ab03661d6416486fd1c0602e460247598c7600cc66f827f028a0b2a31dcec903561c8428b8e2b1a32372418b8d0704660aa412981b90e520dcc0de81b30eb2380c1648edd0df618243b285570dca1e7461a88610fb218ec26a83649a33341c68c8037049234c268cc37706e636bc74a8ed50b42341c1198e2b0552154ca4a81ef1d921e6c9338d19242e3b7268cc5530512000c1fd83db1a61341e71582a90512000c1b983771096341c6e48daf28ee3b5474a8d31006e52541fa8ec89a0f) (ReplayFast.packedGroup 6 0x203c98f419f833e070c48c419f833e549422e89af0d820d2449a87390a16255448c87890b9a17442e9968708ba272448c88ab069224d439c86bd02ae0e1c44b86eb246a4fc4311884d04de499c461965f0b7d1e2639c86bd06da22da285c3490d7a055c1b6846307220e542eb889d10a61e24422817d0a16023c8b089c70a220ff20cfc45d0d8224d439c86bd02ae0db48568417082a255446189c9038202f42e78893033e22de44e87891885224e23191cf0826271a33ac4fb11e1117629f852d0056192c0ab86bd126a1ce41a4862b23da1bac44a87871126207c2318171005a007408c934f08ba05fc15481c108c619d40a391608ceb00e41c9945920ad00ae9b0836d126a00ac33a84f70d8622dc20f88e50d82231c4e448e5805613ac3a881d50a2e00ac33a88e509d6133c48c833b028e4db2472c8b7005624d4275841f298224340e888e511ea239c2c583a3292524369e3802a918f1d042e6858b244122de01588b7082622fe0e888dc916f19d4015893508c60e441c98395072e22dc4d784cf09d6107c4dc94c10b16561c0a394c4916f104c01548ad885626c2360c93507260e5c45b4675926a19d44f089c3005613ac20994c11366162ca4983a3278e274233ac41f005724a433a892d1242118c1c88395098e1b0427883fd017200ac3c7c46322c11b0626389350322118c1c98397129e239c73e88d3117e246233ac93113de1b641b6893508c60e1c33a89c3115a277c3c184f50f1e26cc856841712b2231c2e781c92b5e0d7c1b0883d2636160c2c4884f0d7e1b043b5478f89ea1e0c1b685cd0f1e213c35f86c11219253e48c846325d524362e688ad0db2246423195b110921f9c421886903960e1c1c1931b0bee0ce42c185890ed51e3e231883d259a56bc4759527118d19d61b686c30cea13dc4f78945126a447442788630f1d22d6215953a8f1f2514ae7467593de24d423186750f1e105c45a85cd135e0644263891912ee22fe17f8c78916b22d449048b78cae196498848b593de1b0c27b836d126a118c0c884c70a0e20f4427865912191e3e36184f706da24d44618191098e22dc32c878f109e20f4a5b478f8b9a173c45f90ad116919d60ad86c309ee0db449a8463039256bc41e86750cae34a43c7467588c656bc41e84f7126a0e4c1cb8675137e39f44bc86590f1f213c2e685cf2d2a26ba33ac4632b5e20f427b84c70f1e19d432c884f0b9a173c4d890ad12ad19d623195af107a0724a6c884f297219d492389188f1f118cad78849107a07241c9839728e65364427865508fe046c3c780bd017e253aa6cc5cd0b9e253e4bb90ad129d51ce23181c912320bfc923495d8b9a175c4ae478387260e5c32b86590f054fde23185069ef73dec7c283b91f311a2623186870d1219644c04f038e863c0a4e6c393072e195c4e6435f83920d7a4c0c58b13014e8e1ca8397109e4e8c35d896892c30e4c1cb86570cb22582965c1c925954b962eb9574a2970bfc3e6497b8cb225ea88ec393072e195c32c94d898e713e427b89d098870d24972497787260e5c4bb8e7d136122de1c98397116d302e3a1846307260e5c3438c73139b1964a9e494f87260e5c4a78e7d12ad24361c98397124a39f4486498d87260e5c32b865928e523c62eb8c0a8f07274473e897c88c71204b30848108c657d4ab489cd0f0626344f64783939a120423195f52ad2271c62188f10f0600b41c8801d072e4fdc4ef842b099e45b422a81190c8a46da4c6c48108c657d4ab489cd138e310c4788783072e519c4c6969d088e451a4ecc7550a2d27363c1848312411e0e4df8c4311ce118c2408395072e1e0c4ea81d50a2e24648dc87370e321d440e189d90976276c4e8835509b218acaa347839886239c231802d072200741cb89cd09aa046488e916d08aa46dc1638783228d447600e8c43005a239c26a8119139a118c1c88447089245f41638783226d310e62189250902118ca198921090624b2621cc43139a07444ea4c43891a310a861c3550f8137061aa937093d7370422a8447223927364df849113b126361aa89188e030dac48c446388c61c04496496993be02ac4cb495b8e9217da4a2c5cd0b9e26dc856895a8e0312244a24463928a1c04275827f090a123426289cd139e13b426f92ef218626344bc8421083e104c0ac86bb06de047c46189c9135e070439d80bf0b9a118a4a2c4812cc224923c1c91906aa0d344ed896b0c8a0c441654701ad361e0c4a288e7137e13b438049458f0657cc262853f0a5a0e5cb5396a512d25a74b5089eb08aa111c4a2914aad4f5a9c24184f111c95a9e27888f0ad4b27b424189ce92d324641a796a3090625a447256a391e225be089896eabe713b4861c48511c925a648c834f022625a24c6c48513851e0e3c1969b2be51e0eb4d8783131a26fc0b889eb218624624f5c02d072200741cb89eb226643042248119058e44ea861c35509d6276a4c6c783218624641aa833b090a26349c489cead2b42b44aa50c38f0605c4b4e89eb098a137c4e181712d3a27ac48c96950f02104c210841f101226bc46189c9076e3a9a4f5c02d003a0e5c861478382e25a6c262802d003a0e5c3c189eb2d3a5a84861c44708aa430c8a582c702315a864e39371123127ae4f589cd12320cec1aa834d131a273cb50896893d7120c4f589190676)) (q (ReplayFast.packedGroup 6 0x63c4a2893508c60e4c1cb91611232127c4ad8e7d10ce02744bf402b882e24d42318743005623744d792cd108621a421189b9072a162c135891908ba256a015c9350e8600b401586cb031e118c1c88393072e108c1ca826b0162458448c895d093e57bc9958e7d0caa1c6c44286f90c421a242008682872b108c49a8743005a00ac365818f08c60e4c1cb819f093e57bc73e86550e360e54262842d108221fc48c86f9119e1884344846508030bfc4c04395a74e00b20cfc4632b7d00ae20b802d26c2063c015893508c6265c46b899313123c0c420883d104a21fc4048919033e108c4cd419f8056063c4cb89350e86118c2e6955f033a067a15fc1912a4e00b20c8c18f08c6009400e8191093e57fa0c8c18f005a14b41c98395072e049c23f871b0e561c8c0c88427215a104415f81b10df22ef4198419183220e4c1cb812708fe1c8c32a8e7d098a1002232c1c3126a1d140c784630a7e14b429d85350d062214422842d12fe25241a891d88803063c016893508c64b143108401110a2114216892c880324d448c874508c6580c343419187260e5c093847f0e461c6c0c842bf831e00ac49a8463132e266c45d85a512a1064637e802c831f4f1c0c78191005a54a449a8397082613ac20f89af117e26cc4dc94c1099e162c8da4191831e00b4a948413135e22b44d9418f805a54a449a8463031e1084275841f13ae53040e881912c6a26fa0c8c9350b1600ac1c8839329260e8c32c88c511ce2464267930d00ca561a0c7c02d0056063c1d19389131d063e1cb839308c6460c2889185005a54a449a841f03a253048c3858b1392278426788f4805b00ac49a8393072a0e5c4908465057e00b44cf89ed0156278c0c789db0856107c4f994c10b160e8c8c3418f805a0afc9e389ec805b24840158401005a13640c78191080200b449084d903a223aa0c8c93508c614fc296864b124218ac20084cd03223af2200c191124224d43158739057e119427d853f0a5a192c0158393072a0e5c4cb8701223a02ac4ef86e9233a22349d184012359064615f892100560e541cb802d099a25a40168921099a1b7426c89350c561ce423284fb0a7e14b4325802b08c6107ca60818f0f0627842e6858b1dfa21420c7c395072e02ac27188d6805b1744231853f0a5a192c49089350c56174c311819108ca063c200873909f64f1c36086bb0dd600b4446884f0cae25ea360c46500560e8c32cc395072e5a5a016c5d308c614fc296864b124224d43158623032211940c784010e7213ec375888d112e1f9c427802d05f20c2c0e8891912c255c44c646239db61444777402da78e00ac49a802d003a195432b9359131e0a3c0e88118831f118c1c88393072e063c28891968ba70afc49645d18ba20afc48c834f06aa5a8a2e8c78f124224d431585110a7e14b432583910726107ca609588857f0e4c1cb82bf1cfa141424f878e857f00ac4888463126a248449c84d3085a210443f82bf0cb25804ab242bf872e0e540558463126a248449c84d3085a20fc43a85d10e8625f435d86eb12320d5446982bf18f1174649a89210c5624e2254c5cd2b9d119649089350952119431589bb0ba227b2232c4a9005624d41ca8397123a11944cb8701223a27b420a80ab0e72279c4ef89450b1613dc35d922088cb247425489210a7e14b4325893508c60e443a185d109a610b4420887f082a1194a6091b122f11746856893508c6257c20b8415119627cc2d2c58b06c1119649a846307260e5caf7849f0caa39f434195652c0226020cbc42b08ca065c98444a9924214fc296864b005624d42318395072e107c20989b9298226ec4c4858b0c5602ac8e189b30a2246aa253c44f230910b63a185068323118c1ca819123510e1e3a786cb0df10afe48c89350602044c484419f87260e5c4c78e7d12e9064628891a2805706440e8802b0323067c467402b870e00ac9d68191138e277c26682be8323248449a842d070d00ae2628935070e1ce423184e70056064426284e7126a0e1c15f842d885a246222ec95d2d32254a216c6bd039640b215fc387126a00ac4bf82bf12dd06464e3897903221f9448c833d0d8100ae1c384630056271c48c833d25850646422850680570e4c1cb8e7d18e624d41c387390d7a14fc296802b0c960db41ca862b0322275488e89df27b610ac3ed919f2312214c2008945136e10544f3419187260e5c73e8191070e1af449a842d0686044c4b54191870e24d40c8845d0686044c4b6445d8d7a10b651281cb12310e1e0cf802b126a0e4c1cb89cf11f20e1c73e89db03a227b40c891bf13c50e1e015819f11f21e24361802b1306067c47c85d1126a27344e7836d09ea1d0c3f489e302b6131c311883d1056213c25484a7070e26ec856845c870f10b42d284c70c46210443f88af070e0e441c985d30802246419c82ff181618bc227876b22cd1b0e36187e98056067c8df88f88d8700ac0cf88f90d861e260e889ec8d8700ac4f18983126a273c263862310921f9c48c86c185fe1fa222ec45d12bd188e3a193f68ba30e541cb86b70d864a1c4f1419f8056067c49c450b86760e0a22ec5d70b9e26ec20a89f2833f05c41b6893507260e541cb86bd0e72067c262946709a21364210841f13861b0446189c9276a12ec20981af03621c8c4d7928f267211fc27d8853137e) (q (ReplayFast.packedGroup 6 0x1f0466c874f097d1096212820e897f09bc26286fd0d9222aa212c9150e96583446684f504de008c1b881e503c2078c99687e50496068c047811b2baa107617b84c5275d09d60e2928a84e3132c41d420f91f6031c011820f0839031e0638275134e12fc01181e304e222f4125808f266610544d04275818e10740f281e304de4b640118275067623bc25f8271115a092c0479333082a236a13ac0c7083a24ac0e5932d0fca1e1c0f1824b011e23340ab8176818f031c0f281e304de4b64011824d128609cc13a889d10a61f7493e88b2818f031c20ec1e503c609bc96c890e818f23341a282330046093413a891512564cb43ee927d012a031a137c023049a09bc11982730dda1074271893704de008c3e88425105e083c2d488d4905f09bc37684e3112224dc0f190990b72266447989a92702501c9a247d18dda1074271893704de008c44688bb041e1f4441748bb91aa135c4ca488d91b2135c4d347d1926e1bb427188910fa209ba417c6ed09c6224449b826f0466078c84c85b9105e27923e8c02310a61f7493e87cb012a10544c3938311b51bb60f18891004609bc376826f0046138c49b841d112208cc12681e3170202bc13c841f132a134c4c5441d84de08cc011824d03c610743e88f1d015e09ca3e8c4e30fa2261420e8891126e455c27684e7132a26440e5937c8fa31074448826f0046078c376c20f2132008c1378233049a09cc0f1826f015e3c7220ec8cd09c6224449b826f00461bb44c2820f02ae1072376c26f004624dc9a287dd0f964e0c271890e883b4e0c3e987d10f961e1c3d9888d2c7e1bb445e89a9083a02544d044e3918207940f1832d02c2138c49b88c3084222fc26b88ba918707940f1832d02c2230c0478915126e1cfc0aa889119b22332461c26f03c622445c048c184de07940f1832d02c222441198029003602ec5c048bf91d2132447748bb89a22772448c93704de08cc0f281e306a60d74448962511b122de19b82fb198d09be13788fb116b09c43e044bf804609343e0827484df09bc011824d04e609ec3f488f7122a24dc48788cd097e107c26b892a9167025420e8946915f049417b4853a65a24aa422c41f00460934b1647c1804609340f187bd849602c413d45a989b2262a25fc73f02ae078c66b8cd884df09bc49b43958b5212fa137c1e503c60cb40b0839504dd17d601c94708a831834a4f87bc872b24541aa88cc84df23ec0f281e3065a05842718915124e233466b87c0818f105448d40238a8224ac47f8023018e04a42e381e301d203b4135826f125e23ec48a88530e8e072c487839506724cb42fa87e31e1621a416dc3c90bed008e16d88b30392008cae1891485b70b6c47f402391fe008c16dc91510a6243c19c833d067623ec49b82db1199008e011891484c7049cb2a41b7862226aa011c74b26e2008c13e81b7011e02e445788ff108a4d5405f891a836f008c131827c8047120447f884503c2078c2ef8269036e22d401194f9092a24ca45ac489124522be45788b085b707840f184f1289e02e4a4542d9863a0b6416d9288915f135446048ad917a22e419d88b0905f26a43a589f1133225340f188f31702135c41748ab915a277445588ee915b22b447484c711c122b626584d5138122ae26789c48a8310842a0489d913a234419d893e913b0ce41a888d48a8323fc422841f1156150413e956907f2098a2a0c0230a822274413812709be4af423c489d913a247c24289229157211401184810a2214548dc8827113b24bc48d89332c6a248a449c1c72b9522464a189ad068e2612429c1e503c60cb419781b10e4a04a2428c33d1899211606885e90251208e4118890905f023caea47e98172098a3c7d15920720ad486346fb8d921bea3c4c4d12d251e0e05c824a8b2b18042ca46ed8e761bb2271c16d09c51d660f281e325b11c0618886508de3178c13446ef807e5742374c6f10e061bba04ec09d28511b7623493408d870cc419685b11b891b062e6845c8d13096413a46878d221a6c39a46598e561c7435546238cc615fa2e9c4d71145174600e86cf0da642722d2c2b525f914fe22a844922d911162298451088a45c229dc4cf09b2135464a453586922f72296c1c50386070451144e383ca078c36a833488cb11941a7834d155111965f8835514dd118e59f8a45164253bc5a2445d8e9252ea216cf3320fa0eec83d440188023d8c1e0913888030eec1dc8f6e872f12742164393878243da0cfcf5307723d72015c3bb078e442a012c49d0eb100760cf801d04f6105c012801d833e118c00e916100561274856826b084d0e4632f88b4804b246401580250e96072c1cb870508c6240449292e51239067e0158463003a0e5c382891904da00940e5874b12022494972841512390096231916100561274496401d8722067c496802b08c6009400e842508010e4622e88fd12320d449068113119d067e47e819f08ca0e4c1c889ec8727067c13e8919125a11741a88339119e4a9c488439184fa117429685350b2e03b41c883932a5a090412180e92a35067e0cf827c88cb09f448c835308ba24b40cfc02b093a067a22ec91908c65712216c4eb2ad11006036849d2b4d0e5619c95c2857f1d34ae041919e163cfa0c7c3c7214502768fe882e805b199c17a402b83220afc0c7802b126a108c4f789e70b16) (ReplayFast.packedGroup 6 0x501c99648e18d3e4b5a0e7c4c5035a06d427f818d0172239447081cf07462e842648b9a8747134c2638ba8839f06d426281ad031a23944708c7b011e073c27f85030746134c263848318da239c0e480bf11d223ac28748e98e96313a1d1c1b5098a06b40c688e511c231ec1d188e90992044c5f8834b188923ae42191fb01b123a627f8c8106a630fa1d1d4a909fe140c71483f707da386c7128e3d0896128c7068c5b1902326c3708dd91c8203fc16391e50c9a0c3c92c83a31c3d23860da84c5035a063405c84fd09fe23bc47588e907ee0fb470d88e11c4923ae27e850109fe2e8c5d3842b173923a647288ef11d21c9c27e8353068e23c425184cd11d630c4677940c91e313f427f8c4a91df239426281ad036a52a40c680b909fa38a447783ed14be1b9c5d782431af123be27e84ff174e32541a98c4a91d713f40da84c5035a063405c8b9d1c4a0d4c62048e989fa140427f8c8f192a10ac64248e7945a134c51a48e5898a1c9c38f86fc91c3128c2258c7c900b20146bf48dd96b618b45ac486f8c0e1824729886f1bbd236e18786670f161acc2b99349040e478492648d985ea0bdc18582a489db13b4a1948d7817e4e7246ac63309b21baa469c65f2a752346323863f097d233ea3a93e4915b2ef43c591e488ef155422b86e1249221ea095c477025611e2455c0912715218e33286ae902302f4455477f89a222b22e7c6a127950b6e0e480bd0e8e173c40888090efe20f443180db05b656ba33fc873241e19fa466c3b71fd5232e2ad86509193017ca2948c782da1b54a1c843f0661231627f84fd168e2d240ac874b1da9230e04893549183022c2d9822c917b0a948ea48bb8832106c13e48b5916a22ec3228aed0e9a2c8c49181cd0222043445e82f905f62c041ba81250f164bbc0f88e610d964ec40b088bf109e175411381bf269252443b748bf83e24ad42b9876e917b4ecc4ce8b47167a131c4518b2291772c8c28293b3133a2d1c5a68113167a52ac57684c7060231e23e7c7cf27d522e6067802e916b07445a448b386a24dc2458c4ff09ca48c49638734866b088474384be81530cd40df826525fd027e04f80a90a3d22b60ac93092a2a545a455c1c925b511de23b93e50cd20a8a454d2a104da36ba453c6c90df1229661d8bb9181e34ec623489d87de5934a9048918e561c74356488da502573a429c5730b2d21462ba942a9047208c1c8401d803a28ca427c01d1bf5037600e80dc8da300743684845803a59ea0b3c01d02cd20ee00e93b68f6300743d8482f803a58f23f4c01d26cd1f4600e96508f83007484e47b5803a579a3d1c01d2b1d1e2600e957c8bc300742f04717803a50d2376c01d283d1ba600e93788d7f007491f465d803a4a7a32dc01d27ad028600e80a08bab007445245a9803a4b4a2d2c01d2509150e00e87a28a7f0074939453d803a47da28fc01d23e9138e00e91f8805f007401744bf803a150a255c58b104111ce1aa951726f61ba2212c6e10b811076290847287e318242d243218a5e14dc904431f8e460cd218ec1b32ca50c6e0f281e11b710bc60e2927a85bb1cfc42842d986aa1e22168c4530a7d0a16225851e82fb07540be4273891234ea08dc239023509be01d956684af1d2cad842518af229f2127c03714a908462aa84aa83bf15640ef406b824601aa107c49d2c7507d63a58c5483af03fc74041b7803a093401192f08347071496f419d891a06720bed5ad2aa905de24492e482b71cfcaa8411b8aa64862063c337287900a6264933e800f09bc00380c709e2073c0b180af005214f420b83e7000e09bc278852f00362f6a063c023049a09cc3f4800681831d449c74007908a001c0f281e304de4b6448a88cd0676243a003c11b121607940f1826f25b2243c1078233018e09bc36c802303ca075c0f0821102fa41c47fd8285050203042ea90810aa6170c3b5885f000e36b2060c1e503c205f48388281018e0c7418d8023042224ac0ad84f506e205dc06082570f6a07d40d1874305a241cc0db896283eb1ed43d981a305ba1c5a060c1e10046031c0608ffb041e08cc13786d903c6092c84085530b86215c42f92150f422e3c6d3907f07e241ea0bbc1e503c205f48388285018e0c7418d8023042224ac27a83710e964cb43f287dd0f0e213c32e908103c23fec2a9820f1256056c119826f0db2075c3b58177114d05f606380230422083c495815b09ea08cc13786d906e207940eb825103ea05f480789150e964cb43ee824f02ae0c7c453884f2192196c2a9876a849f4cb43ee87cb004607d419086bf03ca403c119826f0db2075c864855311521daa0bec023049e094427a837106360b643a5891482b7072c0e288d88237056c10789a711de07940f08d1913a613e40e181e304de4b644ca81570046092c04780b1119202f408d87e5189a0df43a282f905e227a208dc26f00460dc40f281e10f0e068c0be811b0839056e10781e503c609bc96c842502aa12fc125808f01624cb43f2877d09c62354458815b277e23a499e88da89c705540f281e304de4b640ab8159117226449df933d130d12fe4c2815711b110961078023084a02f425f88b5117912fe0118425017a083c25f88b5116112fe212932d0fca1e1c0c9820f02ef078c125808f02ed109610781e503c609bc96c842511aa26143a5824b011e)))) (q (q (ReplayFast.packedGroup 6 0x12b42578461119242ba48fc75109d6145a0dac4d9036924760db826891830964460405d80ba01640df491b8c0203b413e4919aa4210fa48ac7c51223060c0df490f8cca126c357460f810e06fa2ffc64b121a183c30885fe921b47a4325490b8aa607a2054cb0915c6513457a4013802602a2464c0131191214600988508d0f004c343490980265922064c013019124060098fb291ff004c61a48fb8026464200ec013003923e60098e6291eb004c91548f180264f02475c0131825179e00985e691d3004c6c240938026024a473c01315152386009964491b7004c92848bf8026560a30bc0130c2d222e009964090df004ca59485980264c62402c0132c9d1f1600994d28f7f004c91d47958026474a3b7c013299517fe00985fe8d6b004c35a473580264e7a399c013281d1afe00986be820b004c082465b8026196a396c01327411c9e009928c84cf004c133471f802647c231cc01310b118de00992b48b4b004c94145958026169229dc0132461140e009888a8a03004c91e44ff802648b227ec013245103ee00980fa88c3004c39a41bf802606fa0dac7392a9d06b600988c90761019e41a84da8027004c0a381ac802706d400983990a0614040d694a31cf633d44748066839f1804b1941b5839e06d403383c3002506d600981ad0a06539423087271a463a2c0da91f288c3004c1cc88bf088e1e520dac1ad0a0653940da87f30f4249846b641cf876e004e4028d670e4e34740098e6d036a073c3e284fd0a06155c230842707d617b47268e6724c209143b0927088c303b40d642d5a88e3aea162d261006e511a0ddc5330a56165a009c80500261c9c68e4013a94e201472981ad036a06ec27e85010e5a140c1628e57002653942ad8e4708c213fc5de814505aa0bcc6ef8dff0f7e4ae440c8da51d260b3c2478c1a89ff201472b94a71ca6140c0d694e51c8e11840da84fd0a0213fc5fa848f17d113fe0e787c509fa13fc3228eb0858b238400941ad8b2a13f428081ad058a127c34f80130e4e329a0d6c76f05f206ec0d681530ede0be438f84fd0e5a18dc29d8e112bde518435646378b2a33ec47881b509fa140466594a919ba1ccc24f86070ce6239a2cac2c50b2a1dbc478803305f206d438f84fd0a021cb424f86730d5a23aca54946111b6155c0f6879d10c221bc31b863911ea386c3718e6691eb0eec6e5486f90de181c1dd8e768b2b23d42ca81cf0f8a0fe440288e11be2004c68e48f589020b12478ccad11e2019c47594611ada0eec6b348f1995a16040e787c5002634041fd83c71acd1e56a538e768edf0b140a4876e858b0b142cacce3039e1f142ca8067078e0fd472b42c5839e1f143ca82c507ea332a2cac8050b290b161cc83b70589231612c824a917f22fc736844729523b1a45fc455089248ca3cac1cf0f8a0efc1fa82c48edf32fc3b788eb28c238041dd8dfe8edf073c3e28067002634441fd83c71bfd1cce67d8cdd089e332a393c1cf07f21f122cac8eb0b29173e299864e8b2b23d41628e7a8a7714042818dc70a4e36a2162c2c500ce23ac66883c51c8d0b161e188f0836b06d40a28595036a14ec15481cf0f8a0b1465c861501fe51a465385cf00250b161628727036a14ec15481cf0f8a004c0a48de92ae634d2393c2c50792019a162c2c5078a1c9a162c5950ab606d4350853b058a05246f447278b2a156c0da86a10a760b146ef8047292d16560da81cf0f8a16543938ee1028a33ec1e283f51cd91c9e0a481b48b2b06d42ca8db5036a05142ca81cf0f8a1c9c1fa8e1a8e4f16541e28cc48b2b0af44028d670f2a06d41e28145195906d646281b51c2a37e415e8d5c836b231429d8dd503761cb40da876f03e20bd48f241b58ab6231429d8dd50c2a079415487330e4e06ec38f81b50e5a479473088bf05e914ee462859505660ac46cb8d5d11f21a8496b88f91afe1a8429d48f9839e1f140338013029234046bf83fb0786359a2cac27f0b2920160e783f50f891e5646288048b2b16543ca8d608b2b23146fc8595029238bc0e787c500ce004c68b83fb0786386a2cac8c51bf20aa4350855b279614cc2ca453b89fa140429d94ab1b922d6246dccfb1cda0eec74748bf977a22fc25f83330d3e089c46d48c591f623fc17c81bb0e5a1dbc2ad88c50d3e55bc47c48c591fe1dbc17c872d037623e417a85732ada156c1798615097e073c3e294a705521c9c28081b5118a35fc6bc8c7f01fe39842308d6128d20ccc6c88d010442091c56348c58a02140c17c872d037623e417a92f305e6185415482b71202529c2808e2f1c3e38a423088b51646231452349018e3e1cb432688cb0d6523fe17c872d037607c417a88f911f723ec6cb82b91ac123f601f811891f70aec15b8e4091f30be48f28d551ab20aac6b042d59bfe06ec39682f31bbe4ae46a782d491ef08e443943b58ae20ed247ac8f519c60eec72b47958f2a39041588df491eb0efc1db8cca8a830c5c2a048f3a48a0f9a478ccf50a02140c72b8e470792528c66548ef806e4bf221bd659001a10da475c5010a065a42474c60109fa140c217453b89fa1404a558b42839f1c9c0e7871f2c35073e0e7853b11d23b4a29dc4fd09fe14ec47584c7099a2ad2475c4ff09fa14ec55784d3155923a60e784fd09fe23a4a418aa491d313f427f8d7291cf155497d952a91cb) (q (ReplayFast.packedGroup 6 0x36e615e82b3203136d6179956d0a7936b600386e892a3254453a4a23944607841774da997b20d6c54a4da5956a314c1a68c009b2f31141ad8a8e8e73187ca91925487031ce41c047e9aada1fa26c8c3bf21ed36165a195d716410a76003829d066535fe08381be84e72cf45978aff04e62b6a6bcc0070e2d35ce3a986ac963b2c746b94c25961a2be417f8b1a979b35e45e68bd9068230925e6ced9069a2f326bcca951db22a2258ed5bb06aa0cec58e4d7394a2589c520429d84420a7419845358a6a2f12063c0c71bb5353e6a78f6c8be736bc2f992c09adb138c23d49f18b5227c26b3c7b12589358604382309abb291c1aa8b4e9ab32c8c58f8afb04e62b5a6aac4e308d2018a6a7d155078244fa69ac10511fd348e3328e5a9a3b0d3c5684d17928243fa4e1c9c308c133ee5ba8cfb16d921c65c1887099c7338cab18b929a231d3c37e4cf599ea2e32680c05d040d2ec61d09364975b222c9e54b9f973e123c2498bac94cb29941aa8bb099f70d545294cf5a6862eba677d27d1c0d338e1a7834d14cd33763a2837e99b301d41624cd19ede0ef47b242d5806e0b52665c5d90bb623444484cc78ce2127a4efd439087e277a662c1f1040a18de1298636973f2e7c24a8b9c997f52fca3a942f075907661c681d8919f233c68c4cb9899a2e9a11dcfaf0476401a656c241046a3efa53cd421148929b651a8a6d06a629e21a2c34514d9329e1948107054d327e19c835114d5326e199816512a60cba64ad0951fae08dc81c4c87a6ba2c2a641c73d25c50e969cc83a4939b0a3c4e64c8189aa134c528464b9116192a470c8e12c9612fa63fc373037d31ee003884f0df131ce8048243201208e484b4c6d80861f1262ac0332875313e3158b20988f293c51e82ff14812e06845901f047243ca145cb81051608ec120900a98770914123903092733eb449c8fd4986b149c299864a9837010c3da4c13abca42aa607cb2706a2292a605d091046a43ca5ffc4b109e52fd607d802e97b716c42304937a2a224dc8314bb99e1a3c841228f5e975309047e64ba3848609147e24b9b9326091c4e34aa98ea61aac3978aa8971f078c09a80fb008e06fc0318087005d2d361229060968f2bb45718ad315e209cc5744ab99e3a3eda559cb5b2b8a2cb2237c8c908de06fa557c97d213621ba554c7530d5659d45544aad9326091c4bb44b7824a0dd43388e7d11c2118408484b695531c8c43744b7835e11fc25b8440954f2c2c59682ff16c12a6e7ff8a9b047e3ee254dcfa504723ed2545d1231d46409253ec3270595297ea968993048a271a52ac063107528d61a5835706b22a6a519c61d059528b676e8af4944b0f141df93569447269c17949f3934e4d62238c47108c127c62da84be93df021c11749ed962e1af45ad49e99116193a3c4c1150f11279e78a93e11fcd2796395871d0d5d27161b984610a0627124f0c72313c1278ea8f91c093c316d44d349df8daa540a4edc6172555275e7f7867b1fe5275646483b293a701741014013851e004a4e3c9c71e260f1cae349d19f2a45dc1e391c0939f199c18682be939b0c2c9ac49c98c6e08224e3cfdf1fc60f04788412b8f5204aa4e2c6cf097d270e64f866d097d23364668fdf077a3f8a466c3c3119927064e09041077a41224e0c3c3076e414a4dfc3c70782457c8b4844d22c526eead58f149373213c4484435a61610d24dbd12f1bc926ce08292aa93633f2433c8fca935f59347bc49ad9906321c26b8aa693572adc2698ab2935321441d849a78cde19ac25f49a1845e14e415345af8b5e11824cfc6930d3a11824ced061208a0ee4827499b9e5241841e3904488eb017c23a49998106034a4c2c9851332457433e914e933319ec3409152932f265c89c83bd2261265e1db83c3228126560018cc1078e38da4c9d19929e23dfc1dc8f88831f3ce44c9818f1e75264e1dc83bb1e7926461dc910c931f1d4c468898d905e1ab24c5c137028606fa4bbc40112ee44c24c4cfef2af23f824c3d6131f95261687a90f10cf243b2361d61f0e460afa114c07f0d8608a24c1c07d0175260622b915c92db25b47ec497f8e9a1be24bec7230e321ab24bdc97b06a60d44554497b988a0d745474979a9be0d441a98a5092ef45041e38f6492eb073442a429d853a12fa237c46f075d25be81d83c71e4504e60a58139037d04ee09d814d037d25b633d8fdc92d720ec0df496981fe00ba073cad7163e05dc59140df81ce037c0df496397ca29d45ff89618b9a4c8a201c5d70805164e11085b48adf00b417a856f0b25257e5658abd15862b1c1398ab8884b1d84212495d8e5e1c8435742c5848a0b124adc6652ab9256612285a11d39255e49a8af4830316840c04955864a092a4a9c73505452546600835517b1002e03a800a897312e44a74933926625447f682372149254611c82451f7517ee2fd9576929f16bc1f3494d896e0c724a4c6e70b81251e195822e928b0cac11849438d9205ba49fc41f2812166a426c3730ba21182292c077058910de2a785a1071a128c303884d0a4a200440b84369273090c49bc2411fe124d624a848d17e924ce7d59055047e400a498c6af0cc20a8a23ac47527a524be7b583bb227924b61ba8125037d24ae06580c3084d24a6a3c810a924f043c08a81b6924b1d44270851692470b240a9492188e2) (ReplayFast.packedGroup 6 0x19941288fdf10de1afa128c2df00de510c3328e170ea64a644028795084647bc2ce81cd02a609447ef8937031a0fd44e08993048625da2cec2df00de510c3328e170ea64a644028795084647bc7ef86b12766479494c8331126e4a8426189bb0e0616724ddc1151dea3cec902956085bf3bb42ef8fbf05be09a4126964d0f2a01bc14589e715962b3c56093e5174a1f34ac989bb29ea4284180886b231d0b7e7768259049a1e5403789e72a423ebcabf8937159e53d4ac9918d1f06463c84185530066161cacf82de93cf39244d7cacb159e2b048a58abc92bf157ca3e4795882a3efc2118fcf00de3f944af86b11c2e4a644d787951ea526be3a992991c2e108c5508e411ea5257e003895f039a029460d495f9f7e108c7e7806f154217f477682692c9a257cabf89ae92bf049c9f2964b0411179ea2893be80df180403783b5882e09f2037c06f0c0230147df8ebd2ab601ac9549643024e0ed42f38fb70d7e09a44af46bf9f7a06441df8932813f001c04f45e781d23af2037c1e30c0230147f28fbf1d7a556c03592a903a6048435f81bb00de044408986e90546022c7dd84f11196475455d92b7126d01be77691ef1fca3af40e98fe71f7218046028fb703763efc03592a90242556c037855b2a92179c20889e72541179e602806f0ab655247768ebd03a63f9c30081bb00d64aa4090955b0b02179c7f28fbf0d7e47bc4f382a728160b2c55d8b1515d9279e0f1822513cd01be75e841700dd279e3c482a3066101be30081bb1d7a4aa40908fe713ce517c0374b15891224da4f3d2a107d631dc955943880df1604300806f0bcf2b2c5ab8a4b164e303c4b08b3480df18040dd8fe71d7a3efc0e9806b1fca1afc1fe92b103c63804602882f0b2e47bc03795490d5e130c751406fa3de3f9475e81d31fce3ee4a7b8c0500d63efc35f80d503c6179c77e870305521e244f3950f00de0b123c0c7031692121459f47038912123c59e4323962a34140d187810e061d1c3e58323163116765788b49167e292c58b8b510a5a16727f3c601024e4aa413e4fe5835606e40a94fe183f63bb27efcacb157a2b1c5008707158527c6391866113e13f6e08980a89f9f078c021807f28ee147c38f4fcd959e2af417e8aba9f7f06a497b4a05940a284a724c9370456412cb084795a3de47840e6811302a61e54724950a9733123c2448b989f774c041fe4fb98ae227527dbc9e50ab655da7dacacb2b922b02785cacb1e162b327d9c76f097d3ebea9083ad297e15e417a4fab8bd23eaa781c3c722ed26be1fb8415135d304e7818c13048608e48494f039e06418a7d6d1c124023e52794cf290782413a7d5c0d104d13e969c884be9f1309647764f5384d23bb264bd3c501b115a612c8568825b04b43d74c0b847a090c7fe45ad8b5a16c429d4ba9981640aa115c22b192e2ea48154f3f836209a279ec16f11913ceeaa2874d0c8a55025d1c27d1dda0384134422b992e2e8c1154f39a4ea3a9a4d8c9b11f9d3cce4e591d49e3b171caed4f1580fe3c4e12e95809e172b1451b965715853c0e802823d206d3b6e34c868f1db53bf630886f311953bbe20a8ae89dc31994a214edd878a0edc7a94edb8b2a222c4654ed986ee3bb22f3c68f0d32179c776412f81e6080ca3a8205025e592a76acaf12b8a2b9a769cf211e9e090c7af4e699cd240dc15c90649d8f040c1524ebd8c0209f26cbd24b2049325e7e2901f048a43ca628d5cb070a314464b446588ca365c5e941fd8cce07f2749c69d11163a4a758c2411fed2d367f78b4d23813a767ed915a83fb19740fe4939a83a2d6249bc9371d3a24e2751c74d09e53a76123962e85173c7414541fd83fa1652749c6d7133d297652e82bd0562434252ed04d05664042477c60911dd112622a8449226525ee4bd8ba1170e0d5452e4c27ac32309a747c8a904953a2e39787210d553a0659095c9167d278639589e09aff00bc081c1031afd39ee2ed857e9cef1cbc39086b2933b27044ce438f8eaa0e3a724c5270a663922736c72f0e421ab2733d4f5159e1a348c64e639c5e56920fec1fd0c45395e57395c915e1253e37986c9129e0ff2729c7391cf925364a68d3498ff041c0818c7f054122864508af49c9b1d3435645af909e13ca2d5c5ab0b5d391e3798dfa9c8320144e44e3d86ba0d445ee48e18b6216b44cf45f98bf22382717ce2f22020edc8854e2f877a0f0c87b4e298b62251a6f4cde9165138961b98b1c9c3f0c94a4682a69c3716c43434e1589620ff2708c6670dd9383633793489c0314c429485969bff00dc16f4dfb8e461c643554df99b5e5a2c63b4b13889646ca56acb13161e05dc56a4df596422d141aa8a449be346ec8b983b9231537a62c58b2a909b1d4c42648c386a2230a671c4d92a99236609288d891ab0d6c46a4c9f8d8a3f9252bcc9f14ad28d651a8ce2993f0d2c64f48f78aa623da255c741095537960e29264994f1874653425180be09426efc007097d18de0f886369bb715ec230400b855e002a6dbc1c11b6d129626384a48ceb0dc433a4dd986b6504230dc4cf0c3523e61ba88f89bab091474e459d868216726e5c1092cb537261a192e08ddb55b43764dc7800e1e8a5c8ca6517210a7606981be82cb059414e49f1800e27c26e2c30b217d36a65048afb16461c1c58f4da59b4a36a41a7835514e9))) (q (ReplayFast.packedGroup 6 0x1054262848104da341c4ca9611188e3614612893b25d63ab42844c0f9276309a4fcc9872a0a17b436c82330b82217c3d08caf2a0d26be4d782f10e9e260c20a89f907fa4ebc37e90bf0d9202a463b8fae93f31804178841500de260c20f89af093e5484054961d14be3b646e3806f08da341c35a86f313f126be300802b2a0a260c4c3841f082a05ac7338247135d27e60b58a32927714b41bc81c913f122ae24095c88b7b13645254403915633d2178c60105e2314c20a826d181e107c20c8481084616f43008b1d083212044c184230bda092c1068dbd02d624ec4c9952d1baa0adc2d084029b7b58446238aa71bca0d5441e8ad72bb22c7a2decab312ee10040b59611140a311cb0695c509ae2b5c2de8b1e981f18044c1841f083212044e38423082a05ac6074c538c02260c20f82f10832180c20a802b1cce092c58e837318a60fac63b86d5287211a44374c5387fa127c279846901552ea633e86811ff10bc65d4841f082a0bc44c186012c3a05ac4c989c718a636f44bb42f1883e10541784c53946e2b445608dc1159522ae4558c5306ba2a52455c35306a22ad2178cba90c020bc44bc88aa85e3108c20c8c47140a26bc553848106ba02441784ba9883212044c186010846107c4c38c1b082a00ac0b589af12f202445598a412a86292a4c1c9831fb61d3c1368419026e050c24083f9011e001c37e86ff275e1ca436486cb28ae42fc45f841f082a57bc5d480a90f12043c79e4ba98c02108c5d495ed1ccd3f6e20f89830c0209b47ed8423257e08cc0478fde9fb7260c136841f1fb53f7e20a8423083212042f68c0f02d654b44c9818f12ee0adcad44c0f954e311c5029611181e47f46f24fdb811e106424084150c02108c5d48a4b16b62c9c1aa8e669307108c02193dd130601ec7dec06f1db2262a7ddceed0bfa09a2455c16b12ed0bc66238a052c2214b4455819905e13ebe77685fd1d45341e3a792c508c211b46834a1994320632341c743259e1d0c341490b8e5a26ec4854fa58106262a7c1cac1159e0c0455d41ad919206fc0d680cb005d3dd646481bf010600ba7a9c41f093d3c664d390be9e234d745914edd89aa31e2307c0830c1d3a8e493826892171cb47d247618b821d844854e99803253a274ac0b5014a147a52ad521093d262609b8393917e4f720cfc989033e3c641e18f10833f0f141e48fe280570e4c015819e920311ac4804a19a3ba29523f4c7e91eb2286487e4e699ab60ac46e94d1d9db21afc31c822b1d320cca4dcce690005176e00385d90bb626e25cdcb9b157634745604e7792fa4b12734ccbb078e382a5c9cb932b922eba503ca1514120cf450349f18cc627c2733d0f121d20f1c7a74e49998233dc3718cf0946728cc4974e418b46182a6c8c2bd2209306e5048a0f1d2a285250cc3bb220d27de4fb8a1913f1302e50489f506aa28525edd47717b63a621c9d10107263d425d4d5c91656282460d8d30974b2d6cae48b2c97372e6c596834b15ed2e6e1ac835315cd2e0656095c515952cf65908c79167d0d0e5738b0d06862cb2201caf515d22b4c5788a030e86100a199cba918162e0214ad2bb065e0a54199802f035e06c403149d184da51d220cc419083e18043a986b30cca4a6473b87811ef2105443744198c02274459e929523de3efc0ea8419125a054ca5f8f791b0a124cb114b3d967a2e6a4e8c06f174a180484f83b5082a27440b58f7893a309b42f68233161258446238d851ef22744b0684d5074245d4284883d10123b24ae283550b82217c3d081e91335309e2848c1ba3fa303a609ca4326ca28e2607c0d9277e2b6605e8ad8974b180484f8b9ba2423d641e390fc967b2cf488083c91ea12cf61e183c51eb92c56136820693d727ac88b460b8aa6182c0f74affa0220abc82649e793ce0aec1578f1e93cf3d341568f30938342cc81082b5220926ee11084be925f51fc16547e99dba36447a84795925e44d2381c0610fd117e65498b20876b47847ed42dfa22619e488a42518abe0112037c06f04a2108413e4251883e01ba0b5d64d1f5d04a609389c30bf21cac0b59000813f011c3e2406f825207340a981131f7e3f948f7897523c209440378007076a1ac494c91e506621afc16f827d013e063420b83f5297e2e6cace46bf95822af455d88b7157d07ae73481ea85bf304c16f893686472c1459382fb15e1084e57f8b2105f62baa094c06f076a385c35f86b12ab64794035929904a23f948f7833102522e8c720874d163a03a41458acb146e2b049b18ad0825347bc03783b50d621afcaad91e525320cc470b8fbf1dda04a4954812727660484128820d05be4a8426182130d861d3437e8119098a011c3818acb146e2b0455d834d06451c0e49b959d0e06303a109c6bf00de0ed48f792990d624aa409393b32ab6479419892a10986094458e8213159628dc56481f52d3d084e35f91ef00de0ed4358955b23ca4a641988b1d1f7e385c776812905be4aa409393b32542130c12889370f2a2d5c5258b27167e2d6c5a881c309b2084a3cad2a9024e1c0a35fc25104f916761e48f74876b09441da859d04a201bc13e806b2552074c09386bf2bd2304c73346bfa5e6309c5d1459d800e094416f827d255204944f342df9f7e3f3c03f81d31835094620a8795084601bc7f282df1c2e4a643a99443100a) (q (ReplayFast.packedGroup 6 0x174173829c85132d1459f8b21270a2912063c53505122a340634535951a14d414445eb8bd6118245cc0cb1171069e0d38c44915f22bc1894c4980060a0c1e283c319d531162fc847a986751ac0f7446588ca123c6d24c1f831206140df410b9a32042c91b45eb8c6e17aa238d2bd095a11c45894c0f983e0d246044a1f944227ec19d8a1e94632884518835513f52ff62ab82d303dd2fce81790c1056a44ea5f7c61d281929e60df83291d8d27e60ef85570a9a4602448c9f9112229e25cdc86f0f560eb2506cb2f17c62832589c61725612a5e7b69137078e455252ad41916bd10665f98a5485a310641684a79a086413252ad16f089a46024c0c981227127e6835905b208d27b68e4917b089e46d24decf8f1eee11347c049b98a0609ea4d7cbf109922faa222cbef188a0cdc6194419888a26bc22b8418935f11145899178931b131c2698bfc930f09a413d498394f22cfa4a9c1cd1211252e38292370625242e093847b0e36242a49ecbd311462fb2494cc41154a0d5464242d1927a0b448be8447236d242e391872b13851e3e0c6815f0dd1042e3c7810a92134a8c4e548ab8756109a3c7d47924a91cb6396878e914b0424b03489188ae112c82e42b39e620acc78f472d9b7241ac15890e28cbf197c39682b324fd1cb687082b120c9197e8a990c5056a40da2fcc7230e561cbc4e145db98fe0a8a281cfab0f4a488a20cc44d22d50cbe494946e85e307ec1784323851e2734391832e85e3049400e418b8a4e14c429989cb13e503f60c5860105e239dc0c5878b0bf2140c178863d0542180432f8419093a126c13680fd0646265421d8415168d10ee15582b71aad0c8e300865f01fa062c3c585f908321d4c17885db04da140c31e82a1093a126c24086870d9210ec19181cd27550c8e191867505560adc80d9011078e3c7a33acae514760cec573465f831618041788e770a0617e40c5878b0c020bc42ed87531db22424776806f093a126c24080070d22190c34386390b2a1b2421d86bf0cbe04dc00e801f045e033232fc3230687295c573835714810c8e211841512a50bc6300818b0bf203f4191834305e2264c30586e305722bda1a1c60103161d4c736894a85e31d4c73682f0864718040c583230832127424d848104da140c2fc80fd0f160f6c32f8343017210541258c49075d0d0e4bb952d06860adc7e0465f8846197a281c6010316140c2ed83870d6a1a4420c45038c02062c3c5850302c219d439289bd112119d60c586010cea106424e849b0a0605840e685f901fa1d4c3c580070e5a1ab42b0866312151cb6109872d09020dcc34886510ffa149c4ea89772a5a0adc5778ae715c62bc45768257279a0e42281c5fd0cea0dcc2fc860103161d4c3c580070a0625f464d82210ac22632281c601031619d420c849d093603f43c583730ea61a443fe86870876140a33ac18b0c0201bc19185db1cee1a4435a4323831617e407e8423082a01bc24e849b09021e2c5cd88ab064517e62fc89830846044c300818b0d861e2c20c826d0902126c24e865f882a2c7455988ab16922c5c5828a0f13da229459a8add1496055c32f811f038e1cfc33a4983831618042fc841909360dcc0038ccb0ea6043c4ed81150f1603f424e86c30226105428186ad12fa2abc14a82211c9e20ba281c753082a120413684230d2247943fe85031a3e13cc4a983e7181637d41fe8a49011e303c5ad88a506aa292a4a9c8ab2c6e2d245a8842b167d252e1788976915757146d4460baa024c748b483c1230117e6300818b000e332c3a9806f0f16393c76c8faf1dda096c2fc86ad131a1984113892e8bf31a1c2d8898b08c7021c4a343b58b42182a178c415155d03f607e86010316106424e84810ea60bc44c395052a0e32bc3cf87f1005617f424d878b000e399c1258143026e0ed4089810d0222395c158846306e60a7c6e944638056276c7ba8953216e061485989ff1a2d0ed61da924d082a0eba1dac753000e1b0c0878115163a10541b9886f06563dd2178c0fd0316106424e88aa81fb062c1788419093a180473380b90492106424083b50d86474407e89b90832120412483b50bb639dc95286872bda1b2437995c90bf2345a1dac463163a51e42798a491a2d0bc6178810d0222060c4c142f183161804037849b08462a8420a83af0055062e1788113031602a41da95211ea513be9cb80628317062c17881cd09de1d3c45dc26d275513be30082f102261934277830392960c0c57a44efa20a44b41e38f60831726bc17888bb0e9e062c088810d0152260c1ba92d1217e058439588da83170bc445d89af031604340e684ef25464ebc37f8b71217e3472277c2f1117626bc0c584ef115708ac0378ac111562b2a0c5c10d0e9e062c37e93af0dfe1b2c85f8a97015234724d7c11305e1260e7de893b836e3bb245dc93b05e2044c300806f0152548485f8b9b093e19bc4bb88bb075924ee30082f102262e6c73347a3810a1ba2178c98305e21e8c20a83fd08321d3c37e86ff0e521b24363894f1d9a02144c547a38832144452a82f1135e180411986d9130617b44fc8b090f46264c4e385c110be1e84930952c8f47180417889af13061064288849f13f202a400387a308da1ad449d86f3146524ee17889af0846001c30089830832144424f89f901521e8c23686b50742) (ReplayFast.packedGroup 6 0x120477692c911ea1b24365816f0192488c7d7828b098a26b452c95bd14c64a6c3a3884310d217dc2e68b8514b60cec5bd4a5996da571452c4b6d94c22e345d58961172d26b6b048b9c812f077c4e3818f1f8254b403a8d251866025a44dc41706b259340a480d519b20d64b26889b1db203840a481d301aa011c1fa83e90f8a4814154852b135a126c4be8f8d25622db24d6ced903a6038402387c50552226c0a4842301aa127c5d38629051e0a2c3468f811d5a26b45bf4ba789023e34b0e8fb491370d640a484172c9a226c06a8cd891370fd437f43599db203844c58137029212042118da9174e3794795859b0642126c1ac8fab1dd90d6621181bb03a65a44ad08fe711361e2464a83589fcf13cc7d74f2b9bca05246d48ba71db203844c581550345394e896844f22351cf65628ac3159628dc566868d2cad068e70f8ad1158a2b2c51b84d90e7a536c0d14e1f832200441e38ab89bcb05246d48ba71db203844c581d328c2011c20b83f507d21f1490285270a5614bc1548da9026e03546f295a11f1a059c71e82d49bcb0aa421180d5075a518c24d8de5051629243468f809b5354843c5849e974f3b640e980e1174e1f14023924d0292108c7768ba31f561c94a57897f0b3608da5d3c42301de2e8a139c273167d0d6614583588b9f149c2e744c38daa130a5cecb9d2b8a2e1a5b9ce530c51296696e8a5896db0fd41f484bb174e0b566d48f811c3e0b5482883c11e55130ea1c83eb09850d6651a8b7306b24b0c5b64fdf85521b6432486f50de6270c230859f08da4ceca9649a1acae2c7a081c08702060c944d04f91a54205b420b8c7691d7040c19288ea99bb3374ae484d514813c9e1458aba9793565c54a447f8bf211fa536c32517910ace15982b1057a3d3251aca3514d93c5e0018283291e0f147c84c53ac8e53dc6298f27056a0edc9ff4cfb8b3602a478b4a6d94da33ea7edcc95168d3f36a9689c71d9e063a11bc02b046e3f3266cd52d031e271c4c98fc119b108dea96818f046e271a7e0c02b2a5a0aec3054fbd80c215f420b83b096f32de41a08a589f5f108c20b83fd1c023b327cbcf25079241227c8ccb719ee0fc46544f8f946a29b47d748f3a68209a47d5959482131b8c4c940898212022425a88f29e931a04a124f299e923ca27c6cab903222ade1e0893294cb29941a98351156d3d1e8938f5b0782442279ec5491e793c9e7a38f269e933e3c7cb83bf1f213ca668e8f291f1a4182794cf29056a3d241e090d29f63255c72b4541a152453486e91bd20be46bc2d185409f5f0be41ac8b7311462db27c0cf811fe93e5ea9b8fa09f23414c8cd82b521a93e3e1de83c91e523d1e7a382b51f153e3615a90de9f03419c8e3852523492f668428f910ebe417a4b1c96317b133765ac8b2716ae3374345c58b0d1535667bb95c91ab13dde56e8b49160a34ec59a4e2584961bfc7128f1e9273572449c448b86ae122a7a9c2471f611a363468ace9e533ca41e483bd1e4d3cf633c86349e631ca437c4f1f837e040c6aa4f179142255c8904ba7a8362e9a668ccd107920efc8a04eada28a456c81d85251fb139de573937115e139a648e8eec9ccf1cf42874e3d95922b2c2648ad0984f07246134b7f94c22ebc1a48b7e82574f940954bf38ca6197a52eca5d17e529b671e8a6c9bb716a413b448b95322a542458a909b7b01ec0694db9970e53b45ce4c998c623262631d105056a42ca611c4f509f213ec63146eda692062ca1f45bd935a16f45ad420184021bb22bbc2050aee1eac6ed49ed815237da132c2651331106620c89ec857336e46de82b9056e41aa4d7cae515ee0cf4573498d95220d0461144cd935e263460084cd17f1387e03a8077214d129e4de89ed0782458c25391969c230ab48744d91856e36422a0c2350a8110ee21d8e689aab021c70f4b83861a3842292c2450a490cfe19f8b82976f180492044b9811212e24b4c1e512d1002e5db800a971f05145c7401386ea004a557c0151aa922c63a688b0922b39b45574437889a10da3acc043122917fe2ad85fe866b1d6419a454185621502252c483094931ee3a68c7a936f0be44db4de5a66a28cc25d49af935e2fb2656cb5509962d625d3cbaf174e13445304c95a9e64752614c4d7173908ee656823b1929294e41d818c86b32dd452984d716e50cfe1a5833f06b230a25f7cbef06ae0d345c64bef94c20d2c54a476581fe0a7ea798bef053d1bee5b78b6d16e61d94529410785460a8408392a4868b295c5e2834516d913863a884e10df5371e4e594f3024a23ea656ccad192936f681c82bb22b117e638d85f89b73476c87749bd937a3e320b2c2a302ca0a826d4cfe91fea0f0478b42df85be44425ebd129223e19e48934bd5836e09ea5e4c103053d2efe07f95fc94e32f245388bd490472f145eb8bbf10462f5268fc78f23ba018a68ed6291f2d27e63349296932f0dd474583128eaf265cb0291348a27144c3ab41df93f2077c82685492091292652489829a2f106ca7d4d0788ae2c4267ac3b91e8d32fe68c8cbe999744ec8a183bb1ee531fe20983ae98a73e0415a8f44908b21149f149ad9902260a4d5c9ad1356135426c8c988f1f001c3c74c4583f60c4a238c61708e102ce0c692a31ac1028e05180b3005d28fe05186e88a6b0cdc51f42e797a630841a08a8e853b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c70081bb03465524ac6824a8347232c4a7853a8207108400d81a30126074c0a9812524ee09ac224945f082e0fd477a8781297e0b5413981032b21112600d809303a6054c93b8781082e52fc7bc41a38036024c7df81d302a6049493b8423013e09ac20b84210f02068a0b4ce5b0b4d006e00d946101da006c04981d307ee10840b480e1013e0c440fad09f126d05a600d8169082e108417c809303a6108c0fa83110e7907d6a2f8527285a011c04f92070df6119c79441698466006c04981d302d20c4418581f5035e248c1fb945f04d6092c21083f507d2149c2a28529040a358437f9335213e024c06a8a4917b107d60b481d301c22154135842106160c4417c8417025105a600d81d301c2027a00dc0ed0842024c00d81f5084603842cd955b2c66074c0dd86530d42160492687c5002e105ca0b8263136605a42248f8f068a4b643658f130b491126665879512c611242448be883eb10840fa4329904e372c75b41f581c203a400d82f90126074c09a81bf06520c44926959b033e3e3c0fa874d0a0e53e43828665215e2532283c50706860904365899d0bd721441d945078df62e645f74329803603a417c8093033e566c84f81f486370f141e18f2c83eb266c1208fb4803703b40748423003658cc18882a905f209ac161824b0842105c04980d51bf2067c0fa909f1336470429291a083eb108c84f8938825355fc6ac401b81d2006c13584170846166c3538697026a074c289824b01c225140df401b8842105c12581d301c21f1400d8135037e03ec926826b012604a4aad81f5075e57aa094c2f9062635546fc83fd05aa1c1409484af09e50b563c08d58825319943828e6f0e9a327c09441f5a46e1ce446741298c86238409441698cbe53dc5128c5281df20f458f8cef15ad03266568a4e8127038407480c904d605240e98423082e2fec16a80ef02d20dd404992ef0f16199c49681f51c021a949a385eb003e17dc194894283eb03840b480ed01d2105c07782d5019209ac0e9814902d6032411980d525de07d414789cf057f2c744bb41f58f164bbc092831b06ea4934afd82070a66062c53c88f90d0e025a073c273163a039a0b4c13701de126c064826b17f603b420b80e10292108c0fa81bb06425a4434f87af2b420afc3c4892f290e05a44c542bf890253cc6ac8b4704264034073c0e71eed07d6077849b05aa03241358bfb01da03a420b84810846068c24d80c904d60524240827304d6356415486730466108c06a8f7701ce07d4a9689c71a4a079c3cf879d0eea1f2404c830706121b0c1aa8d5d167634ec57041f587420eb42bc82bf190207d42838841107a212441288090fce3b246098d5d268a321a0d1d24d075e35645a382131eee54b415b80e681df0b54064826b17f603a420b80e10292074c24f80ef02d60b5c4968e7d02da229425783fc81df108c0a480ed019209ac20b8bfb05aa192c24f80070b361d7c623848104d62fecb0881c51b0a135428488490fce049c07680e9082e03840e984232a1a26849759345184a2a9c1b980ef0d96262c12589552576299c0d18df907f926866f489a094cf0384074826b03660b2c78f824a8ebf108c2cd82d5019209ac5fd80ed082e0524119848101aa299c01589391f7a440483c8f5d20520e6c3af464ba49a02a424f859b0902299c015893908d20ec488085cf1ca50b5607080e9019209ac0e98b0905aa4bbc496945f12aa14a45b642d5a8c203b407484171612126c5bf83e907ea03241358bfb01c2052411981d301aa04dca16804728be39b44be87c50a4e14ac297898b2c3e54c41548205149256843c4808705a9039eb06864b2b8a1d1c0734b0987d20fd4064826b17f603a420b80e10292074c24f942d28be14a45848629125a25545b64b098292074ca2f8545093e049c211859b019208cc24080d514ce2e140549611188e2c2426a8f811bd257147128a60970b108c2cd80d51272449c7e5902919ba05d4a894945810e0c742d8894496ff0ebc1d68b7b802a2f9a49cc9391bd12db66b0824a959314dc2978596819303b40644ac795822b145658ac7157e2b240e58d2885af0b5c314410382065842533cb3f165e2d0c5228b41038a53aa531c34d16dd226e44d84d509a6299a064c0e901912986a1682ca94b71bd4379831c94b326f462a8890928f0784030802e91372ebc26c8a608d2b2b9c9618af08c972d5c59492e71499040e26a8c468193040c06480e10846192c34a86a51db23bb4700898b04ba021c4a384608c97108c2cd4513ab1655da081c4210a263b6406480e10206262c0438f131c521a1a081c51309363b6406480e10292262c20b81d31db225f421186890f16040c165897f249a1f1451a83af008e25da289ced90192078c07081490902074c2118417093e262c0438f911e263bb412c8da90206226ca1683fd0346144c279864b02da35020d1c94f0dea0c7423681a3135b02a4015489b859647541ac468d848e3c8a0d1c9931fbe271a064c421084603240d1869f0b35068e0648ed901c2262c0d1942d1c0603547e641a3a85a05540d1868d093619149268417075d1a3670f84230d1a105c78543598152395a064ced901c2262c2118359113651842cd80c9259223d420b85f7897238547f340c98846166c24d934128c2160476c80e1131605540e980fb026e) (ReplayFast.packedGroup 6 0x54bc9b7884115d22094197922307ba2bbc72b80a904c62bb41c88aea865f21243f38841104a2b8c1d087a500ae4d747d58aed024e2bcc5788a0303922414573827d2662086400e867486431bbc5788ae306422bd424a83588643108c501826315da1c1c77740d7a3fa035a178c571178508ee2258d50845b00dc8eb41d383c6147c0e941df822204340f1802f10763e920e9c22f045a06dc47d41b987ae03dc1ff94ac83471a7c2ff416992320cba036c019004201b2094c05101a504861e283b71f0d040e4de89bf083103867888afa818b2ca463c8b568187030c1de83c91f15030e8cd83bf1f4102bea3a8cbe815b1c44a73409794ca315c1ae8a9880d72a4c5e44069a0ce0f04828404b94ae0d0c5bc8344803703b4025806b0036044c1bb842300d23f940578097015902be34f8086815b01ac76c8233009650b40fc8003003605c406a94892a2602666c383c7195101a621181d300d606e40258149020650b4624404b80d60dcc1ba801b02264f9c211804b028a051c4ae859b0152340c6e98e1315ea0ad46ad404b8036044c035837306ea0ddc211804b00d23f942cd849d0936502c20b8b4680d301ac12981f10036044c397837306ea4f9c45786730096052414194611db2000c11981208097006c089806b06ea4ef4a2580a9009602b476c404b80d6094c65d804b003605c406a8d0d1db200c411980690eda1dcc04c4097815a3bb2035c01b015e03b4211806b0b3606ec00d81d3012e556c08980c300de054c93b826b23c6105c0e884f111963f6a061c06b03a6038400d8135037e307c0b194611f5d025e070806b003604440869461026e262c19081631f5d021e60393ca80d703b4074801b03a6044c088810d010e517ca16841703a20fd42a285290a5614bc38b8dc7012e01ac09a80c311f606fc5bf815f02c652d437f8129257a1994117828b173e150432f84cc80d7025c00d808707ea074c035878e8187006c088810d0e2e044c0e982f9026a23ec0df815f02c61bfc094822f051621c46a78cd10345025e00d8113010e517c2958111021a14bc38b8dc70a520fd40e8942d029204dc4c588fb02be058c8ea86ff02521334117823b1575021e00d811303a6025c06180e103be021c035815324ee0ecc23a81690b9d021e00d8111021a044c0e98135064223ec0df8b7102be058c4a39457018a0bc4382808711e63bb2178c64d275e22ba0efc01b0222043406180e1012e044c0a4813713160c8447d815f02c62dc44a3945705de0bc40ef849b093a2b1c14589ef1e26386a178c01b021a044406180e11316057c4a38149012e04dc08988fb16e20bbc0b194570642074c13581df09361a6c20b93ab1735077e24084230b9e02a468b8e8112724404893844b2235030e04b801b0226074c0ef80c305e249dc1d184ed0f023de21d1d1e113590bc600d810d0222044c0e98135064223ec0df878f1a3e031411b8eed04c2267c20b84b907f908de6228eec818b092c09485290a72238432740c38036030c0628dac83bf025c00d810d0222044c0e98423029204dc19080e11316001c50c81df046e3bb4130841707fa12e43434237800e3bb434482f1046d077e00d810d022604dc47d8b711316058c0af811103a60c840a4826b03be4bbc34d93ab0aed077e32685cf040a4ebc6da40978036044c0e98423012e10d40ef91e100d6054c93b86b1076652fc299841b192a33ea0efc01b0222043421a80e1012e04d419083a30036044c088810d026a0c840e981bf02be058c4a388fb0892077c68c92551295077e47381de8893006c0b1811308460c4c32c8ba313de077c29c92bc8747006c09a80e1074510d604b801b0226038421a91e10d6226b221ac01b022204340e9813506421e3c68f84351fc2006c0898111021a04d419081d3037e058c21a88fb0626098c47382d116fa25da21ac13500360e8e47d826b049636bc1fe430589262bd20efc2d116fa566a04bc01b021a044408984230902052409b841703a20c8404b845f0936038447d889d27ce077c23480a9127244047e590bd223610642a584351919077e00d81130292105c0708097026e23ec44e849b1359025e00d8111021a04dc19081d1082e052408981d301aa127c070898b11f6057c0b180070dd2239c024809702d6077a04bc97d2a96006c00381d10222044c0e98a19012e3bb4178940b099a353c2538b7c812f006c0e88417021a044c0e980d5046609ac1d18667060a02cc04b43a3a8162d1a190cd79183d077e0ef940b14b22baa0d1cb931b720e8c65c412984d62db2050c2ef1c1a4d62043c08711c208ba049c5532bc632ba00dc0931db2006a049c0ed014208cc049801b050606e40e9842302a6075ca3080030206166c33981219e2e11541e28cf68207054c49186a10b9e49aa050c0ed00361ca40d9872f012602846248047240a0fa420b83f516fe1304a5a40a183a6006c0dc809302a60be41ba872f06ee4f8c050942d082e108474581288143006c0498c48803703b400d8093014201ba073c6b11cb61942050c1d30036024c0a9812100d6108c08181a31592028421084230b360c84211809303a6054c93b826b022a1ed420b81250f02092c79d821f01cd09ce46586f30a75068e049801b03a63efc63687c504d6005c0a981210846040c0dd8125054647bca3084170a26)) (q (ReplayFast.packedGroup 6 0xc3c47d81b711720be413d841f05a90cb6112830f02260cb2112c111021a032c0b08373039a089413c85c50f7e01ec8ee45c58b8a032c08991e1065917160e6837302c2032c086811104f2020c10f87bf00dd09e6003865b0f6908960888113021a032c0b08373039a001c45285d1065a1d9419887a923ca0a8c4fc86b113ca089413c88b90e663ee409185c5082108960888113021a0dcc0e68007036e089447487b484f3044c1968111039a006c00388ad0e66147c10f8278915b006c7df808302511d961b98725253255243678272865b05843b2832c914b044408680cb02c20dcc0e6801b000e1e2c8f0892d00ba06dc45c899926964a64a0645d18ea61744198889da3ca24c22e8c5d12531211e6b9827c819705841b9898b108e001c06580cf0dd1214608888b8908f12740b08373039a006c2138753028e052408681130222262c0db885101fa01742ea82652762211a428c3f527de3bb2423c5a725e9004655c8933077200423b9c27f25dd1db67b082b51e811d7e0b384408e3f168c9368e2686df0dbc1b58b768d9b00dc1229447195d17160f28db3011635fa2d2ce87134d0f66930879f0eea1e5c90a80370b4201dc1ec933b0136128455544ff8b9e0ec2178c59b25aa03f20f6c037057607b4290933a837303b4ae840dfa03a37cc38f87970f3e48543ba87f121ce1694868803b1aa2037c86c82f11e9a0f1c1e283bb21ca438486b8601087a436c22590e307f214447e18245037110f62b8810128c611a421e852b0d9a5a4420584fe85e303b40a390e10dde1db206fd01d0b4a434438f879f0fe235441f590e308a243843af80070e3e1e7c3f885a521a20fb47e183eb21c640746a8845121c21dcc87289ff21b6037c03283bb05e2435c00f805b155e29fa178c3c70776439417890d68b4b169487385c5203a154c38f879b24ce1e5c90a83e907ea43648718077244e0b4c26896588ee70f1c3afc1471e991c7e80e871f1f8632bc873471fa03a0fdc868826f2196407412190e68b8b40741fb875f1f8516961fb8fc28237015414340df90a2093412c9089108e439406f826d21ce17147a687731f861694868811b24820f14870411ba196168c80e855304660b2c08d85c301721c5a2e2c851108e439406f826d25724bbc2cd40df90a2211c872889d0b8a097c3b98fc3114a03a406f807d1be61c7a452c8470c02439206fcdf301be09f244ec85104b222748444773908e1dcc87247af82861eba44ed01d21960b2c8ea82351575211e42882592112407444e901d11263d34428825921120934a188797243a211c86c83c707d2434244ec2352195224e02a8ee690a31e3c872947521ae0f047a69349287e15ec0a293588f5f006c4c44799803609ea186c30d00e51dce3c7901d21ce1dcc90e8797195d1e3e00d94548ee7093412c87728efb15c49044773a9aa42223b6d0d7077a0edc872945d21a11d7e12090ca8e7b32bc6ea87990a3a521238bc71706b60d54573471794760d3c52046fb862639f492a8d188d2f096413d4543a79e193c2a186131ad91a2636393688d0b2c34ae48b168cb303f413d46538cba56622d6d42d2cb915be30a82c71b8d129637f8c1f23be3cc20aec0b902b90c86124898685031c6caa0415d82ba156cb2e415d8c02166c00d8601199a0574125800704f6087412c825b04ba086c41785950ae2597432591e300c61ba20aec60101da333401f80ed02ba1bfc0c4818510b10576300803f01da1d3492e824b28c2001c0e8864528ae1a8434f868f0c7a16b494b84bf039a04cc13d856d0ae615bc42c93fd04b6192c456815507fa0f3c0ae82810426129417d8b0315f22c1419b8320894b074459388b515f62c9408f84a485030d143298c411842303461e8489050242e2329c6530cb2306445b8c308cb31224ae44653982e22dc617464b8dea1bcc4458fb28bff0b2404345f78e8a1a122dec3750292331407e45a58aba214a202c5d7080915de2098c768a97515c95e86c50ded1506b07839c8a5f25f437b42d3806e367411641ed8aae0aec16981ec8a271f046fd44c188fa11e438d8723098223fa283cd990d0219f483744e9803609da168d2ab05a112e6099801c894f14ac2938dd088eb1ea4a1c93f48893056498a44358bda106e00d827c88331a2c44942dd8fce0b7220bc4170e8e54e220bcb570e822d621d1c5a3042d0d765ad8b1714964f449a243598ab624321a2d1e721fe4464223911e865f16f44c1432184960834472934c82bb006c501890503a22bc4197815d011e3a5405c88fb15762b94573874b261e1f943be93bf1ddd0576573832f068a0584572815d06862bbc3a784f103a2073437f93af28ae2dc45758321067222ec55d432195e2131c19090ef228e4d64054842b0e0a2bb21a2c4f127910d0e3a7925c865f074457884f1039a006c501890515e60cbc57786c902c60d0c9bb82db15a60ddc0df81230dd10cbe00d81d115e6280c57881c909e207344828ae7065e2bac263928b107a20ac1a28ae511f63a54951434583a22bc426384f10672501455d83cf01725974a1683fc865f006c57381d115e6280c57881c925664cc43f2880f06860cbc5774343a6e613a49948ae8865f131c575432185f22bc49488ae6813b2bc4501806506422b4c04e8ae686430c845788a0303922b8c0328af30e8e) (q (ReplayFast.packedGroup 6 0xc743d7828a876b1e2c1308eec86ef213413e431d9136353a148c0030cce0c3c20d875325de0a444e68293004a1e2c0038e61022a044c35686af25ea17542c887c128c2258c4c585a90c7216ac18e86d12ac10dd6333830f003609f43008d72841f4bbc18786670eaa009424e820f0d5e0e3c14d88ca86e71b8c30541098c1604244bb42018af608021b4c01b1d7902b69ca858b01590d963208649097d0a0e001860f17e9094e00181cd12d5085e24b89d883f301040dc41ed848e485a0edc3170562154c37385a306ca1f5c3ec921d0f3a085c00081ee83b3000c27e41d780063a4c32641b392a6481a0d5c79503560efc1db8f62835744c41e28f6481d308e4713409980062eb2005c3f90495000e0fc878f0132000c129872906e61c841b4837501d250b4a2f8e6d0a8a14ac37b9481035606cc6c08e091dc634dc6508ef11bd63ba433d81ed00160b3c36d873d1812304436f8a80836706ac001942d0e421ca437b832f06ee2fea0d5c0e9035606cc0c64099813250b400140998132075c78280e91a8e0764001818107ea3bc20ecc00307d23aa20ebc09903b21e3c0eb814519d600cc77b87650506076c8eb42838f1e0dcc1bb8233048a08e469e94651b99076e0ec879b24ce1e3c00185c30dc20fd477141d7813207643c7825306ee159c0eb8eed003605441198997199a0a0c15485ed0cf2516a0ebc09901d2076c651803703ae32dc6d5879b24ce000c1b9837707ea33c4672818114d2334c6d78cb483b705241e482828133000c1fb8cfd1b261e3c6c3854904a6159c00181db1b1a07e46c086e107d235bc1c685a1086e35d4a3d8d570c1202643b541f987ea000a0ecc78f0a9a368207ac5590072475c3cf87f123e61e6c93387750f2e487476789bd0be9035661a84d08007000c76c4099848e09146af40038f1e02640ec80d519d6000c77b85510eca38dc119837306ee03d46c3808f04960f140498daf05061b9c74f8ee305a614441ad83d881ab076404c800304a607c41b9837701ea023c1258daf03f203f4220827b1cc203541e38ca91982334c21d852483f3000c04c81d901ea023c1bb8373049636bc119875d03f2523c12981f10e5e22bc00d82a9199a17b41e38ca919e20ed466941f980061a8c4ed41d9813208cc3c7800306e60ddca4480f5011e092c6d789cf028a0dcc73081d91c6e37dc6af8e211bae0ab40c083c31c620a0c28883d883b3051c1b98e61028a0a0c1e182830e421cbc359843b04a60dcc1ba94a11b0e3a7c7058ded2676221c16982cf0db2124c60740f581d207e204cc2330f1e000c12980990b1a03d401d80e91a2634f46848d431a8e092c15e85670c1208340ec949c813308cc3c7800306e60ddc66b8daf137e026477b8441878e33c204cc003013211044ca82bd1dfe0f1c67b44418006369c3cd899524ce110474f83c719a51106a6b8441078e39224dfc0030f1e273c0a283730f1e0dd4a0589bf2942361c77f8e370dc64cea4dfc9bf0005276e1e18282939f3bdc4dfc3c3028e0a0a3c7c3770f1d26f60e0926329aa48442fa887309b21cec6218785249d26ce30994628c6f1bcc37a8636825b15cc09649ad88d252624d0c3fd082a31da4c4d5d10ead1ee690e87b91311266618b8394931318245da48659d8216e439d88648d1b3c243468f2e930f010445a49838a7e1bf23acc0e90eb106062a9818092c703a43d7465383c6194a267c55124e11126267844886531264194495d8226371a29bc7290a6d253600d8fce8a0303a4280494b80b22d8a132c05904c902ee02180bb1223061c0748910801709140054295800e0a5214ec3750539250e9498c509273156c76d41fd86ea07f2499c141171d240648089da9263078c7ba491986e6326a486c55f13d122c636488b08a6f187453c439381d20e4a0c5c5370315241600d8a0091ff13ac37f48f982d64f92479c007039a294a473c04723fd1c5e0a48f288af31c5c5968af7069a294223dc47b08f215e41d848e59dea481244dca37113630a45d048e184924be206cd45101b122ee45d83d68b6b4a6470b85b4919f09141e844d1880e5382251c4a30cfd060603b8caf0302168412282d309a2024a45dc8070f423bea45bc03d2ba122d602a925a914b59f440347a987d6488a344c2ad01bd132635d84c91905138e9a08fab191623ca23fc4e308fd130601788c909c6526c26045e38bc61a22398c7530d5d16f64f093588a874ebcaee8594837b1c142a140e981d2333430081bd0e521c8404786f907ee16342de8145029231222dec37306ea39b4a0582cb135e27b2220ceff0dc63bda0dec4410b7a06f40a483f7189106f676c8731003606f412981f1064211041fb80fc8883051422045bd80360ddc2de86a10f5209ec12981f110e350b407e47a98b7a1a8422045bd8b7a21c43d4844090e33f943d4c37523ca094c0f8872f059222ba2dec7290e420ddc0a394610b7a1e623b2d4a11ded110676c85d1014e11022e8c01b00d9110600d8147199a1cbc09f8007007e00bc02b93e307f20a0c390872f0a2e1804a21957e86a73eec13e40eb9a6a1104075806c825704ac21f433f800e28fa19cc33f06a62f745ba833917a10d4e36c8871068e0d4c5e245c58492096c776432d945e4dc451040cb8196089409a83730222006c00381cd021a05841968f7529f2) (ReplayFast.packedGroup 6 0x301c7e0443d89f613dc27a8c7109ca31aa1d3c1a1009a03940fc8e59007259a475983a711750b1602680e503f21b8c1628e32874f0eec1e38e7f1dca180421e42c581ca0b14288862b09ea126c5ac42c58a2213e427a8b48834301340fc80e5034218cc1fa84fb1b0649843cb921507ae24e20d0c1f901ca153c02684fb07ea0fa46c185331d35013607281f90a9e13ec3708457089a01340048e5107d2013e6bb85331d21013622984570dc2153c27d8e5507d235f42998e96801307e407286e1098a153c0478009009a13ec1f4945f0a56518c6b585331ce10136722808907f9002637084c50a9e013c6b286e1048a00dc38a84fb032a068427c855d1cbe2edc6fe82bb24c24cec3cb879b0a3a14843fa926717fa0e9c2e08009009a2234162455d87822482027c3e9009d14ce1228d2a809f13ec27c946128be14a429592bd266a14cc6b88d8907ae34ac2b287ff046608fc3fb8d53074e223c0278d4c8a6713ec1228d2b1d42051c1e08cd483f303942998e6503f23b5c2ae83f51dd6113475f945f28c214ac77c946312a63a222aec1f91dae14cc732855d1d120fa4752807701ca13ec27b83d51006011c40b9205086214acb39455d8aba3be40fc8ed712a70f044a9455d8a66518473241f98a6639940fc8e89077a3be42ae897483f314cc732896b03f233ca4bac53328be39924b5c5331cca0f24a308ef88a6703942aa85331dae11541e183d31df23a941db8e891d6a0f14679453381ca15544b58e8912ea3afc23480891d4a0f4c22b92b11dd6529429984af02861d72044c469080e0ebc61180890a2a1b424bac0e50aaa113c1e984311d4a205c1f587ef04223baa4b5c3bb12a7051c679493987d23a6a03ccdc300f2392a42cc61710b24af423584ad076924ce72f83c1199124860a38cc89177051c673483988aa3b2a1e9d66524a63232072cf071b2a039445d8e6b07a60eec74643d387a6352427d892110723aaa490c0e5117639ac1e38f010ae20f1476f83d31a92091420383eb075a3bcc23483d108963b121e9c9210f2e4854b3383d29243039401985531242475a45dc8bb07ee3522498c4fb107322941eb40e599f203946a48037048a154c38784fb0336065438488391e025174735893107d63aac1eb8d2b100e48543bb87a10fd60fcc6d38dd9191924c6a2e8e6b01ca0ff475a8e8d028e0edc76f48bb87ea0fa477981811d5520e60728d49006e091427d88391de60fac45d8eaa907303946a48e3f09ee13d4373817509ba59f441c40e581ca0f4e1f68eaa81cb00f407284fb09ee13e42d083d30ffe1fdcae882871d1a012402a83a70ad636fa490c2431c7d14de391853705e5192e2cc8dcf000e5a0c2ad93cb2bee192a36fc499252e4f8c0ea87550dbe50223cac7330f29243682b904c810f021c3264445828e0bc219ec44517a62f1c19e8bf091d73e741e091968e63071cb1c459d800e06dc10d859c8cc3096405941d787b6075a19fc1cd067e060c368461182423de22cec51f037d04862ce83c3024116762ce83bf077a3df22cec59d22c9174e36883ae8a2f06ec330873088df1a3c465855b0d321844b4083b4866b0a4c19183351399069e537833b178d02665228b3f1642174c5a24087810e1d3c04c401989d61d449b588ff00320fdc46d9497002e1a7c9c487511c6a166c292826d275100661fb88db09d61d4437e86c701824e1c47f938911d6001c0e8824b23d6104c9028017003205bc9d48e4304b223d45bf846f034e145a237c51508dd242e2a9933723ad24062d7864e91eb4ebc2bf898291e328dc0e181c1142d23ae275855f0dfd23a620983b091b71084b1848c99682283459048bf97c62ba209cc73b1bb1000e001813881d7000c07544c18006130213cc00304f1150e0018542887b000c21e460f8006183a325c0030c95068e00181a28bd7000c2f541df8006077a458c00311d522be0018a6c813f000c04f488b800631b2139c00304e521be0018d0090b3000c5894471800611c242ac003183d2136001890a908f000c48047d7800624c20d6c00303591f16001890c8f7f000c74947af800624e23cac0031d8d16ae00185aa8f1f000c499476f8006270a237c00308dd1d960018bf48ebb000c4ea47358006262a09dc00302751cbe00189a88e53000c4e447278006267a390c00313a51bde00189748dbf000c490405d8006017236dc00311611b4600188c88d0f000c3434679800623d232dc00311e1194600188e88c83000c46d4639800622fa30bc0030c2d16be001888a8b2b000c4374591800621622c6c0030f89151600188548a77000c3df452580061dba27ec0030e690416001810489a3000c32d44bf80061c9a230c0030c7111060018594886f000c29d40fb800603ea1dac00308c106fe00181be86ef0f74911437580ae0a1a1b4c2c7240d0c76001860f0461041e08392d88523005c90d41fd85220c3c33383691c9a190c9778615000e1e2c72d849b268207f4776429186ea4bbc7308291061e199c00d88470f16199c00d800725920dda148d2ef05360a4432885270ab60ed421b831c887700fc9034437852204943c592ef061e199c00d827d26921d4ca21825f100a05360a68536863b000c1da855b0a52149c14880cb146a083c3c592ef061e199c00d800704fa1d4ca2188050ffa126c19385af2682)))) (q (q (ReplayFast.packedGroup 6 0x98c00483eb042e0f7c27a84fb18ba13dc63583e507c610e460a83d3029226d4637801b026e051c0a1842714560bf4af784b3096a1cd402e80d30f12099c3a7864c85fb17b427b84f509f631ac1f189b5042e013407c803907320024391846b0bf2530ca1c855b02622a7c015952d012222a417e8e41031d0f4e27d84f5136a002413193e318de17e4249855b1cf20f4c7684439842e0214314843902924f9221cc4fb09ea0f7c27b8c6b042e021468c84390afa12d431481411296151221cd64d1cf90f7e00483df07ba515a1efc407042e3adc1ee840707d6085c07c84f709ea10541ef8c91277613dc27a8c7d13ba0e6400486650bf2324c0a3855b0b165a34ac3421789ee13e427a8c2307ba32220d9c0070edd06a61a4934e826300242ad8ef9078e33ca095c2c70c2a06ca042c00907d6398416391e509ee13e427a812b2872021421880170262104c2038e7d191104c600484fb09ee13e427a83e718d631849e78497246d021600484fb09ee13e427a81a9081202141f38c6b18c2085c9e7412b80120fac16380ff03ca515c39c84b307ba0f9421c81a909a247740d4800923ca18549588131058e13ec27a924d0256126459a412b8256054c1d8872f0d3a173a21cc00923ca18549588131058e1ce40df8143028205ac09544318ade0da220ec69911963bf4292884e87a70ee407cc009285a03e2162c5eb08da0ed207cc2c51cb201347328d65195e1e7c41b80f91c310b16732804d07d6392c4988d64849f59943b883f2848f156c3be40f989ee13d40ba86e709b90136004804d285a346a033c6d90c99013600d804d00ce34841e286ef194903962b88d9f0011019e1db804c809f183407c9422809b34cc0728d33001201340d183c71a7d013636c804f19fe13dc27a803b1aa201343f780671a71013e6a28009073213dc27a804f049e156caef8d3f19fe091c696844b1a721444272814917f2345415b8d0e809f002427b84f90c0a184c30a8d2d1a16112c07c8d3908720fac40a804f1a4d093e1cc8009049e34fc34f81490889093e36c8d450aa2002427d84f709ea091c696844b1a720fac28884e50de6349c4ee8c6b0b761784343858b1925091ea3183b91a4103960a38ca4809f2004b33404d87d6349c0fc8d448013013c0268009048e351407283f507d234e4b318d26809f0134004824701ca33fc1278ca507ea34e4229804e849f0024123804d1a8a039401983e907ea349c69c85a10dc2242c1218d14848f0fdc026c00901ca0b140268d1b1cca359412387972ce1091e90a83ed0113599c725404d848e0b1402680e508ae113c41c8eeb1d66360c1278797242a0eecb338e7f01123a6a127c75b1c65091e02683d3058a00d412783ed048e3bac0fc8e9a848f03942aa839d0fde20d427b84f5048e136c3728e3a87a7013400480e51a36399420e8e58858b013400480e5058a346c7328e5907a61076b3183ed1c950f4e1628cc9009a39640728453028e3952162c04d01ca0b1422b88bb10710e9e029805112210b161d3804d07a63bac6c1803b03f20b121e9c3d3083a35f40a38caa883b039401d824719e6051c76b43d381ca0f4c6798d8f028a383c207c2bb16210f4e072966b048e0f0c418803b242a599c1db8d89195635c475a8d6a874f039402680091a72115c127803b19fd0b161f68e9a848f1554123424f81ca15540048d451a72091e2a0966a80f3020403f807883f3362cb33404f828e34ca026c00907f20fac6a28d270b42599c90a8857001233fc0048d4501ca59bc68a400981ca07e42a7804d001200e4b34839d07a61fbc41a966b009e3a441f58eb2809f013400480e503f2153c1e984f909ea013c1f582471d2e144463a8469028e39c41dd8cd4848f153c1e983c5076e335473881a1807e06e2027c0390a9e0e743f788352cd61fcc3d08d83049e38ca004c0e503f2013402781a107ea0fa474d966b106e21dc41a885b0dc2091ca3080091d4235c474b8245083a3cf2123c1a1009e01340fc80e5048e3a442188815106659ac1fa8e9a848f0fa40d0c04f1c9601340fc80e509f6068472c86e12cd620d442d8a691b86091c2bb84e107ba317a123d67f07ba59e20d0c3a7009f013407281f909f60f5c40188352cd6013c72c84fb09ee068426f841318b5068627b84f518fa139464286e31c31013e1fa84fb07ae200c41a966b102e10c47598d8309f60f5c40387a10eee00dc122926107e60aa40b888e6809b07e407284fb009a013c0d088391cb20fa46c182471d35068602781f901ca06841fa82c5074f0fac72542c589f616841eb921510ae07b470c424787ae201c3d0854f048a59b20d0c54f09f611540d083eb1d2e34ac3718e2c8343091c716404f81ca07e42a784fb03420b141d3804f07d6392c69582471c31013e16283a70a2203940fc854f007259a428e804f081e39d41dd814719b5013e27d83eb08d2013a28ec4f709f213d464784e5191110f627d84f9298d103e16283a7034204041f58511087a13dc27a81470292001c207811511721cd425794a5257a11a424d84150526301c6498c4b183a0bfc015440f828e144421e80e50a662164205840f0a3914ce28884f909ea14cc24d874d191d14ce27a853309ca3264600453389ee13d45fc8631192514760a484f709ea104439a85dd095e52945fc92bd0936) (ReplayFast.packedGroup 6 0xf1c6c4407b806601e40068009020226b403d403380fa002427c8033033637f40408e5108d226b436e843f1b464fcc6ee82cf160102060cd807d1bfa359404082b71c310206004819b009a010c72f80791aca13d4b1087971026013c6ee82c706d20744578407d80fa0524019407d80f200340a4807b878e3b4203cc00d00f201ec0a48ce080f701ec00680ab02a239e203cc00d00f238140a38cbc80f301e400680ab001201f46708ccf195603c467380810f3e1fc411d89b319b50206a6782b7198501f603c800d028e35f403e88070f42533c15b8e2c80fb003402683ed049d01ee1ba804c80f300cc0a3804d001209446644033801a002472a855f001a01340228e54801b0034026807b030e01f4013813f033601e46b28cc9100e00cc3d0804d1cca474415495e080fb01340c380430012006c09f81d50282001c040802f020250b403e4081801250b406a8061001201f407e861311564ac203dc00d01aa0134003807b0102060c36886e88103003400d8007009a010c240807b0a3e03540048393046603c40cd8d6500fa0fb404486132562515c08081671c96485473284c1005e215c2a99227075606a203ec04d0086002472880891006205c02783691bb901ee026800900f6020403e892d0a8a47949d9819507f601e472883d31bb9065627d84f709f213d425e8c610826322206ac0ab009a016e1fb8e44801b1204006805b03aa03540b3c04d008600240ea86132562001c080802f05fa0b2493b827900ae0ca206ac04d0012184c958807b00fa151202dc04d0012515c021805b086203540d28187027e5a2c02684f501e20fb499095a3078a330a078c3f90099016e02680070202010c055807b117200bcb3c805b08a20fe473f40d5809a002430992b10036001ca2b8043090202ac06a81af00fa059c257875901760aa4164823324ee015c6b58e7f08a2221a06ac0090c261514958400d832a0f0c24083c501aa06f4006803b009a0fb466a81f919e5017e02f80210086060c0c381ac801b001c02680430a0202ac02684fb09ee13e41f68d510fd648544098433001a03c41ea802f00ae39c20dec04d008602ac0048e7519b63ae402b96850a02156c0038789037906561e18d89032a0f146554195815635ac026804300ae53942808007027e10343b240d5809a111c22883f91d6502ae06a819b0156395404487ff0fee0652055c04d07da035405587f910020edc127ced72cce3a5a055c0d5077610f41db80aa81ab03540a3824e81ab0e241dd8347034603541cd843d0ff22004b33814719a90e6e0a38cb0871300241a3869f0ab6066c04487ff0fee10f496a8da2868f051c1a383b9077633b21a3c19b1265093e0cd8e65077633ca10bc69f1809022602683ed011239920d1c3ed0099066e1fb804c832b10f46d1804d077e046c66440f9858e55ca06ad4cd001102ae0268ce1023636c2042c69f05e1013604280f907320ff400480d507be02ac30992b1032a001c0cd834709ea01340d1968b07c6292a0d1d1e5058e4f9424d864c809b0f7c05580f90732002406a861325620654003819b068e13d4a31804d2d160b1c1b488cb007e3694acd404d87be02ac04280f907320ff40ca80090c264ac426280d5000e066c20a834709ea0f8c55a8ab12b46013407c80390e2a1c3c7118865049d066e08081a2832b0d1c06a808501f20e6427d84f518e20ff427a80d509f631741ef80090e1e066c0ca870909ce2a7c1f18dd9042e2f920d4c4f509f6317400486130c421c3c0cd81950e12058ca918a9f035230b21a3c3df010a03e41cc84e507f9068e0b188510ded02ae04280f907320ff41ef80850156035402680f900721c5438784fb09ea131427284e707c62a944768a9f156a2a2420a8ab10346093c1a38864834703e41cd800907be02140558e6107123a447528de3088e013c30685b71d2e20643c981a30b0a3a821f1c3df09ca131406a80090c421c3c0cd81950e1213d41f1817b0f0e22543758b5a87c7035427a8b1701aa0f7c27a84e506922d6a1efc0d509ee13d463e84fb18d613e4644800928ae188438a87130e121c1464983df09021054a718c9087bf035427a84f709f2322400494570e0a324c042804d246e47942498e971d5e379cb3283d3a426013a06ac00909f613dc27c81d508260354a2b8c610e0a12640938eb7252e19b448f94e11246193210bc2c72d150356004841303aa035430992b10932049c0698925186a193449194e109be209a06ac0850826137c05581d1280212ec1ef872309324a5a069c6650dbd0216069841301a60fac0428009042e0b241e980c126ea5a2c1ef83e32812035494a43e381a60f4c0609375010a5a2c1ef83eb104d0f7e00486210e1e13ec0cd81950e1213e462c8a9d18d206a461543d389f613dc2bb828b04962e5210bc0d307d6002427d84f905fa085c00d8827281228a462c8be118ce107c2498c6518720c0420c42fd83a2493210bd40909fd034e0698cdf09ee13d427d83df18d60f944da80f90732002400d8427042e0b243c4805701f9085e1ef801b084e034c27b84f509f631ac62e83eb042e0024387819b032a1c245f2826718e219342d38dd90936256c2338a9f096a1bda133c74f0a31034e06984f507be13ec27b8c6b07c6317410b80f907320f4c0a4801b028e03f421340d3842e)) (q (ReplayFast.packedGroup 6 0x11b413c910688f73d64002847b21fa0f1c2369121001a0bc223dc005008911b600283bb078e441cb15912088d7154c881437786ee109a0f0c76d1e41021e2b981e10f5e021a194c329049511a63d58524806710340194465849223844a6444584723902220c2bb0d1110f617685da88730aa445e4097812e2e42219c97929b910c613e821d04f5102e24d92aa87cb33a471342d38aa609141694035807200d401d8f0887c70f8c1408e4c87c7001c6b343df843209f21eacae718f22bc21e9c75126d50ee601c85510f3e1e6c3ba87f124ce17d443d84d910e50e6e023861506d20b1c2788a8287131ea4213434787d21042167c01b000e49dc94b8057248603720ffca5b17fd035e00f870280bf035c698400d80be00341a383f703fd017e02f83f70c020b3c1a386a30c210d1e08d85fd007a0034211833f00da39a219fc5c512990b3e0068423000e0b3c01e9243050e147c18ec05101750b3e1fb800d059e07fe0ff80fc859f0fdc1f6800d0c020c743a985611dda0cfc12d82ce867f108c4a683528653061c3ac431d8ea618041fb800d0ac20fb47768259059f27c4a22407383f62e0a006c601001a199c039830f288501ce00680b7014e001c29e80b9059e1a8c1b48072859f003433386010ea61ab4187800d84da0924300841f07da10541fb805f0ea600342b089f10d5a1aac24082f904c63562006c2490bfa180405c841f07da0fe41fb805f001a0c7419486a3059d0ca6311800706521d5c0639335149211946f84329862216d4468431d8bfa1d4c2d78601001a0fdc136841f07da105402f82050a4e098c380826d040a149c08d80b90846023c18e848112ee0cbc7bb8c271815016602c8dbc83ff108c08d81ff00dd0c760379443049227c218dc6ad12fa0b8e3338cc4859f0fdc0a380fc853b1d1439840d98e860362129c0210c81017e1718149053a0b8c16483f7082a5934167800d000e017c20a82e304a600848e842538ea6094ca0b83b106321aac00682c90b4d0c6624d83ae85c71054b2683f701fa5394a51849b05c50a7620a829c80bf02942d3805f0dd10c162fe83b485c7510c64e80fc859f1a84a7280fc853b1804554429985320f141e18f9e853345fc1e48f7e850b0c6c7cb427993a203f2129c7230cca17aa127cf1b1e12090c787423b80a21042112c305145907fe09b81430c72001c4b180bb00b21ba20fcc1d5125907962aa960a83bf01fc9fc41d38036280a0dec675035a29041a08b0c835b0d3429a41a9a4d223da0d1ca63170d066e013829904610046008805a832b409488f91231f92060488841898ab614942cb40839cc205849d881890abe149c30a81e501fe06540e6895d0222020c2ea825b09a219620cad1e50d964ec40c486490a5218540a082e305ca1ccc470825b12121bd41da85fd04f5062609886150226193a0b3c40b0759057e00d835282bb001c2d44023849a008c32e4131819604c4003863d0c861d340ae815f003604440b386f3076a19746ed4167839a001c3a686fd0a8623cc0c686c713de0334776415f82ba057c00386430e461cac348882f275e06240c2810d022209e471580f110a90576098815f000e190c12581cd021a04440ae8691105e4ebc111818504f105760af81cd0262092c0ae85ad0e9a4974003863d0c861914073813703be183c32983b508821bcc36393a903fe4e5c47a413182be001c05c8187030604c425f84b91dd904c6037869f0261057e0b380b902ce073400d8693026a057c13d8461063a092a0afc1350b5a0734349874d24ba001c31e86430cba0ed422086f30d8e47740c6814501ca057c0ff84ee82cf073434980070c7a190c3a6816708363bb42d48461076a11043799413019a03920b3c6a10263003420d40f1826a04cc09b806e81cb04d400e400980121d9a06ac0090f1902ae00487908113002444c40818c720a7203ec1cd0c1e074a03dc9691b6901e6088825280b73e0c55d81fd15820bec55e404da252409c15a90ba806711ec1d7400d8c86001c31e85a9001a1a4c35a875300662f6c32287270d9211843518e471dda013447a825f009f04d40a08758809b138ca2b884c8067190c21180070c7a16a400687270d46391c34987530c8a09b41878033007a5744a1f88f48067391ca04830f0ea6108c003826d0b521ad417c8007011e0114019833f2b3601345e686852b92395c1a08a40809b566c5e6848f15b60b9c50f80bd192d00ce36488f50406007c0108059017205bc0ec400d8c861d4c21180070c7a16a400683f7006609b437986cb0a7e191402680fd0316080c00a802101720462026c007007a5744143805511e900ce0069299028e001c00683f701fa00cc052818703060174374403392c64a62006c6430c7a1d4c00385a9076a0fe49d74009801203940194009815635ac05580330012003473c869f009a192c73f404d8156013401983f71c8a00ec0068e791d12002434f855b009e39d430981a32d06193c73886d905520c641218e1c809f02ac0068e79006601341fb8e4500121a7c2ad823b0fd6204c0278bbd1bc100ce055804d0066016c055803301123a12019c07b006601f427d80f1010203547728eb9089601e47508407165d01e602680790086112c01a806500120a140fc8def026239841b48225177903560198089878e01e2040c03300f2) (q (ReplayFast.packedGroup 6 0x2cac0648b5903a2293c0e1815516ba1d240bc80c916b2099c0e88a4f16560cec9c48b1a84cf05540648b5903a20caa0bcc383165605545ae874901922d64210841314263b0c59c4155887603261a18505019226ac5b08a4f16560cac19e826716a9032628283a7076e0d3c5678343081253240648219149e105c9dc815519ae05e2204c3a70f310d3e1a18a4f08a60d0c1a78a4e876f0d0c5278b4309aa2c6c1d38b5d0036284c98188490fce2cac19d932c874f0d0c5278b4309aa2cac2828408866b19bc19a434f91662caa1a1c3a716ba2cac1a78343076d0e9e1a78434845f097411786c707690d3e1d38b611656044c57a834f26e2134c5a143b796c214145a184d3083a10ba1d3c505213e2cac1d3801b2b8a0edc13d43a7a7fa2cac58d83a72b890d0e282801b04fa0d0c5aa8b2b0812131c5a1434380360d0c13e445389aa2d0a21dc41f16b110be20f8b4316b2134c9b8441d88122d841a7835515ea044c527440996b21d2c2118a13039239cc286883d108649f48fd841516724efc04783b7149e0d441a6833b159e2bd458d86cb070e19245de824b1112083446b8ade876f020c58d83a782260cdc57a433d82b21d2c2118a1306aa36da133cb5904ce37045b0426789ca099a195cb61149e0cac00d8b5d16560d545098be308262ce2195ca4f16562d845ac89ab1b81020ea01842301060e1a127c24f0d1a09141208f7083bf00f40ef83a7005d0b46466955684774b4433589ca83134e4c125415782ae36da099c0c70432092a076c2630f0103360c4860101da03343aa84270d4e1a64352874d0e3606ec921806d28ba001c339803f027e04cc268823b24b622e413b83eb00aa4934168878b02c21e54109833d192a10bc1db41898c0203b40668755084e1a9c34c86a50e9a1c7438c871b0e6e06ec921806d28ba001c032813f09a21e24089823b04ee055402a83eb07ba0b44524816f03125834286883f108649e48fd832b146225ec06d8403017a2b6a195d3711a0a2a3a0c4ca2f154a31044948db6819b18040dd80ed00da102420e86472c5655dc0038e0111a219140c4868f248604fc268878906560334a2a432b928a0cac36b84b128120dda20ec0ed08120c440a3924300da001caa489e5100a4ae409f84d106220b2c0d888b104d25152204c0ed000e10240ea924300da10740d884d0883b0754328940888131804076842703763804921806d28ba001c21d855b031211bc20e95770d9604c436d83fd02de102429d443b88a618040768427028e06ec0a2823b2a92279435783dd0502201464a84cd0875114e0768601028e06ec036945d028a08ec43183eb05a110ee109893c885f43d480f90b1045623ba11dc145007e496c0a3842f1f6e08ea01ac6630b1e39ea018c0351a4a3c940188fa884f304c408c404d800e09e4213404980920132201d3fb04323cfa1fdc15727d10e6e8ab9039045309147eb407f8aa61cf2017c007257e01fc0c1818712d200bc114825b01f504ae1cd812a87c3385c31143b98b5e2a0a1a2c39f008251741dc83f70036051c0a289850d620f8408c82cb07ea1bfc13f813f0b22293c5098b4316c207041a284d90bca2b3c4aa8b1a868b02441a2893687c3043c07f8b6487730e7c02092050a56517492d8051028a051c089895d130a1ac45b24345876e0e7c1a28fdc876f051c7ea945d1fa200fc0dc83b71fa50d1e12c828a868b3f641e18fd1068a3f1431084810d6225b45a1434588a60fd47eb4317a6021ac204bc097092a100a167ce9d059e3ac483642cf84863d4a11dc05704750a9e00d8765084e0f84208428380da001c4c495d104f322e41a34277824e0b3c23e4009817e209400442558ae253fa0f1c637186902ae05587b304a90656b06852d1529012617c844128d900ce08e95ae800b1c6c391872b281a1902000c2791eb200fc0008279116a3d62000c00104f23d6481291231236365c0ca90fd000a09bc2f686030f36499c26791111cc60fac203805707da447c3978fc907a2479c1dc84b318ee423a002c2791eb203b40008277049a41dc48d91210ace4094891855300da490c01f813324b606dc02480bb1f922a2c6ff40018002078c88f400184f23d64002945d224200cc8768249211e448c81282330dce23dc42b885f243a1e84141800107460c5418b90b91cc207ac1464283a04a00cc124908f224623dc42f87a104f23d642a990ed046607bc15482b1217202e421d41e3800a0fec019400584f23d6401980e3000a22dc08d82871cc601443009577064100ce153824b03c609e47ac834500ae11ec09f81330c1e0a0c06e803288f709e401f8f58868b065473142a7849643b40f19025046609e47ac800501da1804a2e806d2486214c0dd8e011e32166cabb962b21fa211413d821904b60a9c85c82b1110e4aac4f583450a7604cc42a8fa3086d11b603688fc84f3019413c419587ea0fa41fb819484f311b489184af092e17b489091250a9209e47ac83e9222211ec7e4803100de08cc938885d0eea0fcc87683f502ea447a257d42d04f1125e8919121224a15243588279003611ec7e483e9222201bc11983f5223e1b8469583ff084e006452a446d84f2006c23d8fc900de08cc00283f507d2447c88891230c02166c2cb8663285a4494a1b854f0dc2109c1ff8d2a84f301bc7ac90fd0776) (ReplayFast.packedGroup 6 0x2ca41b59409003628440e08025160e047c26f841316a6002459b40d7893a034c5a58b4101ae121400040d7a8121314594849d03aa2d041888af301ae247c5af40d7869a1cfca8b86330fc21f943ef84730f861e1c43a82c102fe235435c8dd481a7048c0ea84991652054c5af80d70e0a1994214827705f21dfc0698b5281af048c594849903aa049c00380c904ca0be4180950d15e608bc149867101e648dc06b8115124e0412132c01b14220704594815316be2d0426c862b06aa0e0438584931a95054e0a9812396ae09940918af316820a0e26a8b29069a4b0a132cb57091e2d02091c26516be2d5c5a08283092203241888122850709945af8b2916822d5c26a801b1422070497688490fce0a0c09182a12a1a250a150c26516be2d5c5948b4125d22b3419a829ba5d62c62141cb2916ae2d0426a92ed10921f9c00d8a1103820be4188894284cb2d5c5a084d51b822ca211bc219064508be24c93e484474b0c1ae421f8a720a6c11841fd8b62118a0fdc01d003611b20dfc0a1287d022635e90bf25a2195413f95b3011104160df81050ebd014e143924300a60c720fcc60101e1075e21781cd8d6203220dbc553239906be49782a0831b0aa4799418595363ed20bec0ff003a0462004c39102b200220b0c17d08e1054e24c813583aa247a091c74d0c8a243a088c9f51472291c51e8405148504368f78fbf03f103b60768acb098a2b049b884e50865042e1f5968881db2b142798acb098a2b049b88ac1146e0d3419d8abb157e1b2cb0f80c9092231e417c961d1dda34bc12c93528187105456140b3954e28f41aa8afa813b18e412540838036050409a839280c710a4382406183a22c9a02ec415163d0076030805d003a018c05c80c30106044c0e881cd000e09b41db809d0166478c298853902a608144e5887880c3018c030801d021a044408981d1039a006c0038bd504f6098412c832902460a9a02ec05d026a0074031810d0222044c00d8bd50d2e0ca202ec135003a018c05c80c3021a044408981cd00ba481429385290baa1984194405d826a007403180b90186044c0e6800707fa03b402e87a303b103b60d8816313420ca204ec7830039018e00e8783021a073400e811101da16740b1810b1c86060c061801b03a2086c12e826d000e20ec0d7821d036e020c089942d07fa3b349828063028e0514078847900fa1e04000809d133a0adc141410b81da00740e88111021a030c0e6859d02c609b4003883b035e06dc04181130dfe042c00d816105f205243c78427240a0eac29589cb0f02197c72b416180fa502c26689af1ced042e0e6810d003a0444076859d0186006c0e8821b0306058c003883b035e08740db808302260ff49828063028a01f4a0592b7013903c6066859a81db007412481cd018602cc00d8431031a058c2948111240a2682061c18502260434a34801d02220734003824b0b3a030c02e87210dd2049430740c380360074089810d28d207340c281110496167413d808303a2001c06185d9044616c437486d101e203b439393ce81db14e44e584c5021603b437d957e8217052417c865f07a903c600d8007021a04440c281cd003a044ca34824b0186088c28f81bf1172134404185391396167413d84c503a222b496880fd090216b4541940b01e1030e00d801d02260434a3481cd030a0444125859d04f6131404181d1000e47ac32881d9125a1bdc39a80fd0b5a50b4a0580c301e326bc34a40c3a816255c35885170f81020e00d8007021a04440b080f103b222e400e80830172099412540838196044c00d81d704f6020c32680f10626001c086811102c2076445c8135028a05240e6810b0ba6515418180c282174f943eb810a81e303c40ebc01d02c204340888113039a06dcadc889f125a1b3c2ed40f1803a1e0c00d827b003a05849ec810d039a001c232821f031a1ba4268805d01cb0fd407e401d821a0444078801d127623ea03ed3ed217d007607881cd021a044400e893b037d013e0fd90be803b058c0c2801d009e044c0e8833900fa016c71e90ee80fb058c0c18185003a013c0788113021a04440e8828b00fa14e41ed8439099a0e6a00ec04f01e2044c0868111039a006c0038eed04fa06dc00e85df01061d3c0df875910aa007c92b8d11275e14dc117828b0d7d013e0788113021a04440e6801b000e3bb40db80e5009e1ccc42a81d7046e0d4a0ebc10d02223bb40db80f103ae04c425241d781e2073408681111dda06dc399811303fa4f9c0ec816310aa013c00d827d0bbe09340e8833903ae10f42b4828b1c7a455c7eb872d207221ac84a443d822603c40e6810d02223bb40db873300362154027835386a60434088807d25420ff4294920485eb11d41f3423b84760bd221dc8eb239110d64bb952d056e00aa03cc40707f901869a08127021a044400380612c9a22e403c442fa25e26dc0004421869a0d2c51b4335866a27321fdc34107f510763698592882f186421e40e98aa603a20b3c57502cd035e00a80d685df06c417740eb8c2e03aa0eec1dd0e3d1026190827c876f051437643a782da130a1c1cbf303d50d3e00385a486871104631433d800e1e22195c74d0a5d028609280a084e709cc9e540c38186347218cc2a919290a16142899a85df06944574267851e0bba0bcc3190c4505569a080fc8193))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c68840458042180400683130e9e105404180450a4e5774688841f0d96108c04083b104a602ba040c611093e04f40a786fb096e0202022c021001a1d3caee890080430b243248045000e19140418eed016e029c68893af0d9214fc3008415083e02d407e964d0402080c01081870c2102d61ba811b1cf5029604180b91dd9020e136808304da177c1fb841f001a1054211831701fa593412f8183014a02d417980ba83070c5c03780fd08462a8474c81830e461b240c3ce432bdd060e3a783b5198e1ca2012c025219e43341e08f44827337d4464406b80d65852007c00f206e0d14791804726020f24017400f801e0fdc7d3400fa8c200bc1a28f2307d20fd481e90332072151c2d0945f285a14ac81f86e1078240c4a3190350f6e11343038803001e21842c3863481ef06047b340e38072154403b965907e603dc93894d70d7607040ac813881bb1544403885f058100be071915b01ba0fdc89c903b005e31cc0c183f922aa0f444c09149136625da0c1c3f722723dbc1e2914e81c7051c1a2803f03721d5a029c0e300a505ee4c281cc81bb3f6481d915b059e05ec0c1909701160fa489c88cf030e03740a3875681bb001c1f5805701ba45220c3c9772b360fac8aa9149136626020c1c0f507d244e20bdccaf0f36499c3cf87750f2e48542a98037228a060403b85a101ee0fcc1eb92710b8659640e081590b9a05ec3c2920a805f09240ef801b07ee4afc017818703061b444bb402f808600ba0d4c1a910f509ee503827a812f00fc18c86010846025c0a395d1126e0b3c1e183bd05a230ec8b34097868a0c643008233083e00740a3942d07ea24dc35886ff012d0c6611983178846014a186c23304560cfc1994303993a1054a21849b29450bce003851e84fb2b043e68aca84f728249b88a0e8387070c28541b58d7a06d2055c3710155086e02a833c83cf0b1c324827a82333decac283c72749033e13781e7051a00dc7f1404d8a9a0e92024c0490282050c1794049a8c201240a4942d1bf60c44079801d009a4bbc1fa940900361e6413e8889084e033c1f480d1043612ec07dc1d901f605ba067c303084d012602683f52812006c003842707d20074a1682f30936517ca30852b12fa0caca988a4900920c3449580cf0f120462186c01d008e29842c642f3a85a011c18b411995de28ec5788aed15d64c5c57b404d82320074023920728c2517c77a849b01fe14ac205836912fa554c29383f52812006c1f48427009a12ec9a0875d0f160bca08cc0ff003a011c188811886070fa44dc42f3ac2e26e20dbc557036d0bc60138017123a086c13e42df87f24cd216ed57f093e0002160c01b07ae57e493842a7848a0f62152c58b019104ae023812a83bf038c0ef42a1808e05f214dc24b003e4e4a141c55303dd087e10f89bb054909ee1798a23061a4ebc72e42358c12527c11a938c84e708ac34082ce846b08d43dc426983020b7a117c06d0b22490c0b7412d864e092a043c0870036156c021860110a604b492d85fb04fa0144190412d8ab618044298087025a165a058c0b107f25022096c21704d63efc00d856d064201ba043c6010ab658ac117812d03f20074a16826b042e156c2fd82f11e7610dc04386cb037a10b2096c1f9285a001c13582170ab601bc2fd82f10d321a3c134857310a627141368e61025908be0f881f9045e09a610b826b0c020d643c591e50d323efc8f7801b0ab601bc2fd8597037609ec44f8469003609a41bb940903aa09cc07d81150b3908be10b826b03f20074a1691ef03e208bc3c5864523ca4abc0de81aa845f09ac0fc942d045d09ae35086010bfd09962fb87bb16d1095637a864c848f4ebc230422f8ab60bc2042c085285a08ba042d42d0ab60212117c2470fd1083e2ac846a816302c4213419b833614a41079347003e180411887bc80170964005420f84b2092c1fc86fe833715cc365852918f60e1c2cd417f828603ea016c26b0059056e00387b1086d054e0cd88d8826b09fc9778c1882471224a13410b80362882082ca7514de131c53940f3803a239a041c01d0105035e3ab94e12b35034e42384b3196500b600e897f0dfe1b2c2759549090213140dd83f9071209541258259005a28cc18c81bd0d2903161ef8faa804b009467a8f4a804b0eec1e390d480270fb420840098012007452640099682034c5a580090192121c0098b19018a00945ab40c580262c640698b4b0012032432b8b41090e05c499380c5243e2d4a062c00901922ca40098b19003628445a080c116be13640ad82dd112d004e0698b4b0012032432b8b41090e006c50881c100262bcc3188b29069a0c046a5401381a62d2c5a080c516be004c5ab931716a6042c4634013818a2d7c0698b4b0012032432b8b41090e0754594888106aa0be4a86861b024a27341338b530e4615ec0b68012818b006c13e80c516ae1d4459486cb01a62d2c00480c90cae2d04243801b1422070419a950d1782188437c40c596522d040698b4b00120324243850509aa4ba456683352a1a0312012d2eb165100265a080d3169600245ab848316520a6c0128af3003628440e08b4101a62d2c0048b57090613542848841104a18ec583839111a62d4c21483a6804b2d040698b4b00122d5c24182828013127459480d7026a002410795088013034c5a58b41090a) (ReplayFast.packedGroup 6 0x3a9a085c63d0c860574004802315b60414098810b02aa237c4718a8f038e06b43a4834b026a4e245524135823a1432085c63d0c86008c0ae800915b619140828131069a0d5c4d182e7134a042c9c48135167d041605d863d0c861914098874d14de2f4c082835106762dbc5e381c30dfa13149c481a6838720141da89190442094a0d3cbed12ce25940e6802302ba2b6c0048135823a09d2082c64517a6073405d874d020a2fb4b0d92b2820b107c322841307b102ee32286f301760414a048bec820b191405d8bd3026229bc3658bc706761b245f581cd09964aca05dc6cb0c8a04c405d81ad05cd02ee098810501ee02ec3e587dd0fa61e1c36486cb1cc24bbc09a932d06fa0bec60c4135988230fcae68a8e820b1bcca0440bb8d921b2c3798645026202eca04813481771b2436586b70c8a04c40d381050175069e1738c21187e069c9128773181904d663e8c31179a4fac09a9224835b0cdc1a68a84834f0fec9f58aa2820b1b2c322830f05f21bcca0486c9026218840828c1917da31f46188bcd0f9d041613586cb034e041401783c9028a00ea05dc7230e9a02ec24081a784ae21243f3864502621d2cae281ad038504163228131020a123c0d3410582620cdc1a6848f1509018e09895c5035a041432295c5026206b40318a71039629ac6948a730e9a1b2427286fc820b191424795c50262018c5388257107a20ac97581050d6e1b242248bca820b04c4322848f2b8a018c53886210e9a1bf497584d504ae210440f845b085613945e54063891e572417c95c50c7a190c322813103961d343328063076a171c0ae8a772bb6160424d8d2280c7123c12b883d1056191409885050d6e1b241d28a6b020a29cc0319558874b4bac5e5806326a1070e53781c3178d07fe39281fe869325bc1d241b5869206d213cc64504f1095634d8254871f1b2c444408584d602121afc2491e2903e6a04849d061e04341c780cd25de1d5433380f90d5d04ce0998a3480670d7c01943e581fe227211fc23f07c908e60a491d483ff1c8c0ff40f5847203d20f0c9e703c1036624a80d8847b145c6e741db847a076a1f0c0c915f6066c7c98b2c87bf18041fa875702a225da182c6030609065625483a11e7103de15d960d01ee06521edc02716e10f6600481cd17be2f8c5e943d587c20b021dbc58b26250ec696595ae875726c45d489d6874f2f5c7a491c90cfa46ea1d2c00f205d0e76011879887371d3437e42f191ba2bc207bc1c701ed006e00d86968273006c09c427b803609ea117c01b05e1087e00d822e800f001c10f40c580360312088c01b02210e4e00d8bd486cb001c1b24391803648ba0cac01b03290e2600d838886ef006c1bb40a3800e028a1c0c01b11e10dc600d88c886d7001c2de432d80360cb21b4c00708fd0d66003854286a7006c204433f800e144a094c01b02510ce600d89b88667006c74c43298036306a190c01b14090c7600d8c0a8633006c4fb43178036490a179c007134d0b8e003898e8583001c46842bb803614b2129c007105d094600387d08447006c2c84211800e1ed2100c0070bc1079600384d083bf006c21341cd8036286a0d4c01b1439068600d89f48337006c50441878036285a0c1c01b1415060600d8a2682ab006c4fd414f8036283a0a5c01b142903de00d89fc81d72ccc5218b3b21862c7a06ec32f163a088a05dc0870d6502be043819a80cf0d143ab403b9ee2019c7b183e91ece00ec78780af1eda060479140af80ce0fd47b140679e4600ec127839900763c3c057802f01761e7c3d087f112ee566c0338f6d07d614447b880dd1ecd019e01d8f0f042227fc0a5403b9e463dc40a782491e6e0fe47b683f71ec605547b980af007611442258f6b1ed204044d680ea80773c8c7b8814f04923cdc1fc8f6d07ee3d8c0aa8f73007608cc07b888700ce06a20aac03b0dc2115c0d440678552019a0a7c0af07ee566c00e896282973dcc4d98f6881ef03dc0a4800d015e00bc7b583c300923d8a09ec3f72b3503de057802f1e9e03dc7b983f71ec63c8c15d803b29a21e7c3f883f903ca3db207bcf2301ee02bc07583f907ee3db47b1959b07a226cc2258f6881ef0034119841a815f3c8c07b80af1ec503de60286011e4600ec2ac80871ee604f40a586a91e9e0aeca6787970f3e1e6c90a87f124ce3dc412780f6829704f40438f731ed611547878f23119e3dc209ec0871ee63c8c01d8c050c0219cc09e8f6b08aa052c7a781bb083608cc1f88f43110e0aa45df414b9ed61154207413d810e3dcc6028f230d520fe47a78f6d0576341a07bc0f70a420e7431385c281ef006c23b8f6d0a220fe42138f0f07fe0fac1eb8f6681d73d941fb840081771534a18822d1e1d02d6a16959a815f0fdc1fa83e91e1e3dc407b8f6c814b1d4c0379443253209b417140838606055203ec07d2682068407e407d883e55fc24f89e280db10540b54059a49a062c103404586020322010c3f90dfe0084211805900da0114040811b248600f4003851f00fa0a1c0288375001a02a420f842300da1d3caee8d11275e1b2407582dd030e3ada02cc0450042029404184231a22091c3658087082a094407e964d00b202bc05b861102861632057c00715423a64101820716e2149c4f94045815e0fdc02240af814a1d3c211803d0296020428c822e8103)) (q (ReplayFast.packedGroup 6 0x6c01e81b9028e0e647314039803600e420f805301e100e600d81f90036046c143837500a218040ef859b07da004c3c5835f067100de00d8039006e07e402f85ed2042083c881891b046600f40dc90f7071609b49a59075010e09242b59105211a43a42d181dd1b2208d430390b302d243ea02fd021041e440c48d823301c603c2029c3f9127d00de01c801b00ee00dc0298fc6806f01dc01c910300be40840f9808f006e01c47c4908d00ea3e24042407180e200e488190f90b4201dc02f902103e641d411682d3120a37543cb81c10bda480c90a84e907ae0934a208762810b440c84685a320423f1c01b805f03e613a42f6823f01d2111442b921d253a0d048744075849a21ac2d18075049a085490e88570f5a1dd404d887306b643a2038c03907da3f1c87483eb21fe05d40384077803600e481081f300be440c04280e31f8e03d40a383eb000243a40b980391f8e43e403b91030b42017c81081f3045a024c3668dd50f2e1cec90a83d7017e1de493740f5a04207cc02f910301c63f1c87f817521d1038e124908d21d20fb41fc90f921fe1b9c2518999072a19fc87d90b3062a1284080946f0c3e038ca908442810b00e400d80851f8e0fe48748249211a440c02f902103e6440487f81db2166038c83a856707da43a488190ff0dce408487c838d244e0e54956885f062a181473087a1031a0a32071c03d00aa029c4b440858072021487f90e900e300e488186e7204200dc02f81f3220208b4a89879f0f3a1e6c3ba87d924ce026c4a480710bde4cbc1b383631b220ac418a8e6121650216881902107d60b4c87c405fa042440c12190e88073006c0a3801b00725174a1686b100020fd41fb83e90192141c1d58269074d00e600d8147003650b4a2e81d680373d7c790801b1ea23b4c02f8f0d006e00e401d812b07ea0fa47a08f5b1eaa0ac4a4a403980363d440238f6128c200e401d8f5d00be3c347698ebb0f36499c00d8f510aa61b8c1f492271ea9017e00d83f71ea100e6154817d03c1006e7af8f210076090c1e8801b1eb60e6422b845108963d840008f57010a26cc015401b87f200e41f58f5500363d8422a80011e1a3c8402f8cae80730fe400d8f611e1a47cc3f683eb24ce3d542d081ed0075006e1cc862107f23c8400d803880bf1e6c933879f0eea1e5c90a8bb91e1a3c840718511054d00e61cc8f0d1e4203f47b08085195e3d740048797054a00ac1e19215007200040ef85112811016602f80c880730ffc20383d71ea9006e7a88f0d007217b402c8581003603d479a4059914a00ac66f964d27863d5201ccf0d17723d4479080591e6a00e4b3b803b0262497c08f413190be1e84291811f8fd200ac10b8f6080b300e42a8807524c608fc222885702e20aa490e94d507464934126831500b2080a085c2b30075041ea04875529f205846cd4025855a0092082c0570d6103ee0f386fe81cf12649b540bb805a2bd2025c24505323e547818b4c802307ec926864d0b9e012c94a9325285a0ecc07e80bb01fa00841038259002200aa025c04b10e202ee92685cf1629012e037942d01fa050c926864d0b9e012c10385df04b2097c35a841725b1012e326801d0042173c240804b028e4934a1680fd17020d1c10340ab8e221172035c0570655018e0ef83e9244500b602b806300d60f8c361841b005a1e62035c31100c7015c031806b02920f8a035c05712fe018c20d879900d605244be406b80ae1aa4016406380ae1bfc3a688a7072e25fc36386c5003a37ec19f87990712493495e87052891015e04380e700ae1914098874d00c60504187841b2bba1bf408286cb0d921e64117806b01a203ea035c6450262018c073805702821a4c20d830f020a57743a686fd0d92152c382864306b215fc92683ae80c7015c3a686fd0156191409880572812039c02480bb0d961b2494c8481037a2a5caf8806b00c6292a082d24d0406231412f888a81cf015c3a686fd082a0084073864328bd039e4a78017004e09e2055c147010e051405540d59342092a055c64500ae18f432193af01cd015e31e86430e9a1bcc05580d502ba056c1da87270d0e1994082834500ad041605280e481ab1bcc06a8251086e0fd43a683b50cca02ac3438057834e1d5c02b959a81ab13ac0ef40ab8c7a190c055815d073902ae32286f30e9a0ed433280ab02621a1c402872707ca03541988a71098a02ec2758bcd090604142728822820b018c05d40ab8c861bcc3a683b50cca1a1c39388050176191409880ab08420cdc1a681c3150e29ec17d81068157191437987270d0e04c405d874d100a190c05581c3076a198c31e81650cca26341fa92b1020a041e000848309d62f32082c2b70556405c8088447202903560d281b10ca247ba055c6430de61d341da82530cca1a1c3938805017618f432281310096041c10685b3044e5a2405583571522035495781fb23dd03561518333126e120c274841f152902ae51b8b6706de061c1c08b7717122e2c05e811f02b20354055882d109502ee321864502621d3405d81050216055409a8a8f05ce0d5c0e181a282ab055405d874d02160ed43228687086e04c4332924d07ea069e2f5875682ab02ec1cd4135835a070c210410b81761d34b0d863d0c86008c0ae800915b608042e3810b072e2cfc9b8832d05b62044a5c8c370782) (q (ReplayFast.packedGroup 6 0xc5c2e8923907cd020e27e86ff083e003415c818d064e1ff4125828b1c79010637f84152c9a1804020807fa3aa01ae0a2871680831054006805907fa01044608f26808300340204031801a17b4018860b12ee0144a968993023210942914059883e10544c3964d0c0200742bc8cd11da9014e5248130808309b46fc824a806f18040078313083e003401b80a904560324029804d04fa092c020805900d3019401c405981fa00741fa80810379014e00780c9083e09b413e404d8e9e003466282031dda1b2c14d4037806e003c18980a904660034125826d009a010620a800d0bda43cc7e2901f010a3754875859f07d6022c17a8df8806f003c189841f001a032401b80a904e609f201bc00f0626107c006801d146a02a41158b80806b0164ac8400f805a0104300803507ea00dc339841f003a15e4197800e809b00742bc4041805a18041888035009a01040a388e4809b107c20a86010bfa0404188801d01ee00d41fa83e9006e1d4c339832f14c2014c136800f163a013431d841d076a199433185951eee0b04284843b10821b8c4128b3b169e4d7c585400f801a17b4007802f00fe3f5a029c00d08662e04114800e809b0034219812d163900d6300804d005a03ac0268311006a1804029826d009a17f420a8753083e03f4b2680a506361a1c089832f023213cc36a82be806b014c136804d0bfa1d4c0068317006a50fc402863b031100d6300804d06220c0c1318e4f1c06107c20a806501d20074029826d04660aa401b85ed006a1e2c1718d590b3e04442df92670f8d014e0268601083e014c00e8311012e038c01684331701014e02683110c023bb4126804d055200dc20a800d01fa59347c489c7031e21aca96404d8c02107c006804d00d63bb4041806900a603f412c818500a2016a034c069010701ac0268601003a01dc04181510ead020e026841f00d6007403b8601012e2e0402d8e2e80d718042fe841504da01ac18b81290106024c04781470209024e3a9866701422014092814d2885023e035801d0af218041368415009a50fc01a814701ad020e1368415009a098c20f82f9061e0b52035c0690c0209b40268037082a00342f6824b00d60834a96843501262ba44068ad280d70134300897680d300b402680370c02107c17c8611024225dc35183731749013620a8601009a528c041801d005a15e40a4959a809b180424d96751dc2015c00e8579028a02d201bc04d0ba2007401b88fc809b180420a804d00d203f4b26899280d3013430085fd07ea01ac0298037082a1d4c20f801d0af22acc76a83b9011e35cc3338213065e472a029c4810d620294438404d809a0be4016841f0bfa2e9401b8e57082a1d4c00e830f01ee15e41948053164e2c7c5208afb09921c1c9838b2516461a1433287fc80a7107c17c802d003a0ca41878ba5082a572439f837f166a2c1452587e10fca02fc4618825101e3ed49af826d16922b745d88262809b180414c942d0902180420f96750f0100de1888053006e1804026806920da3cbc1e0905480d318043a984152c9a245407e811726fd013620f802d00a600dc20a80692c9a013407e40698c0200b4029803713260fd420f832f00d23cba029c0370c02107c00e8311060600b4a7e804d865e0fd483440378552180420a841f009a019400e83110606025c0718263005a03a4067879d0f9204440298036819f00340f480cf073e06da088c4150ce6107c1838309059a0444ae28b8104da3dda088c41506aa10cc136811081d32e945598b5b165a052c59d837b26dd01363008415083e003402680e905f2038c0168ab316b62cb40a58b3b06f60de428785e7107a090493e8ad104da092c9ea8ae081d300b420f81011749013620a86010db2040402682a905f203a420f849b003a0cbc08d83f516fe471c7cd83c12329046e041899281d3180420a867301d1040630080eb8622038e240841f1dc21e02026c00d2a3a0aa430084150ce617b407180e90d46006c8959505078201349bf910d0ac654ca074c00d2a3a17b47d691c12c9a01342b3908681c7180420a87530622023e48a801b22560f048864071890255fc06493e5092a35ea02cc0e900e2464a028c00d14bd00f6006824a8043003408f88a8801b04040108151083e046c6d4810100ca00840a880510902107c006808f06420164b084021803a040401e800d082a107c010808f072204ac064831d163a15e4071941528f20c8c6bd80eb092a179a095c101001a30141ba80668203180420f814107ee04ac00e813506220be4064959b01c71054010808f063a2c7407180eb017e03640804141882a04ac00e813506220be4010808f09020504064831d163a505407180eb0bce02fc080c101164d05061fc83f7152e0074010832e826b00841fb801d07f2107c2bc832f152d04ae00e812b12c601ba095c3f7025504c62bc8e76825703f44e88601049208cc2f6818f132654b421a95a8823f05b41f589a08203023c010800d053a2f3c39840f58b5e5a3a078c24f079224da074c3c9077a3e12071c3ed05bd026e00b937e810b16842a992712b6a021442f40938b42154c12192712b6a1da442f82b7010b1e84137803680ef00b451a4075895a0c12038cf99077e46ea02fc41b29921e6201cc01b006e00e41cc803f028e06e47314053932244aa028c039006e) (ReplayFast.packedGroup 6 0xd6018801f0022003c20f823304da361484f9611003a311c26a80350f4a08141018b7b023100d6008800f06420074623841f2c22135420a8021184e03240e48509107a202400182a90bda03f41cc83e9006a469c82c93df270a1d8201ac74309aa010401a906680831d0c26a85ed12b2471c01ac67b103900c600f8011001e107c032801d006209b407b8d85213e5844623832109aa14240648843082a1d0c8fd936f15b2036a018c021012e007c008800f2c39007e01080690042007c0378481061a107c7da401f8042107c00782dd002200341368069003e00c4025824a803f17f43018415004200341fe80fd19be0814101812f198a149c2988015003e034c1b440318bfa180c0108069001e107c00e80c9065e427c7408ba50c56250489480f521fd0046010841f0062003c6d4804113a200d4008806905ba0b5c338801d060a1b241978f46808300d420f8031001e0074010801105ba19c46d4800d1f12016c16b8305153601a47a386c9113500d6010801100da008420f800f00820b72018c0110042003c20f82dd082a23e2008c00f083e00d424f8031001e008420a816b083e00d4008809700a2049400182930ba21b64154957f00ce261c1cf8267258e2362033c00d0bda26741688dbb13c5014636c802100060aa4007841f001a17b41fa849f00fa26746dd82d0802300d4007841f082a00840b580110062049401080fb000500d60188415004205ac33883050d920b5a018c01d006a0494010809700ca000c20a805104ce019c0184051806a0c5c10d8002806b016c01a8051001e107c008c3f50021014601a802100da0084020c67105ae01d473e4035804200d403280970062000c01a802104da02841478041130e10540334041806a09b4001802101420a3c0068e8f07f900d6010841f0082292402880352a42274416b4035801e107c01a805b804201b201ac49f006901460108003001e107c028828f2a7e4b44ae993591f120c7a028c02100de107c006805b082a05ac7c68f891b510106010800f083e10540b5804100a2548485f95d30e465442033c41f001e0084a90957f019209b407b9415163a2acc03395c515aa4d6c5204067966a2c5c5258add06da175c0444051883e1054010816b00820fa499a800f019200340f880511f1a016c13680f7282a01c458e8ab300ce2cd45938add1c0e1ecc0a787e31899019e73395c501dd016e51b8ad1157e4d6c5654051882a00840b5804107d24cd42fe8603001e0324001825914c20bb458e8945007600bc25e867b0782257c8a1404180060aa400685ed2a5a04644c989c7155a1d843738976806f311cb088aa70faa3092010c021001e107c006814903e90086020826d001a092c02885290042358403f4021801e0084006824b07ea012c1f48037003a0be420f9335149203dc064909f01322e94315805b07c22c9a028d45f0041012e04086ff048e026c1184041801e0be420f80408043008400782f9083e03240a481450c0209f400682850096067a010c01d0042014420f800d09e60352028c051001a1d3cab592c5070e0a04125826d0b62251403f402180a2003400186030bfa09b4300856104960084033806a80ff47ac0ec406b8c06229c300814502922c74acd40678daa08840d99688804317f4301802107d622a42f988c70cda1ff202dc8a316b61cfc1c287df10ea2d4416c8a4a80a30b2400140378616000a018c00f083e03244828acb092a1d0c9b780c28023127c3084003882a00c43008037001e107c006801100a20a2c1678eed04b60074001866f0ce20eb402d809702a2019c17c89371f621084245405b806e00c40088051001a18041678eed0516096c0018671001e107c24f80f080070034145830503fa42fc32d800301e1004601b80310c02003c006824b04da004417c805b00fe19bc33882e5075a01ac9e782f30abe051402c407f824a0c1417b861d0b620c9c0a9405b801e107c57a8ae70f9a2bc2008c41f001e00dc018801d01ee09b4a90801115ea2b9c3a28ad315da2ba40bb8af0802300c401b841f217e00742fe8603002203f41fa93af07720cbc15c4011883e00dc0189521001e55fc968801d04da00342fe8603062e1744094864112aa04ec00881ea80a3003c20f805b008309f40644031806e003c20a803100820bb418280510c9a003436583db129d010603f8041082a107c01b800f15ea18a449a8ae70e8a007407b8a3b15d22bc476a81bd15da0d442bc817715760e3c569407f801e010457a8031082a593401b8601083e003417c82e9060a014403f8ae702a20c5c00e87cd00ce253c6d2407f8c020162028c00f0bfa180c3e28030808317f430180310b5e1054b268601001e0104028939b00b3052430840518c021054b268031028a0106a16805080631054b2680370c0200c41fa804100fe0b84028c89308690106300803107ea15841f584152c9a00dc0208059010601440df825906d5020e573800f15ea107c17c87cd07be00744a8405995ce00dc007841f2cba0e1c140822526b20be4ae48bcd07bd010620a964d006217f4301803705da01442e880410d6a1902028c3f50c0217b4028952d132604243b04041806e0bb418282eb05c2107c00e85d12472014a018c4152c9a00dc2fe86030c02003437f804105c20bb41758305010601641fe80310b56)))) (q (q (ReplayFast.packedGroup 6 0x1b8c0408a4a80ab00a45ad8aa70f99012e00580c90022007c00e805f180a08dc038400b8c4200240148011003e007407b80c900be301402a82ff0cfa1bfc0178281098a019c9769395107a1c342e6882b0096002c51e404b802200a4180828100ce0bfc00f833b00d2002c741804b00ee0f3c1388b0280170a0417c86ff001642fa033c029060200d417c8d7b2af657b202acb69213e0152031c009006a0bc4056862d05762942030cc05005d0156004868b0191012e10c8502808302bc96a403780aa0c4494a4033802235a400f4029805219cc0cd8009006e00cc5968019164e1254a9a8041006a00a43188b2080830074520804b164600240148673006e00cc5968019164e12540cd836115ae01f45608d31107a20ac42087fb180a008402083a10752101c59083cb0bc613541cc83652bbe1bfc6ef84e5052e2c945869559089e54d2025c009005219cc01b8033165a0064593849503360d8456b8d31108221fc41281c908be38e425582f90c421bfc025828107424d0485f80e0806700cc0318b23001201842dc8ac1005219cc01b874103a22904590862b09b22084442887d110620a43ed887510d201fc0da8c03164a2c3456b84df00cd018e0048033033600a42098b1f032a1264093847d104e3adc33484df2579018600480290ce600dc602874108262c7c2e685f110ce21b4412880f033a2c8c0308499238101860148493164100ce5938009005219cc01b84950336313ca9a40298192066c0168b2d00c200a4591848900fa2b040318a4109ae00243a38123107e49e40e48b21262e2c940198c43161900ce489891703360024a64803315ad018e0168b2d0226032c01a8b0d1b922c82030c0291646032459380f915f6006403084130336002458f806b00b900a60648665024e126c0148b2703aa09dc1888106805300a42478b208053032413183a10336002403180c90e0a10a424d8665005201845938a41003207545968277062200d46718b208053032438284290336002428281c92b5e20f441f882b24f201f40168ac1165a0074520832f2b6e2c945908459188600a4586836129922b5a031c81b103e20244208ea72b5e2c7c2098b2680530f1c0cd80c9005a2cb400481c90052098c24d8705074210a4590848f09a6202c1e688410b02207c22d86210c661ac418880348053066c064802d165a00243a38505164612240918d630762210441e8b1f033202f4412882b15ae00a41d093410f160382020c06304c60322014d22300820f3c0148b2480c7018c0cd85050ce6125402f8c0506c22b5c020804b164a023459084c7028e46ea046c08d1f31018e0cd850500ca098c0648c05006e12541b08ad70082018c0258b25023202362638b2080bf19cc02f408b93820d0c57f407980f20082044c2cb23aa00d2041cfab004101660418058810b006424e864c81070f7401040138bd20344009407f8cae121c0cb407782da4ee2033c21913bd00d6573803503a200240e98067117e00d400c857880cf104c01a4053a532021caa4403595d600d400e8a3a806b2bc426a803515ea014c57881c500124a2c0b8807d15ce4dc49c2802d063225cc4b8811d1519014e57881c50012135494588490fce019c0418ae7010a2b9c01a8af515e213540b892b300ee01fca648052810b4d140d44083806a02ea033c03515ea00b40338bb2806b074c578800909aa020c2488067006a162431795348107160c2e58bba80cf2bc40b88066806b2bc40048083120e240c248867300fa021401a9534810b1354312867b0a362eec2e4876a81072bc42488ae71dba2bc2040c495076d01662738163097a03cc1fe401989d6236c00c80c10102092c05b875101ce23fc1e982170a2a4e2411981d10db2007c12684e3043e264c0c7952d12ee23dc42b885f243a1e843d3828300b210d2040c57704920ff2012c0252a5901fe01680c680fb08cc0084075a21e0ad485a4071963a00ba036c21d0de1015624e8127020d009e0ea849d004e01b4087940903a20cf40f283f909be01540b780cd2532385c008840317f501b608a8210804f0754a04849d002e009c18b8fbf23de01bc1fc83eb011a16745fd406b890a2daa034cafd15d20cd4587406795ce4e1451d405f854a0022001c00300bd018e001806280bb000c09c40498006012202dc0030161014600180c48013000c004404d80060e4a025c003071101060018376807b000c1b8403980060d4a01bc0031bd100d600188a08063000c0dd40218006077a00fc0030f310046001841a801f0ac406f400d86221ac2001c60100220084007800300ca025c00f961d0019007e001801d00ca007c2628011083e09b407b8031001e107c84f96110642142420a884323f6036c9378ad88063000c032800d804200e2001c01f00220084001841f006209b4493801d01da00342b480e4801b09b4008800d02be2ae40c887a5156d00c600180211dda007c008800f007a00c430183f501fa081466281e314f900c67768011003e131401e820d083e003c84f8003004208cc2f688a900622cf408980f7006a57b41a490eb010a43ca01ac00f01921dec63c883d15ae49f404a805c8063000c010800f083e044c01b83f5009a03f200fc41f001e0084018803500de0074240801f002258746c296110642311c9748091082a032458f80bf01b1) (q (ReplayFast.packedGroup 5 0x5ec00e91ef037a4ee42bc4015858e0052019c0dd0051005600a86b100150056001801f005600cc00e86ff0902002c24d849d087e0cbc08180150432138a019c003003a1bfc144849d001500962408217004900ae0fd8011027e051c0a2803f116a00ac0438c05044607e44f281b1007100ae005800d828a007c01f8147124e224c0dc800d00da0f52012c035000e07aa010d37106b9005e024800a80070074288800b005a131424084f3000600560148009163a09ec3a492c31496055c58b4007802a1444003801d249a009401585750afa15c400b840d02f1005e24f83a90041001e00e924d004a42bc00a80250e6a0074926800704aa07fc16240078286007444587350b1a05fc09b8149002200d41258239064a0bbc01e89cb031609642958006802b00540128011002e01e4010840d0172050c4454017804a0bf424c8c7e802b0094a2f8527002a0bf44744015804a00842068032800f005400b80070415001612480a3053e00140274025829200d4012804726fe0a848ea4025804a0524008805100aa012c021817d011101560088149003a4934148869100ae169c10492ef00f63984021895512961cd2028c0110292050c012801d249a0144042864d0b9e127c1048b7307de4ee44374051803a052404480ff23a20094008804b918a007a012c147029200d40128149026e00f4005801f093a01440104045980a00c43c594f2807b08ec9f3402b881a119a012c025010e078404583bb007a110403a4025804a00aa01ec90d20460abc8094033803a050c04f4019869254b4142801d001600b424e849b00424d040b3840d00662c72005c0c900be002c0e88029007a002400c81a1261a018200cc00b007a002402f805500520d5400c814b261a104c59d403d801200a402f800b007a0be4022804b09260efc209818109521734360886d03265462025c1d105f200a400c868b063a52c2022c0290832124c20981d10032017201ec0650052017c0059295009600f4a5e8419091a104c598403d8016007c0088c050096018c014874500be074400c82ff008a2c746268be30fbe21d4209803c808b00a40228035046e02cc017403d961e2cec0da803c80c74a540e88a47238a01862098a42809700a402f81d100320c740d089610826060a005c0290022007c00e80f70192017c004800b00960c0401a80610e2219dcaed8a4b1af6018c99140618052017c07b800900960c0401a8c05005e01846bd8063846e57b2030c4950d05015602f8060809702ac132400b80520074064800b009600d402280628097002c00480290022007c00e80c900be3014025802f163a5324524805506aa) (ReplayFast.packedGroup 4 0x3c00d8233005600145308d25055202240438e0303de1e5c901824b0226002c016801f049a231410c8b1d007600bc00a83c720f5006e0078035006e000600d8025000e0f140004037801e0014a168088801f002c188800b049600140158035002e007c10c825d043a001c007826b14ba042c1e2865e801f001c01a802d0056566c00781330f7e13b402c403389c6001401592ef006e1e940414025804a0ac47084025800a430415b90b2803700ac01d82b7003500060028001056e0ab4862400f800a0af40074005802e001200ac03b03ee00ba002c00b002a001400f80250066129c5fb4033800a00540224025802200d4043802b004a014c8f7823d27f60632010cc0500221e2c12c809d00e500561618005003e00ac00a802100de47bc014c00b010e014c11e93fb035d0086002801d022a007c015892704fe1cd46538c05090200b424e849b0cf20044019826104ba17a4aca8294802b001400e827f00560a3c01e806f021a00a400a8599007e010458e832f004100fea908dc52afe0d3c0194015805200b400a8289091e0d7201ec01d04fe12046028015805a03e40194005802a0014015803d003a00fc189802d0af2566a01fc005061e002a01ec1490009005616180058022007c00a80ff000e00f47308219049600148e8403d8056))) (q (ReplayFast.packedGroup 3 0x5e0438007001602248f7801f0f1600ac053804a8003005c0004005828a0014602830f0036021c0188bb728c20e0c011810b078a297200fc029003d008600f80210069006615481fa801b003401a400180020062013c027006900ae00f807300690096000889080470aa4a79401b839e00d200ad3fb003d004e0878034800f045401a4005828a000400282a9000e005c142400f8552001a002c01b00690006008800f002a0014044942d000202dc0538249021e002c31f8647003e008c75189470026016a000c0010069005600a801b8622002a00ac00f01720924005802d000e15e400f802b027a518401981aa801f) (q (ReplayFast.packedGroup 2 0x2c0038003000a014c8f78015000200c4043818c800f0064001c0050026001c0058003028e22d4006808703f227940268038800700040438581003a002c00d80f70092001c00980050062013404480170902050c09b840b0e6a000c0108ca7004a19e459f8f1d0011005e00280170001006e0058005004d) (ReplayFast.packedGroup 0 0x88003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34854 : (runProg 6 (evenMask 217) (s34854,get4 s34854 0) p34854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z7192 u82 82),(R u1 Z4 1)⟩,⟨Z963,(R (R Z4768 u20 20) u84 84),Z963,Z963⟩,⟨Z1989,Z5583,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6460,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R (R Z7351 u94 94) u118 118),(R u65 Z227 65)⟩,⟨Z1236,Z5125,Z1236,Z1236⟩,⟨Z2242,(R Z5846 u106 106),Z2242,Z2242⟩,⟨Z3091,Z6588,Z3091,Z3091⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4196 u20 20) u84 84),Z7649,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1407,(R (R Z5241 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6707,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z697 u10 10),Z4460,Z7767,(R Z697 u10 10)⟩,⟨Z1629,Z5360,Z1629,Z1629⟩,⟨Z2647,(R Z6218 u82 82),Z2647,Z2647⟩,⟨Z3451,Z6847,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7228 u82 82),(R u65 Z25 65)⟩,⟨Z1058,(R (R Z4852 u96 96) u106 106),Z1058,Z1058⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5656 u96 96) u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2965,(R Z6502 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z276,Z3884,Z7456,Z276⟩,⟨Z1283,(R Z5172 u106 106),Z1283,Z1283⟩,⟨Z2295,Z5939,Z2295,Z2295⟩,⟨Z3112,Z6619,Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7679,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z6752 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4522 u96 96),Z7809,(R u15 Z739 15)⟩,⟨Z1765,(R Z5402 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6254,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,Z6882,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7248 u82 82),(R u65 Z65 65)⟩,⟨Z1093,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1093,Z1093⟩,⟨(R Z2134 u106 106),(R (R Z5734 u96 96) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R Z6532 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R Z4022 u106 106),(R Z7578 u94 94),(R u15 Z320 15)⟩,⟨(R Z1314 u10 10),(R (R (R Z5197 u20 20) u84 84) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2345,(R Z5986 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3139 63),(R Z6668 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4268,(R Z7702 u94 94),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1506,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6092,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6806,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4654 u106 106),(R Z7846 u118 118),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),(R Z5514 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2777 u38 38),Z6310,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3563,(R Z6944 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7284 u82 82),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5084,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,Z5823,Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6560,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4162 u106 106),Z7626,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,(R (R Z5221 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2377,Z6011,Z2377,Z2377⟩,⟨Z3194,Z6688,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4372,Z7736,(R u79 Z647 79)⟩,⟨Z1522,(R (R Z5312 u20 20) u84 84),Z1522,Z1522⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6192 u82 82) u94 94),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3324,Z6828,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4700,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1901 102),Z5560,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),Z6415,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3616,Z6996,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z7199 u82 82),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4773 u20 20) u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2007 104),Z5596,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),Z6478,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,Z7422,(R u65 Z238 65)⟩,⟨Z1257,Z5134,Z1257,Z1257⟩,⟨(R u36 Z2247 36),Z5853,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3095,(R Z6595 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4200 u20 20) u84 84),Z7656,(R u65 Z450 65)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5245 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2476 u40 40),Z6050,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3235 63),(R Z6714 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u74 Z710 74),Z4484,Z7786,(R u74 Z710 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5367 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R Z6223 u82 82),Z2658,Z2658⟩,⟨Z3458,(R Z6854 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7235 u82 82),(R u65 Z29 65)⟩,⟨Z1070,Z4877,Z1070,Z1070⟩,⟨Z2083,(R Z5662 u96 96),Z2083,Z2083⟩,⟨Z2972,(R Z6512 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z284,(R (R Z3907 u20 20) u84 84),Z7479,Z284⟩,⟨Z1288,(R Z5177 u106 106),Z1288,Z1288⟩,⟨Z2319,(R Z5962 u82 82),Z2319,Z2319⟩,⟨Z3117,Z6626,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4236 u20 20) u84 84),Z7684,(R u79 Z550 79)⟩,⟨Z1492,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6072,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z6759 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4542 u96 96),Z7814,(R u79 Z744 79)⟩,⟨Z1808,Z5411,Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R Z6907 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7254 u82 82),Z88⟩,⟨(R u88 Z1105 88),(R (R Z5068 u20 20) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2139,(R Z5741 u96 96),Z2139,Z2139⟩,⟨Z3009,Z6538,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R (R Z7586 u94 94) u118 118),(R u79 Z340 79)⟩,⟨(R u74 Z1330 74),(R (R Z5203 u20 20) u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2351,Z5991,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6674,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4298,(R Z7720 u94 94),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1510,(R (R Z5299 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6099,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z6813,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4664 u106 106),Z7850,(R u15 Z767 15)⟩,⟨(R u36 Z1838 36),Z5526,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2808 63),Z6330,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3585,Z6977,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3829,(R (R Z7288 u82 82) u118 118),(R (R Z162 u12 12) u20 20)⟩,⟨Z1181,Z5102,Z1181,Z1181⟩,⟨Z2217,Z5827,Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6566,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4170,(R Z7633 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,(R (R Z5227 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2384,Z6016,Z2384,Z2384⟩,⟨Z3198,(R Z6694 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),(R Z4396 u106 106),Z7740,(R u79 Z658 79)⟩,⟨Z1553,Z5327,Z1553,Z1553⟩,⟨(R u49 Z2609 49),(R Z6198 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R Z6833 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z886 u20 20),Z4714,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5566 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2852 127),Z6432,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3620,Z7005,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3688,(R Z7217 u82 82),(R u1 Z16 1)⟩,⟨Z1038,(R (R Z4781 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2029,(R Z5606 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z6488 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z3875,(R Z7432 u118 118),Z261⟩,⟨Z1264,(R Z5142 u96 96),Z1264,Z1264⟩,⟨Z2254,Z5863,Z2254,Z2254⟩,⟨Z3100,Z6607,Z3100,Z3100⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R Z4208 u20 20) u84 84),Z7662,(R u76 (R u74 Z496 74) 76)⟩,⟨(R u76 Z1436 76),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2491 104),Z6056,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3241 63),Z6721,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4494,Z7790,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5371 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,(R (R Z6228 u82 82) u118 118),Z2684,Z2684⟩,⟨Z3464,Z6874,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R (R Z7239 u82 82) u94 94),(R u1 Z36 1)⟩,⟨Z1075,(R Z4888 u106 106),Z1075,Z1075⟩,⟨Z2104,(R Z5689 u106 106),Z2104,Z2104⟩,⟨Z2981,(R Z6518 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u102 Z289 102),Z3978,(R Z7567 u94 94),(R u102 Z289 102)⟩,⟨Z1293,Z5187,Z1293,Z1293⟩,⟨Z2331,Z5967,Z2331,Z2331⟩,⟨Z3121,Z6656,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4244 u20 20) u84 84),(R Z7688 u94 94),(R u79 Z557 79)⟩,⟨(R Z1496 u94 94),(R (R Z5286 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z6082,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6763 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4628,Z7834,(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5417,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),Z6275,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,(R Z6914 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z7261 u82 82),(R u65 Z115 65)⟩,⟨Z1142,(R (R Z5072 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2147,(R Z5747 u96 96),Z2147,Z2147⟩,⟨(R Z3016 u106 106),Z6547,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4126,Z7596,(R u79 Z346 79)⟩,⟨Z1344,(R (R Z5207 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2358,Z5996,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6679,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4324,(R (R Z7725 u94 94) u118 118),(R u76 Z611 76)⟩,⟨Z1514,(R (R Z5303 u20 20) u84 84),Z1514,Z1514⟩,⟨(R u49 Z2547 49),(R Z6174 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z6819,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4676,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,Z5531,Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6344 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3594,(R Z6982 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R Z7321 u94 94),(R u1 Z195 1)⟩,⟨(R u88 Z1224 88),Z5109,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6571,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4176,(R Z7640 u94 94),Z406⟩,⟨Z1389,(R (R Z5231 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u102 Z2394 102),(R Z6022 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3203,Z6698,Z3203,Z3203⟩⟩,⟨⟨Z671,Z4417,Z7758,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5334,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6203 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,(R (R Z6837 u94 94) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z917,Z4726,Z917,Z917⟩,⟨(R u102 Z1957 102),(R Z5571 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2880 u40 40),(R Z6444 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3639,(R Z7029 u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R Z7223 u82 82),(R u65 Z21 65)⟩,⟨Z1051,(R Z4815 u96 96),Z1051,Z1051⟩,⟨(R u104 Z2064 104),(R Z5634 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2953 113),(R Z6495 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3880,(R (R Z7442 u94 94) u118 118),(R Z271 u38 38)⟩,⟨Z1273,(R Z5146 u96 96),Z1273,Z1273⟩,⟨(R u76 Z2275 76),Z5871,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,Z6612,Z3108,Z3108⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R (R Z4212 u20 20) u84 84) u96 96),Z7674,(R (R u74 Z510 74) u106 106)⟩,⟨Z1454,(R (R Z5255 u20 20) u84 84),Z1454,Z1454⟩,⟨(R u49 Z2510 49),Z6062,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z6728,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4502,(R Z7794 u118 118),(R u15 Z732 15)⟩,⟨Z1712,(R Z5397 u106 106),Z1712,Z1712⟩,⟨(R (R Z2697 u84 84) u100 100),Z6234,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3489,Z6878,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R (R Z7244 u82 82) u94 94),(R u1 Z42 1)⟩,⟨Z1083,(R (R Z5058 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2109,(R Z5726 u96 96),Z2109,Z2109⟩,⟨Z2989,(R Z6524 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u102 Z293 102),Z4002,Z7573,(R u102 Z293 102)⟩,⟨Z1301,(R (R Z5193 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2341,Z5980,Z2341,Z2341⟩,⟨(R u63 Z3126 63),Z6663,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4252 u20 20) u84 84),(R Z7694 u94 94),(R u76 Z599 76)⟩,⟨Z1502,(R (R Z5290 u20 20) u84 84),Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z6087,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6783,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4640,Z7841,(R u79 Z752 79)⟩,⟨(R u36 Z1821 36),(R Z5460 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2768,(R Z6286 u118 118),Z2768,Z2768⟩,⟨Z3553,Z6936,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7268 u82 82),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R Z5077 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2158 u10 10),(R Z5817 u106 106),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u63 Z3025 63),Z6555,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4146 u96 96),Z7611,(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5214 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2367,Z6006,Z2367,Z2367⟩,⟨Z3177,(R Z6684 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4352,(R Z7729 u94 94),(R u15 Z622 15)⟩,⟨Z1518,(R (R Z5308 u20 20) u84 84),Z1518,Z1518⟩,⟨(R u49 Z2551 49),(R Z6184 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z6824,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4688,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5538 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6408 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3602,(R Z6989 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,Z7340,(R u1 Z213 1)⟩,⟨(R (R u88 Z1232 88) u96 96),Z5114,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2237,(R Z5841 u106 106),Z2237,Z2237⟩,⟨Z3085,Z6583,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4188,Z7644,(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5235 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6027,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6703 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4444 u106 106),Z7762,(R Z693 u10 10)⟩,⟨Z1618,(R Z5352 u96 96),Z1618,Z1618⟩,⟨(R u113 Z2634 113),(R Z6212 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z6843,Z3392,Z3392⟩⟩,⟨⟨(R Z941 u20 20),(R Z4757 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5577,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6452 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3645,Z7035,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7193 u82 82),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R Z4770 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2001 u40 40),Z5585,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6474,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,Z7365,(R u65 Z232 65)⟩,⟨Z1247,(R Z5127 u96 96),Z1247,Z1247⟩,⟨Z2243,(R Z5848 u106 106),Z2243,Z2243⟩,⟨Z3092,Z6590,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4197 u20 20) u84 84),(R Z7650 u118 118),(R u65 Z446 65)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5242 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6708,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u74 Z702 74),Z4468,Z7782,(R u74 Z702 74)⟩,⟨(R Z1630 u24 24),Z5362,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,(R Z6219 u82 82),Z2652,Z2652⟩,⟨Z3452,Z6851,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7229 u82 82),(R u65 Z26 65)⟩,⟨Z1059,(R Z4855 u96 96),Z1059,Z1059⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5657 u96 96),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2966,(R Z6503 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z281,Z3885,Z7458,Z281⟩,⟨Z1285,(R Z5173 u106 106),Z1285,Z1285⟩,⟨Z2300,Z5954,Z2300,Z2300⟩,⟨Z3113,Z6620,Z3113,Z3113⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4230 u20 20) u84 84),(R Z7680 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6068,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3253 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4525 u96 96) u106 106),Z7811,(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),Z5404,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),Z6255,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z6902 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3761,(R Z7251 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1094,(R (R Z5065 u20 20) u84 84),Z1094,Z1094⟩,⟨Z2135,(R (R Z5736 u96 96) u106 106),Z2135,Z2135⟩,⟨Z3002,Z6534,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),(R Z4024 u106 106),(R Z7582 u94 94),(R u79 Z328 79)⟩,⟨(R u74 Z1317 74),(R (R Z5200 u20 20) u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2347,(R Z5987 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6670,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R Z4270 u96 96),(R Z7704 u94 94),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1507,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2540 113),(R Z6094 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R Z6807 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4656 u106 106),Z7847,(R u15 Z761 15)⟩,⟨(R u36 Z1832 36),Z5520,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2778 u38 38),Z6311,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3566,Z6970,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R (R Z7285 u82 82) u118 118),Z139⟩,⟨(R u88 Z1165 88),Z5085,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2192,Z5824,Z2192,Z2192⟩,⟨(R u127 Z3049 127),(R Z6562 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4163 u106 106),Z7629,(R u88 Z391 88)⟩,⟨Z1370,(R (R Z5222 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2378,Z6012,Z2378,Z2378⟩,⟨Z3195,Z6690,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),(R Z4378 u96 96),Z7737,(R u79 Z648 79)⟩,⟨Z1524,Z5313,Z1524,Z1524⟩,⟨Z2594,(R Z6194 u82 82),Z2594,Z2594⟩,⟨Z3325,(R Z6829 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1905 102),Z5561,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),Z6419,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,Z6998,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R (R Z7200 u82 82) u118 118),(R u1 Z9 1)⟩,⟨Z969,(R (R Z4776 u20 20) u84 84),Z969,Z969⟩,⟨(R u104 Z2009 104),Z5597,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),Z6482,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7423 u94 94),(R u65 Z239 65)⟩,⟨Z1259,Z5135,Z1259,Z1259⟩,⟨Z2248,Z5854,Z2248,Z2248⟩,⟨Z3096,(R Z6596 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4202 u20 20) u84 84),Z7657,(R u65 Z452 65)⟩,⟨(R u76 Z1423 76),(R (R Z5246 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2477,Z6051,Z2477,Z2477⟩,⟨(R u63 Z3237 63),Z6716,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4486 u106 106),Z7787,(R u74 Z715 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5368 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2664 36),(R Z6224 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3460,Z6855,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7236 u82 82) u118 118),(R u65 Z30 65)⟩,⟨Z1071,Z4879,Z1071,Z1071⟩,⟨Z2084,Z5681,Z2084,Z2084⟩,⟨Z2977,(R Z6514 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z285,(R Z3946 u106 106),(R Z7481 u118 118),Z285⟩,⟨Z1289,Z5179,Z1289,Z1289⟩,⟨Z2326,(R Z5963 u82 82),Z2326,Z2326⟩,⟨Z3118,Z6627,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4238 u20 20) u84 84),(R Z7685 u118 118),(R u79 Z551 79)⟩,⟨Z1493,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6078,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6760 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4546 u96 96),Z7816,(R u79 Z745 79)⟩,⟨Z1809,Z5412,Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6262,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z6908 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R (R Z7255 u82 82) u118 118),(R u1 Z91 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5069 u20 20) u84 84),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2141,(R Z5743 u96 96),Z2141,Z2141⟩,⟨(R Z3012 u106 106),Z6539,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4048,(R Z7587 u94 94),(R u79 Z341 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5204 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2352,Z5992,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6675,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4300,(R Z7722 u94 94),(R u76 Z608 76)⟩,⟨Z1511,(R (R Z5300 u20 20) u84 84),Z1511,Z1511⟩,⟨(R u49 Z2544 49),(R Z6170 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z6815,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4665 u106 106),(R Z7851 u118 118),(R u15 Z768 15)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5527,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u63 Z2811 63),Z6336,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,Z6979,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3830,(R Z7289 u82 82),(R u76 Z172 76)⟩,⟨(R u88 Z1211 88),Z5103,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2218,Z5828,Z2218,Z2218⟩,⟨(R u127 Z3057 127),Z6567,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4172,(R Z7635 u94 94),(R u88 Z396 88)⟩,⟨Z1381,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R u102 Z2388 102),Z6018,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3200,(R Z6695 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4400,Z7754,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5328,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6199 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R Z6834 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z887 u20 20),Z4716,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5567 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2855,Z6434,Z2855,Z2855⟩,⟨Z3632,Z7006,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R Z7218 u82 82),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z4782 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5607 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2946 113),Z6490,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,Z3876,(R Z7439 u94 94),Z268⟩,⟨Z1265,(R Z5143 u96 96),Z1265,Z1265⟩,⟨(R u36 Z2256 36),Z5864,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3101,Z6608,Z3101,Z3101⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R (R Z4209 u20 20) u84 84) u96 96),Z7664,(R u76 (R u74 Z497 74) 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5252 u20 20) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u104 Z2497 104),(R Z6058 u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3242 63),Z6722,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4496,Z7791,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5372 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6230 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3465,Z6875,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,(R (R Z7240 u82 82) u94 94),(R u1 Z38 1)⟩,⟨Z1076,Z4895,Z1076,Z1076⟩,⟨Z2105,(R Z5692 u106 106),Z2105,Z2105⟩,⟨Z2984,(R Z6519 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z290,(R (R Z3982 u20 20) u84 84),Z7568,Z290⟩,⟨Z1295,Z5188,Z1295,Z1295⟩,⟨Z2338,Z5968,Z2338,Z2338⟩,⟨Z3122,Z6659,Z3122,Z3122⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4246 u20 20) u84 84),(R Z7691 u94 94),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1497 u94 94),(R (R Z5287 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z6083,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),(R Z6768 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4632,Z7836,(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5430,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z6278,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R (R Z6915 u82 82) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7262 u82 82),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),Z5074,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2148,(R Z5749 u96 96),Z2148,Z2148⟩,⟨(R Z3017 u106 106),Z6548,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z349,Z4140,Z7600,Z349⟩,⟨Z1345,(R (R Z5208 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2360,Z5998,Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z6680,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4340,(R Z7726 u94 94),(R u76 Z616 76)⟩,⟨Z1515,(R (R Z5304 u20 20) u84 84),Z1515,Z1515⟩,⟨(R u49 Z2548 49),(R Z6175 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),Z6820,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4678,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1892 u38 38),(R (R Z5535 u96 96) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2823 63),Z6402,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3595,(R Z6983 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3845,(R Z7332 u94 94),(R u1 Z199 1)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5110,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2230,(R Z5838 u106 106),Z2230,Z2230⟩,⟨Z3071,Z6572,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z420 1),Z4178,(R (R Z7641 u94 94) u118 118),(R u1 Z420 1)⟩,⟨Z1390,(R (R Z5232 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2397 u106 106),(R Z6023 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3209,Z6699,Z3209,Z3209⟩⟩,⟨⟨Z685,Z4419,Z7759,Z685⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5336,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6204 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R Z6838 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z934,Z4728,Z934,Z934⟩,⟨(R u102 Z1959 102),Z5572,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6446,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3641,Z7030,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7224 u82 82),(R u65 Z22 65)⟩,⟨Z1052,(R Z4819 u106 106),Z1052,Z1052⟩,⟨(R u104 Z2065 104),Z5639,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),(R Z6496 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,Z7444,(R Z272 u38 38)⟩,⟨Z1274,(R Z5147 u96 96),Z1274,Z1274⟩,⟨(R u76 Z2278 76),(R Z5887 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3109,Z6615,Z3109,Z3109⟩⟩,⟨⟨Z512,(R (R Z4222 u20 20) u84 84),Z7675,Z512⟩,⟨Z1464,(R (R Z5256 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6063,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R Z6729 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4504,Z7795,(R u15 Z734 15)⟩,⟨(R u36 Z1726 36),(R Z5398 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6242,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3491,(R Z6879 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z7245 u82 82) u94 94),(R u1 Z45 1)⟩,⟨Z1084,(R (R Z5059 u20 20) u84 84),Z1084,Z1084⟩,⟨(R Z2130 u106 106),(R Z5728 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2990,(R (R Z6527 u94 94) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z294,Z4004,Z7574,Z294⟩,⟨Z1303,(R (R Z5194 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2342,Z5982,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6664,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4259,(R Z7696 u94 94),(R u76 Z600 76)⟩,⟨Z1503,(R (R Z5291 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6088,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6784,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4648,Z7843,(R u79 Z753 79)⟩,⟨(R u36 Z1822 36),Z5482,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2774 u38 38),(R Z6288 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3557,Z6937,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R Z7279 u82 82),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),Z5080,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2159 u10 10),(R Z5818 u106 106),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u63 Z3031 63),Z6556,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4158,Z7622,(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1356,Z1356⟩,⟨(R Z2369 u38 38),Z6007,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3182,Z6685,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4356,(R (R Z7730 u94 94) u118 118),(R u15 Z634 15)⟩,⟨Z1519,(R (R Z5309 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2569 113),(R Z6186 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z6825,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4692,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5539 u96 96),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6410,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,(R (R Z6990 u94 94) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R Z7343 u94 94),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5115,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2238,(R Z5842 u106 106),Z2238,Z2238⟩,⟨Z3086,Z6584,Z3086,Z3086⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4190 u20 20) u84 84),Z7646,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1395,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6028,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u94 94),(R Z6704 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z694 u10 10),Z4448,Z7763,(R Z694 u10 10)⟩,⟨Z1619,Z5355,Z1619,Z1619⟩,⟨(R u113 Z2635 113),(R Z6214 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z6844,Z3395,Z3395⟩⟩,⟨⟨Z960,(R Z4761 u106 106),Z960,Z960⟩,⟨(R u102 Z1968 102),Z5578,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u88 Z2892 88),Z6454,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3654,(R (R Z7177 u82 82) u94 94),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R Z7197 u82 82),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),(R (R Z4771 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5587 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6475,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z3863,Z7388,(R u65 Z233 65)⟩,⟨Z1248,(R Z5131 u106 106),Z1248,Z1248⟩,⟨(R u36 Z2244 36),(R Z5849 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3093,Z6591,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4198 u20 20) u84 84),Z7651,(R u65 Z447 65)⟩,⟨(R Z1416 u20 20),(R (R Z5243 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R Z6710 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4470 u96 96),Z7783,(R u74 Z704 74)⟩,⟨(R Z1631 u24 24),(R Z5365 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2653 36),(R Z6220 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3455,Z6852,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7233 u82 82),(R u65 Z27 65)⟩,⟨Z1063,(R Z4858 u96 96),Z1063,Z1063⟩,⟨(R u104 Z2076 104),(R Z5659 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2968,(R Z6504 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u102 Z282 102),Z3886,(R Z7459 u118 118),(R u102 Z282 102)⟩,⟨Z1286,(R Z5174 u106 106),Z1286,Z1286⟩,⟨Z2317,Z5955,Z2317,Z2317⟩,⟨Z3114,(R Z6623 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4232 u20 20) u84 84),Z7681,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6070,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z6754 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4527 u96 96) u106 106),Z7812,(R u79 Z742 79)⟩,⟨(R u36 Z1771 36),Z5406,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2712 49),Z6256,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3501,(R Z6905 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7252 u82 82),(R u65 Z68 65)⟩,⟨Z1095,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1095,Z1095⟩,⟨Z2137,(R (R Z5737 u96 96) u106 106),Z2137,Z2137⟩,⟨Z3004,Z6535,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7583 u94 94),(R u79 Z331 79)⟩,⟨Z1318,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1318,Z1318⟩,⟨Z2348,(R Z5988 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z6671,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4272 u96 96),(R Z7709 u94 94),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1508,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1508,Z1508⟩,⟨Z2541,(R Z6095 u118 118),Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6808,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4658 u106 106),(R Z7848 u118 118),(R u15 Z762 15)⟩,⟨(R u36 Z1833 36),(R Z5521 u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2779 u38 38),Z6312,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3572,(R Z6971 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7286 u82 82),Z141⟩,⟨Z1167,Z5086,Z1167,Z1167⟩,⟨Z2212,Z5825,Z2212,Z2212⟩,⟨(R u127 Z3050 127),(R Z6563 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4164 u106 106),Z7631,(R u104 Z392 104)⟩,⟨Z1371,(R (R Z5223 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u102 Z2382 102),Z6014,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3196,Z6691,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R Z4393 u106 106),Z7738,(R u79 Z656 79)⟩,⟨Z1525,Z5314,Z1525,Z1525⟩,⟨(R u49 Z2597 49),(R Z6195 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z6830 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4710,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),Z5562,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z6430,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3618,(R Z6999 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z7215 u82 82),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R (R Z5601 u96 96) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z6484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z3873,Z7424,Z244⟩,⟨Z1260,Z5137,Z1260,Z1260⟩,⟨(R u36 Z2250 36),Z5856,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3097,Z6599,Z3097,Z3097⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z4204 u20 20) u84 84),(R Z7658 u118 118),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1424,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1424,Z1424⟩,⟨(R Z2478 u40 40),Z6054,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),Z6719,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4488 u106 106),Z7788,(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5369 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u20 20),(R (R Z6226 u82 82) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,Z6870,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7237 u82 82),(R u65 Z32 65)⟩,⟨Z1072,(R Z4884 u106 106),Z1072,Z1072⟩,⟨Z2089,Z5683,Z2089,Z2089⟩,⟨Z2978,(R Z6515 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z287,Z3954,(R Z7484 u118 118),Z287⟩,⟨Z1290,Z5183,Z1290,Z1290⟩,⟨Z2327,(R Z5964 u82 82),Z2327,Z2327⟩,⟨Z3119,Z6654,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4240 u20 20) u84 84),Z7686,(R u79 Z555 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5267 u20 20) u84 84) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),Z6079,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z6761 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4550 u96 96),(R Z7817 u118 118),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),Z5413,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),Z6270,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,(R Z6912 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7256 u82 82),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5070 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2142,(R Z5744 u96 96),Z2142,Z2142⟩,⟨(R Z3014 u106 106),Z6540,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4122 u20 20) u84 84),Z7588,(R u79 Z343 79)⟩,⟨Z1341,(R (R Z5205 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2354,Z5994,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6676,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4302,(R Z7723 u94 94),(R u76 Z609 76)⟩,⟨Z1512,(R (R Z5301 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u49 Z2545 49),(R Z6171 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),Z6817,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4668 u106 106),(R Z7852 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5528,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u63 Z2814 63),Z6338,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,(R Z6980 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3831,(R (R Z7290 u82 82) u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1212 88),(R Z5104 u96 96),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2223,Z5831,Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z6568,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4173,(R Z7638 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,(R (R Z5229 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u102 Z2389 102),Z6019,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3201,(R Z6696 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4404,Z7755,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5329 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6200 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3353,(R Z6835 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z888 u20 20),Z4720,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5568 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2859,Z6438,Z2859,Z2859⟩,⟨Z3635,(R Z7007 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R Z7221 u82 82),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z4783 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5628,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R Z7440 u94 94),(R Z269 u38 38)⟩,⟨Z1267,(R Z5144 u96 96),Z1267,Z1267⟩,⟨(R u36 Z2259 36),Z5865,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3105,Z6610,Z3105,Z3105⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7666,(R u76 (R u74 Z499 74) 76)⟩,⟨Z1447,(R (R Z5253 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u104 Z2498 104),(R Z6059 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3244 63),Z6726,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4498,(R Z7792 u118 118),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5392,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6231 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3467,(R Z6876 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R (R Z7242 u82 82) u94 94),(R u1 Z39 1)⟩,⟨Z1081,Z4897,Z1081,Z1081⟩,⟨Z2107,Z5704,Z2107,Z2107⟩,⟨Z2986,(R Z6520 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u102 Z291 102),Z3992,Z7569,(R u102 Z291 102)⟩,⟨Z1297,Z5189,Z1297,Z1297⟩,⟨Z2339,Z5970,Z2339,Z2339⟩,⟨Z3123,Z6660,Z3123,Z3123⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z4248 u20 20) u84 84),(R Z7692 u94 94),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1499,(R (R Z5288 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6084,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z6781,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4634,Z7837,(R u79 Z750 79)⟩,⟨Z1817,(R Z5447 u106 106),Z1817,Z1817⟩,⟨(R Z2750 u118 118),Z6280,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3542,Z6934,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R (R Z7263 u82 82) u118 118),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z5075,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,(R Z5751 u96 96),Z2150,Z2150⟩,⟨Z3018,Z6551,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4142,Z7602,Z353⟩,⟨Z1349,(R (R Z5210 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2361,Z5999,Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z6682 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4344 u106 106),(R Z7727 u94 94),Z618⟩,⟨Z1516,(R (R Z5305 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z6176 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z6821,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4680,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5536 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,(R Z6987 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,Z7333,(R u1 Z200 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5111,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2235,(R Z5839 u106 106),Z2235,Z2235⟩,⟨Z3080,Z6579,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z423 1),Z4180,(R Z7642 u94 94),(R u1 Z423 1)⟩,⟨Z1392,(R (R Z5233 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6024 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,Z6700,Z3215,Z3215⟩⟩,⟨⟨Z691,Z4424,Z7760,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5339,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6210 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z6839,Z3378,Z3378⟩⟩,⟨⟨Z935,(R (R Z4751 u20 20) u84 84),Z935,Z935⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5573,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6448,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3642,Z7031,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7226 u82 82),(R u65 Z23 65)⟩,⟨Z1053,Z4825,Z1053,Z1053⟩,⟨(R u104 Z2066 104),Z5643,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2956 113),(R Z6499 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3882,Z7450,(R Z273 u38 38)⟩,⟨Z1280,Z5166,Z1280,Z1280⟩,⟨(R u76 Z2287 76),Z5891,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3110,Z6616,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4224 u20 20) u84 84),Z7677,(R u15 Z524 15)⟩,⟨Z1465,(R (R Z5257 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6064,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z6749 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4510,(R Z7796 u118 118),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),(R Z5399 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6246,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3493,Z6880,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R (R Z7246 u82 82) u94 94) u118 118),(R u65 Z62 65)⟩,⟨Z1085,(R (R Z5060 u20 20) u84 84),Z1085,Z1085⟩,⟨(R Z2131 u106 106),(R (R Z5732 u96 96) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,(R (R Z6528 u94 94) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R Z4006 u96 96),Z7575,(R u15 Z308 15)⟩,⟨Z1306,(R (R Z5195 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2343,Z5983,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z6666 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4260,(R Z7700 u94 94),(R u76 Z601 76)⟩,⟨Z1504,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6090,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6790,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4651 u106 106),(R Z7844 u118 118),(R u79 Z754 79)⟩,⟨(R u36 Z1826 36),Z5509,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2775,Z6290,Z2775,Z2775⟩,⟨Z3559,Z6941,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7282 u82 82),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R Z5081 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2162 u10 10),(R Z5819 u106 106),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3036 63),Z6558,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4160,Z7623,(R (R Z379 u24 24) u40 40)⟩,⟨Z1357,(R (R Z5218 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2372 u38 38),Z6008,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3185,Z6686,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z645 79),Z4360,(R Z7731 u94 94),(R u79 Z645 79)⟩,⟨Z1520,(R (R Z5310 u20 20) u84 84),Z1520,Z1520⟩,⟨(R u113 Z2570 113),(R Z6188 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6826,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4694,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5541 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),Z6411,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3614,(R Z6991 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3859,(R Z7344 u94 94),(R u65 Z225 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5116 u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2240,(R Z5843 u106 106),Z2240,Z2240⟩,⟨Z3087,Z6586,Z3087,Z3087⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4192 u20 20) u84 84),Z7647,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1398,(R (R Z5239 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6705,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z695,Z4452,Z7765,Z695⟩,⟨(R Z1627 u24 24),(R Z5356 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6215 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z6845,Z3397,Z3397⟩⟩,⟨⟨Z961,Z4764,Z961,Z961⟩,⟨(R (R u102 Z1975 102) u118 118),Z5580,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6455,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3661,(R Z7190 u82 82),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z7198 u82 82),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z4772 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2004 104),(R Z5591 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),Z6476,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R Z7390 u118 118),(R u65 Z237 65)⟩,⟨Z1256,Z5132,Z1256,Z1256⟩,⟨Z2245,(R Z5852 u106 106),Z2245,Z2245⟩,⟨Z3094,(R Z6594 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4199 u20 20) u84 84),Z7655,(R u65 Z449 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5244 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2475 u40 40),Z6042,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6711 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 Z708 74),Z4482,Z7784,(R u74 Z708 74)⟩,⟨Z1659,(R (R Z5366 u96 96) u106 106),Z1659,Z1659⟩,⟨(R u36 Z2655 36),(R Z6222 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7234 u82 82),(R u65 Z28 65)⟩,⟨Z1064,(R Z4876 u106 106),Z1064,Z1064⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5660 u96 96),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2971,(R Z6510 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u102 Z283 102),Z3903,Z7464,(R u102 Z283 102)⟩,⟨Z1287,(R Z5176 u106 106),Z1287,Z1287⟩,⟨Z2318,Z5956,Z2318,Z2318⟩,⟨Z3115,(R Z6624 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4234 u20 20) u84 84),Z7682,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1491,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6071,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z6755 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4538 u96 96),(R Z7813 u118 118),(R u79 Z743 79)⟩,⟨Z1791,Z5408,Z1791,Z1791⟩,⟨(R u49 Z2718 49),Z6258,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3506,(R (R Z6906 u82 82) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3763,(R Z7253 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1096,(R (R Z5067 u20 20) u84 84),Z1096,Z1096⟩,⟨Z2138,(R Z5739 u96 96),Z2138,Z2138⟩,⟨Z3006,Z6536,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z334 79),Z4032,(R Z7584 u94 94),(R u79 Z334 79)⟩,⟨(R u74 Z1324 74),(R (R Z5202 u20 20) u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2349,Z5990,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6672,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4282,(R Z7719 u94 94),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1509,(R (R Z5298 u20 20) u84 84),Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6098,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6809,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4660 u106 106),(R Z7849 u118 118),(R u15 Z766 15)⟩,⟨(R u36 Z1834 36),(R Z5525 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2806,Z6328,Z2806,Z2806⟩,⟨Z3583,Z6972,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3828,(R Z7287 u82 82),(R u36 Z148 36)⟩,⟨Z1174,Z5087,Z1174,Z1174⟩,⟨Z2214,Z5826,Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6564 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4168,(R Z7632 u118 118),(R u88 Z393 88)⟩,⟨Z1375,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1375,Z1375⟩,⟨(R u102 Z2383 102),Z6015,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3197,Z6692,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),(R Z4395 u106 106),(R Z7739 u118 118),(R u79 Z657 79)⟩,⟨Z1526,(R Z5316 u96 96),Z1526,Z1526⟩,⟨(R u49 Z2598 49),(R Z6196 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R Z6831 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z885 u20 20),Z4712,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,Z5565,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6431,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3619,Z7004,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3686,(R (R Z7216 u82 82) u94 94),(R u1 Z15 1)⟩,⟨Z1025,(R (R Z4780 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u104 Z2013 104),(R Z5604 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),(R Z6487 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z3874,Z7429,Z247⟩,⟨Z1262,(R (R Z5141 u96 96) u106 106),Z1262,Z1262⟩,⟨(R u36 Z2253 36),Z5859,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3099,Z6600,Z3099,Z3099⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4206 u20 20) u84 84),Z7659,(R u76 (R u74 Z488 74) 76)⟩,⟨(R u76 Z1430 76),(R (R Z5250 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2479 u40 40),Z6055,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3239 63),(R Z6720 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,(R Z7789 u118 118),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5370 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R (R Z6227 u82 82) u118 118),Z2678,Z2678⟩,⟨Z3463,Z6873,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R (R Z7238 u82 82) u94 94),(R u65 Z34 65)⟩,⟨Z1074,(R Z4885 u106 106),Z1074,Z1074⟩,⟨Z2096,(R Z5687 u106 106),Z2096,Z2096⟩,⟨Z2979,(R Z6516 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u102 Z288 102),Z3970,(R Z7486 u118 118),(R u102 Z288 102)⟩,⟨Z1292,Z5186,Z1292,Z1292⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨Z3120,Z6655,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4242 u20 20) u84 84),(R Z7687 u118 118),(R u79 Z556 79)⟩,⟨(R Z1495 u94 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),Z6080,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4624 u106 106),Z7833,(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5414,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6274,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z6913 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R Z7260 u82 82),(R u1 Z104 1)⟩,⟨Z1141,(R (R Z5071 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2144,(R Z5746 u96 96),Z2144,Z2144⟩,⟨(R Z3015 u106 106),Z6546,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4124 u20 20) u84 84),Z7594,(R u79 Z344 79)⟩,⟨Z1343,(R (R Z5206 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2355,Z5995,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6678,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4320,(R Z7724 u94 94),(R u76 Z610 76)⟩,⟨Z1513,(R (R Z5302 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R Z6172 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6818 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4672 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z6342 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,Z6981,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3832,(R Z7291 u82 82),Z194⟩,⟨(R u88 Z1218 88),(R Z5108 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,Z5833,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6570,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4174,(R Z7639 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,(R (R Z5230 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2390,Z6020,Z2390,Z2390⟩,⟨Z3202,Z6697,Z3202,Z3202⟩⟩,⟨⟨Z669,Z4408,Z7756,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5333 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6202 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,(R Z6836 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z889,Z4724,Z889,Z889⟩,⟨(R u102 Z1955 102),(R Z5569 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2870,Z6439,Z2870,Z2870⟩,⟨Z3637,Z7028,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7222 u82 82),(R u65 Z20 65)⟩,⟨Z1048,(R Z4788 u96 96),Z1048,Z1048⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5632 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6494 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3879,(R Z7441 u94 94),(R Z270 u38 38)⟩,⟨Z1268,(R Z5145 u96 96),Z1268,Z1268⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨Z3106,Z6611,Z3106,Z3106⟩⟩,⟨⟨(R u74 Z502 74),(R (R (R Z4211 u20 20) u84 84) u96 96),Z7673,(R u74 Z502 74)⟩,⟨Z1452,(R (R Z5254 u20 20) u84 84),Z1452,Z1452⟩,⟨Z2503,(R Z6060 u94 94),Z2503,Z2503⟩,⟨(R u63 Z3247 63),Z6727,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4500,Z7793,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5393,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6232 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3488,Z6877,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R (R Z7243 u82 82) u94 94),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5057 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2108,(R (R Z5725 u96 96) u106 106),Z2108,Z2108⟩,⟨Z2987,(R Z6522 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u102 Z292 102),Z4000,Z7572,(R u102 Z292 102)⟩,⟨Z1299,Z5192,Z1299,Z1299⟩,⟨Z2340,Z5978,Z2340,Z2340⟩,⟨Z3124,Z6662,Z3124,Z3124⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R (R Z4250 u20 20) u84 84),(R Z7693 u94 94),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1501,(R (R Z5289 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6086,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z6782 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),Z4636,Z7839,(R u79 Z751 79)⟩,⟨(R u36 Z1820 36),Z5453,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2755,Z6282,Z2755,Z2755⟩,⟨Z3543,(R Z6935 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7264 u82 82),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z5076,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R Z5752 u96 96),Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6552,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4144,Z7604,(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1350,Z1350⟩,⟨Z2364,Z6000,Z2364,Z2364⟩,⟨Z3175,(R Z6683 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R (R Z7728 u94 94) u118 118),(R u15 Z621 15)⟩,⟨Z1517,(R (R Z5307 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u49 Z2550 49),(R Z6182 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3316 u96 96),Z6823,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z811,Z4684,Z811,Z811⟩,⟨(R Z1894 u38 38),(R Z5537 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6406 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3598,(R Z6988 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3848,Z7338,(R u1 Z201 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5112,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2236,(R Z5840 u106 106),Z2236,Z2236⟩,⟨Z3081,Z6580,Z3081,Z3081⟩⟩,⟨⟨(R u1 Z424 1),Z4186,Z7643,(R u1 Z424 1)⟩,⟨Z1393,(R (R Z5234 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6026,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3224 u118 118),(R Z6702 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z692 u10 10),Z4440,(R Z7761 u118 118),(R Z692 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5341 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6211 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z6842,Z3380,Z3380⟩⟩,⟨⟨(R Z940 u20 20),Z4754,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5576,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6450 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3644,(R Z7034 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7227 u82 82) u94 94),(R u65 Z24 65)⟩,⟨Z1057,(R Z4842 u106 106),Z1057,Z1057⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5652,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6500 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z3883,(R Z7451 u118 118),Z275⟩,⟨Z1282,Z5168,Z1282,Z1282⟩,⟨(R (R Z2289 u100 100) u106 106),Z5915,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3111,Z6618,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4226 u20 20) u84 84) u106 106),Z7678,(R u15 Z531 15)⟩,⟨Z1467,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1467,Z1467⟩,⟨(R u49 Z2515 49),Z6066,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z6751 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4512,Z7807,(R u15 Z737 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5401 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2700,(R Z6250 u94 94),Z2700,Z2700⟩,⟨Z3495,(R Z6881 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3759,(R (R Z7247 u82 82) u94 94),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1086,(R (R Z5061 u20 20) u84 84),Z1086,Z1086⟩,⟨(R Z2133 u106 106),(R (R Z5733 u96 96) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,(R Z6531 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z309 15),Z4020,Z7577,(R u15 Z309 15)⟩,⟨(R Z1311 u10 10),(R (R Z5196 u20 20) u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2344,Z5984,Z2344,Z2344⟩,⟨(R u63 Z3137 63),(R Z6667 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4266,(R Z7701 u94 94),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1505,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2537 113),Z6091,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z6791 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4652 u106 106),Z7845,(R u79 Z757 79)⟩,⟨(R u36 Z1827 36),(R Z5510 u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2776 u38 38),Z6291,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3560,Z6942,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7283 u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z5083,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z5822 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6559,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4161 u106 106),Z7624,(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5220 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u102 Z2376 102),Z6010,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3190,Z6687,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z646 79),Z4368,Z7735,(R u79 Z646 79)⟩,⟨Z1521,(R (R Z5311 u20 20) u84 84),Z1521,Z1521⟩,⟨(R u113 Z2575 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3322,(R Z6827 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4696,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5559 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),Z6412,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3615,Z6992,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3860,(R Z7345 u94 94),(R u65 Z226 65)⟩,⟨Z1235,(R Z5120 u106 106),Z1235,Z1235⟩,⟨Z2241,(R Z5845 u106 106),Z2241,Z2241⟩,⟨Z3089,Z6587,Z3089,Z3089⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4194 u20 20) u84 84),Z7648,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1401,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6706,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z696 u10 10),Z4456,(R Z7766 u118 118),(R Z696 u10 10)⟩,⟨(R Z1628 u24 24),Z5359,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,(R Z6216 u82 82),Z2645,Z2645⟩,⟨Z3399,(R Z6846 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z962,Z4767,Z962,Z962⟩,⟨Z1977,Z5581,Z1977,Z1977⟩,⟨(R u88 Z2903 88),Z6456,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3663,(R (R Z7191 u82 82) u94 94),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34854 ok34854)
