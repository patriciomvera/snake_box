import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1044938474622779440) (lf 57349)) (node (lf 819750800968704134) (lf 138554572242968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 990906280788394124) (lf 101165002383416) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846315731) (lf 7231952413996934955016) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 878297595318222876) (lf 882806689282687032) (lf 9597722763)) (node (lf 1466419) (lf 9150449844055423057960) (lf 1466419) (lf 1466419)) (node (lf 7852499027) (lf 122607492284464) (lf 7852499027) (lf 7852499027)) (node (lf 8255135803) (lf 8560090967907697573900) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 1117012567442522202) (lf 9002956974950468698186) (lf 14161191059)) (node (lf 136352328261814) (lf 1135039059975962682) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 1098976175546335282) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 7896134284241535614992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 909832137216704520) (lf 614467) (lf 614467)) (node (lf 1621361843598295080) (lf 1044957723861254236) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3424565) (lf 1044926379994775590) (lf 3424565) (lf 3424565)))) (node (node (node (lf 873778601320824964) (lf 3285391) (lf 1098987168514752560) (lf 873778601320824964)) (node (lf 10920724719606218145800) (lf 1080959578549895196) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813078204559) (lf 120956211945564) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 846751503984590856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094371930116) (lf 131954482937896) (lf 9002956965054864048184) (lf 1206980094371930116)) (node (lf 7852236857) (lf 7084369475098456277038) (lf 7852236857) (lf 7852236857)) (node (lf 16711950551) (lf 12818677808) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792886373586534460) (lf 8560199054298754662412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838675991) (lf 131951059206160) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 8043744299713359953998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 909835982755938374) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 990895282047385660) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 864776894657298456) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 1099000913752653832) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 6936606350433440595976) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 8560226090190170095654) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 127550597431344) (lf 4765048839)) (node (lf 15772016811) (lf 8265105201110486532124) (lf 15772016811) (lf 15772016811)) (node (lf 16174948559) (lf 860290894061338662) (lf 16174948559) (lf 16174948559)) (node (lf 16577781975) (lf 9003001974662858768392) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 1116999922186387510) (lf 8560226102284798001212) (lf 11745239183)) (node (lf 135802102669479) (lf 1080977171944161326) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1044957721042681906) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 936839991890935846) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 6715371526736136437776) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 1089999768121016514) (lf 1004417079669555274) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522841) (lf 108861584146502) (lf 3522841) (lf 3522841))) (node (node (lf 4362346521) (lf 1116988373152940056) (lf 4362346521) (lf 4362346521)) (node (lf 15638077637) (lf 882810539720867852) (lf 15638077637) (lf 15638077637)) (node (lf 200119438647402) (lf 945837294735736840) (lf 200119438647402) (lf 200119438647402)) (node (lf 3244363) (lf 7674692304856976687146) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 131954482741264) (lf 936846586276347954) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 9150368779262130241576) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151123) (lf 1004403883382341674) (lf 5839151123) (lf 5839151123)) (node (lf 141303956283625) (lf 7674593209172499939340) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 44533509398537) (lf 1135014321366990912) (lf 8560226106682844512324) (lf 44533509398537)) (node (lf 4362543145) (lf 9150512902146787754038) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 122607895412792) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 107762072191024) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875817996) (lf 9150368766067990708240) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738222010417) (lf 630578720997998600) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 1004423677142073424) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 1044956069761974364) (lf 3424553) (lf 3424553))) (node (node (lf 1876137) (lf 131954280759320) (lf 1876137) (lf 1876137)) (node (lf 15772278987) (lf 1044912086343999500) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731804368) (lf 801715503818473480) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3359063) (lf 1098976173398310960) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 909834881834975280) (lf 90119)) (node (lf 1035927981531652230) (lf 6862945485923151052828) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960239304844) (lf 105015978131516) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007157) (lf 7748461248061741924360) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 102816619585683) (lf 8265105207707556298792) (lf 102816619585683) (lf 102816619585683)) (node (lf 186924762103876) (lf 122608163455024) (lf 186924762103876) (lf 186924762103876)) (node (lf 16980598971) (lf 7674674273965792755724) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 1117015865977405536) (lf 9003002014245277368400) (lf 14161436819)) (node (lf 33539064487979) (lf 9150512907644345892928) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 909828289731313720) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 1080981567977472016) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1004417075240370184) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 127556167499880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 6936804525309719674918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 945870276460675120) (lf 4630618117)) (node (lf 101716168335497) (lf 9297978754052024352796) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 127558315311208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138555110105316) (lf 8117450172732132589576) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537279629) (lf 878307492130979886) (lf 1044936275868319800) (lf 10537279629)) (node (lf 169332575797304) (lf 9297978763947629002798) (lf 169332575797304) (lf 169332575797304)) (node (lf 1794139) (lf 134148203995184) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 936825695555420172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159239) (lf 6420169578360718196752) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 9298122896727891165262) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 990900776048754758) (lf 876579) (lf 876579)) (node (lf 3293449) (lf 891820488291565636) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 783718697226534936) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 860278797688422412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 8117197971152999383048) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 9003056034351061729318) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 9002839868166017318962) (lf 13355786375)) (node (lf 1053944579064422538) (lf 1080987066340999196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123709085573265) (lf 1004411579695415334) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306077753) (lf 81373256089612) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 963877535123947578) (lf 8560280145480326545468) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 9150593962542034059310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1098976173398679602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 1098969578476568614) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 8043537100045640073232) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 1135039061855010902) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 1044946177043005514) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 1044946174157324362) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 1008906378532012056) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 891789698409218060) (lf 15637979273) (lf 15637979273)) (node (lf 7449927759) (lf 1098959682066612232) (lf 7449927759) (lf 7449927759)) (node (lf 3457359) (lf 8560226092389193351210) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9731907719) (lf 107213658325016) (lf 1098976173398786098) (lf 9731907719)) (node (lf 855780147877691534) (lf 1080963977401778216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026183699) (lf 891817740988891178) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641238713) (lf 801717702841729036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 720655664502898824) (lf 131955220398115) (lf 9002956971651933814852) (lf 720655664502898824)) (node (lf 8120639529) (lf 1080983769550897206) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 1004413780195098684) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 115458653700144) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020239958028) (lf 9150404794865009737744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788228421268288241696) (lf 860278797419986952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 114362027966544) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 1099005862360285288) (lf 3309867) (lf 3309867))) (node (node (lf 56628540203047) (lf 1008919572671741976) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 122604942622732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731804368) (lf 891787497708060680) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539287) (lf 909828284765110320) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1044942872669356080) (lf 1204357)) (node (lf 57727649128487) (lf 1080956280014962716) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 122608701046852) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 9002839845076273135624) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624500363) (lf 131954482839580) (lf 8560199078488010473528) (lf 13624500363)) (node (lf 102266796662930) (lf 9150566937645734903848) (lf 102266796662930) (lf 102266796662930)) (node (lf 12618104422856248672278) (lf 122608834625584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 9002839847275296391180) (lf 16846119099) (lf 16846119099))) (node (node (lf 10470203538) (lf 1135043458626453624) (lf 8560280157574954451026) (lf 10470203538)) (node (lf 94905178124558541550600218) (lf 8265123235300205346880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600452128) (lf 1044957722250641476) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 1044936278552674360) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1080987065535692816) (lf 221199) (lf 221199)) (node (lf 1876165) (lf 1044940126038065160) (lf 1876165) (lf 1876165)) (node (lf 16712016101) (lf 1099005867393450088) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 9002839861568947552294) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1098992666072973360) (lf 10000375941)) (node (lf 15637881001) (lf 9150422815860589019164) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 134153237594228) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7674755336560062316552) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155205) (lf 1135014320159031342) (lf 8560172059089269456956) (lf 1155205)) (node (lf 65424767508519) (lf 1080966176827719726) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 860290894866645042) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975708) (lf 1044912086612508684) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1261025489527685128) (lf 7600761199080276983824) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4362575901) (lf 1080987069696442446) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 1044957722384859206) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 990899680093896772) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 1008898681950502936) (lf 1826959) (lf 1826959)) (node (lf 13356277897) (lf 105012756086796) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 765693309640589320) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 909820588183650346) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 878294295977984016) (lf 9002857882564526833714) (lf 13356032135)) (node (lf 1548429) (lf 9298275991627431346204) (lf 1548429) (lf 1548429)) (node (lf 16175079633) (lf 1044940128051331110) (lf 16175079633) (lf 16175079633)) (node (lf 13872528070710259417144) (lf 936830095749414924) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 1116999922454822970) (lf 1098981670956924988) (lf 1187857)) (node (lf 1515577) (lf 9298276001523035996206) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 882810542673657912) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 882798995385647146) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 9297915697060171284496) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 1117024663613931610) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 111057922941002) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 990906277163663440) (lf 3440927) (lf 3440927))) (node (node (lf 12953329809) (lf 1008908577555300376) (lf 12953329809) (lf 12953329809)) (node (lf 1908873) (lf 1004413776973873164) (lf 1908873) (lf 1908873)) (node (lf 16175194319) (lf 7305658325498614562824) (lf 16175194319) (lf 16175194319)) (node (lf 3293521) (lf 828760191729549360) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11342585993) (lf 113262784528408) (lf 8117414170323392626744) (lf 11342585993)) (node (lf 35737416622121) (lf 8264979106917989695528) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092909203) (lf 1004423674591936554) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018041) (lf 891789696731316236) (lf 17249018041) (lf 17249018041))) (node (node (lf 936836693155233928) (lf 981902379597906006) (lf 1098986069003436100) (lf 936836693155233928)) (node (lf 66524816023577) (lf 1135039059707527222) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980386013) (lf 1044940129527726140) (lf 16980386013) (lf 16980386013)) (node (lf 8658067521) (lf 134150351650864) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 9150422809263519252496) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 860285394489851912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 990907373118521426) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 7674611237864660615206) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 1008923970718318616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 105014501736486) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 990866690986606600) (lf 7852679219) (lf 7852679219)) (node (lf 3277149) (lf 101162317971504) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 936857579513495600) (lf 1597575)) (node (lf 31339370061833) (lf 6862972507520915324956) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300615) (lf 122609103700042) (lf 114912858300615) (lf 114912858300615)) (node (lf 958565) (lf 7674692286165279014920) (lf 958565) (lf 958565))) (node (node (lf 15944059559941) (lf 878307491728326696) (lf 8560226100085774745656) (lf 15944059559941)) (node (lf 1089973376620322962) (lf 1117024660258488360) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14430134423) (lf 114355585286192) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366077) (lf 7674728317161321299980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 819734300642705424) (lf 1099005860212736104) (lf 1237015)) (node (lf 7010609527555859234970) (lf 9150593972437638709312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305041) (lf 1098986074036666436) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 891816090245054524) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1135039057157390352) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 74774039224328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803241) (lf 6124949611188743929864) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 7674728331454972461094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1613957) (lf 3441021) (lf 1098993765584617520) (lf 1613957)) (node (lf 10994736874783047434250) (lf 1080969474154692636) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 184723389923344) (lf 860285396503117862) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130775) (lf 9002947931467330224136) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 963877534855512118) (lf 7674755365147364638780) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 8265006131814288850990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 936853737799548978) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 828753600833847334) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1261038684137005064) (lf 1080949682139791376) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12953559227) (lf 1135039061318139982) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 1098987168514957382) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 909835986312708166) (lf 3375385) (lf 3375385))) (node (node (lf 2214830097) (lf 819750793317302296) (lf 2214830097) (lf 2214830097)) (node (lf 1908935) (lf 860288693293219852) (lf 1908935) (lf 1908935)) (node (lf 1126030764498567338) (lf 846758102933405704) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293511) (lf 1098971775351783466) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 927848735286345744) (lf 9002902918560800620594) (lf 13745036271621)) (node (lf 26941189316623) (lf 7600842277067709333544) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948497) (lf 1099000915765919782) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554745) (lf 81373256581132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143082815497) (lf 981891934036115520) (lf 9002902928456405270596) (lf 18143082815497)) (node (lf 8120639543) (lf 1080969475899523126) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 1004418177973239864) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 1098971777499824170) (lf 2056415) (lf 2056415))) (node (node (lf 33537051025421) (lf 7895990169053459496976) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 1135043461646352504) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 1099000918181838922) (lf 1876165) (lf 1876165)) (node (lf 3211559) (lf 990907376675291218) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 927847081589604376) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1004418175020449804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 765686706665242632) (lf 16040911055) (lf 16040911055)) (node (lf 3375445) (lf 909824986230177840) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1812045835) (lf 16107724824) (lf 7674728341350577111096) (lf 1812045835)) (node (lf 11215908654132681310224) (lf 7896071247040891846696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1089988771729391762) (lf 122606955888682) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615731) (lf 1044912086343614476) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 1135024762163740707) (lf 9002947965552190685254) (lf 5570453523)) (node (lf 136901614297257) (lf 9298023806540972556346) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 891820491177246788) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 936846588960702514) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 8265006115321614434320) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 860290892048072712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 115455969452114) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326257) (lf 891803990382477350) (lf 3326257) (lf 3326257))) (node (node (lf 100616656707719) (lf 131956428505112) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027366541) (lf 12819005488) (lf 14027366541) (lf 14027366541)) (node (lf 16443662547) (lf 6936777487219280986120) (lf 16443662547) (lf 16443662547)) (node (lf 3440993) (lf 909830483788398640) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 103361341259824) (lf 90117)) (node (lf 1035927981531660455) (lf 1135043453861691416) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114362766885004) (lf 105015709696056) (lf 114362766885004) (lf 114362766885004)) (node (lf 16846315699) (lf 7305739390291907379208) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 9002893914660080746552) (lf 10403029131)) (node (lf 3959873587) (lf 9298023796645367906344) (lf 3959873587) (lf 3959873587)) (node (lf 7852417093) (lf 105015708942384) (lf 7852417093) (lf 7852417093)) (node (lf 16980599027) (lf 801717706734059532) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 1135026961187029027) (lf 9003002010946742485066) (lf 14161207443)) (node (lf 136351858475176) (lf 9298276008120105762874) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 1004413780731969604) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 846777894948012088) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615939724) (lf 8043708236831480463376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 1004413776705437704) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 120953527591004) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506485) (lf 91266713255974) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1044946171204288560) (lf 1089541)) (node (lf 12416524455) (lf 9150368772665060474908) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717199) (lf 122610311659612) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110105330) (lf 9002857859474782650376) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 86321394720907) (lf 1116985074618007587) (lf 8560280143281303289912) (lf 86321394720907)) (node (lf 1387172460931514418) (lf 8264961095818015064110) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 2040023) (lf 7248535600) (lf 2040023) (lf 2040023)) (node (lf 139105067245789) (lf 7748569336651822268428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 1116971880478343184) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 8265105228598277226574) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 936857586962661446) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 1044938477575929916) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 1008892084880637976) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 105013293711372) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 7231754255613330292744) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 936839989206581286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 1099005860212703280) (lf 9597689991)) (node (lf 12550758539) (lf 8265123215508996046876) (lf 12550758539) (lf 12550758539)) (node (lf 14027448465) (lf 1004406082137194534) (lf 14027448465) (lf 14027448465)) (node (lf 16577781943) (lf 9003056017858387312648) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 1135014320695902262) (lf 936852083834486844) (lf 13892722831)) (node (lf 100617327796375) (lf 1080981569990737966) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 105015306715186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 945847191145693222) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 6862945479326081286160) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 1080987070233313366) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 945866978798223434) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1098987170662613062) (lf 3375389) (lf 3375389))) (node (node (lf 6509830169) (lf 1135002771930857496) (lf 6509830169) (lf 6509830169)) (node (lf 14027366537) (lf 882782499154460684) (lf 14027366537) (lf 14027366537)) (node (lf 1639378441399517284) (lf 990873291009523720) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 9002857878166480322602) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061028098481635332) (lf 1116999919636250640) (lf 9002947954557074407474) (lf 9740061028098481635332)) (node (lf 131403384971431) (lf 9297942731852075089960) (lf 131403384971431) (lf 131403384971431)) (node (lf 7718264915) (lf 1004406082405629994) (lf 7718264915) (lf 7718264915)) (node (lf 17249018101) (lf 8560036924712169029644) (lf 17249018101) (lf 17249018101))) (node (node (lf 44533509529617) (lf 963883583041880142) (lf 936856481880997956) (lf 44533509529617)) (node (lf 4362543129) (lf 8265105215404137693238) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 1098983324787834936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958111) (lf 108861583835184) (lf 1958111) (lf 1958111))) (node (node (lf 10478164998020239958042) (lf 9297942718657935556624) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221944865) (lf 1004379691844468744) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040927463) (lf 1044949475577888848) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 120956212052060) (lf 3162411) (lf 3162411))) (node (node (lf 15302197380) (lf 1116998268757737496) (lf 15302197380) (lf 15302197380)) (node (lf 13893197963) (lf 1044957718492545036) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541480) (lf 828737101985349640) (lf 140753663541480) (lf 140753663541480)) (node (lf 3408215) (lf 846777889042399280) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 936856480001851440) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 122608164175932) (lf 1695823) (lf 1695823)) (node (lf 8121131123) (lf 8117396129536604045320) (lf 8121131123) (lf 8121131123))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 133603213631667) (lf 1080981569588084776) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 107764957872176) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 8117396131735627300876) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 1044949470007853136) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 8043744292016778559552) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 1004423676336767044) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 936849887495585848) (lf 17248821441) (lf 17248821441))) (node (node (lf 270359) (lf 8265123208911926280208) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 1004418174752014344) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 127550597431391) (lf 15638257833) (lf 15638257833)) (node (lf 3506487) (lf 7231952430489609371686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 990906273405468720) (lf 9463472261)) (node (lf 128105521160359) (lf 7084387479601361141788) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 12819005548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 981891932828155950) (lf 9003056044246666379320) (lf 10537279629)) (node (lf 1499191) (lf 7084387489496965791790) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 134155384815664) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 9002947933666353479692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 6715317483540607893520) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 8265123242996786741326) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 1004423676470984774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 909834886801080388) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 819747494782369816) (lf 1237135) (lf 1237135)) (node (lf 14027382981) (lf 1004393985764278284) (lf 14027382981) (lf 14027382981)) (node (lf 7449960523) (lf 8559919828922833928200) (lf 7449960523) (lf 7449960523)) (node (lf 3260741) (lf 828755793683021866) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 138551552344099) (lf 7231970451485188653106) (lf 11208351879)) (node (lf 1548459) (lf 9298167905236374257692) (lf 1548459) (lf 1548459)) (node (lf 1843409) (lf 909832139229970470) (lf 1843409) (lf 1843409)) (node (lf 70926621024313) (lf 828743704692326412) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 13892706439) (lf 981891933633462330) (lf 9003002003250161090620) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 9298167915131978907694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 93468420866090) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 8264898028930557345808) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 1080987070501748826) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1044946171204460618) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 111060607402058) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 131953609588760) (lf 10805813393) (lf 10805813393)) (node (lf 1908945) (lf 1004411577950584844) (lf 1908945) (lf 1908945)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119)) (node (lf 3178833) (lf 936842188229836842) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11342520455) (lf 107214597963800) (lf 7231970454783723536440) (lf 11342520455)) (node (lf 1071961176664260774) (lf 9150404808059149271080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 909832139498405930) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114361) (lf 828739301008605196) (lf 16712114361) (lf 16712114361))) (node (node (lf 7674566190327676371080) (lf 131955221356622) (lf 8560280149878373056580) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 1080987068085829686) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 936853738470637628) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 120956211920944) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 9297978747454954586128) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288176160) (lf 860280996443275272) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 114356457824336) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 134150351650924) (lf 3326251) (lf 3326251))) (node (node (lf 88858040197222780681601030) (lf 131955220398104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027415749) (lf 1098983321835044876) (lf 14027415749) (lf 14027415749)) (node (lf 140753663492304) (lf 909801896485978120) (lf 140753663492304) (lf 140753663492304)) (node (lf 3359067) (lf 936849882931986480) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 107759387836464) (lf 1597573)) (node (lf 31338833174537) (lf 9150341751067296202780) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 108861584040006) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131109) (lf 7231970428395444469768) (lf 8121131109) (lf 8121131109))) (node (node (lf 7453250302387237781643) (lf 1116999920441557020) (lf 9002920936257845018680) (lf 7453250302387237781643)) (node (lf 133053390700723) (lf 1080987067146305576) (lf 133053390700723) (lf 133053390700723)) (node (lf 12618104422856248573974) (lf 111063492804656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 7674692288364302270476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10000416900) (lf 702640708586242064) (lf 1044950569519480914) (lf 10000416900)) (node (lf 103916399648939) (lf 1080983770221985856) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 107764958199876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 101165002752056) (lf 3195139) (lf 3195139))) (node (node (lf 778267) (lf 9150593946049359642640) (lf 778267) (lf 778267)) (node (lf 1613957) (lf 1044909887320743944) (lf 1613957) (lf 1613957)) (node (lf 136904835899561) (lf 134148204101727) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 7674692302657953431590) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3219847) (lf 990907372917112880) (lf 1155205)) (node (lf 15637749897) (lf 9297996768450533867548) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412305) (lf 134155385077876) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 8117504215927661133832) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286285) (lf 878304194132918326) (lf 9002893916859104002108) (lf 1286285)) (node (lf 93694038668630720082395158) (lf 9150422825756193669166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 1004406082942500914) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 9003056020057410568204) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1261038684137005078) (lf 7895909104260166680592) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389140541) (lf 9150593980134220103758) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 108864469827654) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 1044942875622441028) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 131952669949976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712327) (lf 122604942131212) (lf 1712327) (lf 1712327)) (node (lf 16846250187) (lf 81372987654152) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 936842186350526506) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 878301992559493136) (lf 7674728338052042227762) (lf 7305658333200028598407)) (node (lf 12617859212) (lf 6715398561528040243240) (lf 12617859212) (lf 12617859212)) (node (lf 15101206673) (lf 105014501408806) (lf 15101206673) (lf 15101206673)) (node (lf 13872528070710125199416) (lf 945837295004172300) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 26939175854093) (lf 1135014320964337722) (lf 7453376426261984362564) (lf 26939175854093)) (node (lf 4362543159) (lf 1080966177364590646) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 891817741928415288) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 936842190914191402) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 6715398548333900709904) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1135039062123446362) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 122609103372362) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 1044949472692207696) (lf 3490079) (lf 3490079))) (node (node (lf 15100813457) (lf 131953878056984) (lf 15100813457) (lf 15100813457)) (node (lf 1044949476048404616) (lf 936853735249412108) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175194287) (lf 7748380183268449107976) (lf 16175194287) (lf 16175194287)) (node (lf 3342673) (lf 846774590507466800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 756683911430455428) (lf 117660831105048) (lf 8560136028093227171896) (lf 756683911430455428)) (node (lf 26941189333009) (lf 1080966176425066536) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361344659) (lf 1044940128319766570) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712016057) (lf 909804095509233676) (lf 16712016057) (lf 16712016057))) (node (node (lf 936836693155217544) (lf 1008923977362178134) (lf 7674755370644922777670) (lf 936836693155217544)) (node (lf 66524279021593) (lf 7896071256936496496698) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101304989) (lf 1044957721713770556) (lf 15101304989) (lf 15101304989)) (node (lf 8658034785) (lf 828760197903614002) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 9297996761853464100880) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151800) (lf 1004400582565707784) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 1004423677276291154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 828753594659766310) (lf 3211569) (lf 3211569))) (node (node (lf 100617059377319) (lf 1008926169741606936) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713357) (lf 122606687780902) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 1044909887320358920) (lf 7718199347) (lf 7718199347)) (node (lf 3318163) (lf 1098979471933243440) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 990900775847247920) (lf 1204363)) (node (lf 57728186064937) (lf 7084333436405832597532) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300559) (lf 114359142178896) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 7748479262460251439112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206973497100812292) (lf 981891932425502760) (lf 936849884811231288) (lf 1206973497100812292)) (node (lf 4094107699) (lf 1135039058768003112) (lf 4094107699) (lf 4094107699)) (node (lf 135804116164759) (lf 120959097602096) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329235005) (lf 7674737324360576057356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910035) (lf 837748699420622864) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029098) (lf 9298167925027583557696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 1098986069003329604) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 909830488754569276) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 9298275985030361579536) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 122604674187272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145129) (lf 6272523563778688778248) (lf 16175145129) (lf 16175145129)) (node (lf 3408193) (lf 8560172046994641551398) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1044956066809086000) (lf 1105927)) (node (lf 10994736881380117200906) (lf 9298023790048298139676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184724396580880) (lf 1004400584578973734) (lf 184724396580880) (lf 184724396580880)) (node (lf 16712130743) (lf 8117513223126915891208) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 981891933365026870) (lf 8560199080687033729084) (lf 5301985295)) (node (lf 101717107957927) (lf 1080969475362652206) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 936846585403932722) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 846767999343362086) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269787) (lf 9150287701274697891856) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 8265123247394833252438) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 936857584076980294) (lf 3408153) (lf 3408153))) (node (node (lf 4362346525) (lf 837765192095219736) (lf 4362346525) (lf 4362346525)) (node (lf 1630345) (lf 1004403881369075724) (lf 1630345) (lf 1630345)) (node (lf 1639378441399517284) (lf 882786899952435208) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342663) (lf 9002812842170206535722) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541666230281) (lf 963877532305375248) (lf 8117477217419641045042) (lf 22541666230281)) (node (lf 61026184060967) (lf 7895990182247599030312) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 105014769352746) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 1098959682335047692) (lf 16712130793) (lf 16712130793))) (node (node (lf 26939175837705) (lf 1008913531800387648) (lf 7674755369545411149892) (lf 26939175837705)) (node (lf 35737953558553) (lf 9150449851752004452406) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1004423675531460664) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 97866467393584) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477261) (lf 8043564121643404345360) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564855) (lf 122604942254092) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 945870277333106768) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 1044950572203835474) (lf 3227943) (lf 3227943))) (node (node (lf 352291) (lf 963875879145439256) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 990868890211549196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 6789167505832317108232) (lf 16040911023) (lf 16040911023)) (node (lf 3391829) (lf 936846584397054000) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2885787659) (lf 136352529055768) (lf 7748515317645549535288) (lf 2885787659)) (node (lf 1369129474381430824) (lf 8043645199630836695080) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1089990970752647314) (lf 1098971775352168490) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615723) (lf 76973062094860) (lf 8389615723) (lf 8389615723))) (node (node (lf 10134659219) (lf 1135024766928781398) (lf 8560226109981379395658) (lf 10134659219)) (node (lf 136902151184553) (lf 1080987068354265146) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826911) (lf 891820484734795844) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 945853788215459890) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730837) (lf 1080969473349386256) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 882810539452432392) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760168) (lf 122609640243282) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3162419) (lf 909818389160394790) (lf 3162419) (lf 3162419))) (node (node (lf 127005875314855) (lf 1117015860944044056) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832771213) (lf 14966489136) (lf 14832771213) (lf 14832771213)) (node (lf 16443662515) (lf 7674647250169005228040) (lf 16443662515) (lf 16443662515)) (node (lf 3473761) (lf 936852081955274800) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 1098981670956531760) (lf 286725)) (node (lf 1035923583082487942) (lf 6420223628153316507676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120960239353996) (lf 101165002645560) (lf 120960239353996) (lf 120960239353996)) (node (lf 16309182643) (lf 7453313342881852227592) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 3691405331) (lf 1080977171541508136) (lf 3691405331) (lf 3691405331)) (node (lf 7852499013) (lf 122607894986800) (lf 7852499013) (lf 7852499013)) (node (lf 16980599019) (lf 9002812825677532119052) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1135026965952036954) (lf 9002956978249003581520) (lf 12013756563)) (node (lf 136352328261800) (lf 7896134310629814681664) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843423) (lf 936856481008582724) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 882806691967041592) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 1080977169930895376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 936853734980976648) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 122610311331932) (lf 16175145191) (lf 16175145191)) (node (lf 3359031) (lf 1098969576328527910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3252619) (lf 111057922768944) (lf 872488965)) (node (lf 11342766217) (lf 9297942725255005323292) (lf 11342766217) (lf 11342766217)) (node (lf 131405532684431) (lf 127556167827560) (lf 131405532684431) (lf 131405532684431)) (node (lf 136355885498596) (lf 7674728314962298044424) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537246859) (lf 1116985074618228776) (lf 990893080339775544) (lf 10537246859)) (node (lf 1387172460931514418) (lf 1080963977804431406) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 2040033) (lf 14966161456) (lf 2040033) (lf 2040033)) (node (lf 139105067245757) (lf 8117504218126684389388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 1134986279256260624) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 1080981572138221646) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 936857580520210502) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 103364026007612) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 131951864545304) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 81373256474636) (lf 15503909063) (lf 15503909063)) (node (lf 8255283307) (lf 7305541231908302716936) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 9002947947960004640806) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 134148204101680) (lf 10134560903)) (node (lf 15772115115) (lf 1080983767806066716) (lf 15772115115) (lf 15772115115)) (node (lf 16174948559) (lf 882810541465698342) (lf 16174948559) (lf 16174948559)) (node (lf 16577650871) (lf 747678911399510028) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 878307492936286266) (lf 9002947960054632546364) (lf 11745222795)) (node (lf 135801968320663) (lf 1080983769014026286) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 122607492759602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 1044926382948024358) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 7084306408210998558736) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 9150593984532266614870) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1004418179181199434) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 936859783100235850) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 864791188308672536) (lf 4362346513) (lf 4362346513)) (node (lf 1908933) (lf 1004410478438940684) (lf 1908933) (lf 1908933)) (node (lf 200119438647396) (lf 1044916486538067976) (lf 200119438647396) (lf 200119438647396)) (node (lf 3342667) (lf 7305793452179133595690) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061028098951421958) (lf 1135014318145765392) (lf 9003001997752602951730) (lf 9740061028098951421958)) (node (lf 131403384971407) (lf 7084369471799921393704) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 882810541734133802) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956283577) (lf 7674611223571009454092) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 82209907429036952849072140) (lf 981897981551394894) (lf 9002947964452679057476) (lf 82209907429036952849072140)) (node (lf 8120705081) (lf 1080981570527608886) (lf 8120705081) (lf 8120705081)) (node (lf 15101305051) (lf 1099000916973879352) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 111060607123504) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 7084369458605781860368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 70922862567473) (lf 105013293678600) (lf 70922862567473) (lf 70922862567473)) (node (lf 16577798375) (lf 1044949469739343952) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 1098999265290518620) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 1135012667535654936) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 105012756578316) (lf 15772377291) (lf 15772377291)) (node (lf 132507124957392) (lf 846751500763267080) (lf 132507124957392) (lf 132507124957392)) (node (lf 3424599) (lf 882806686598234160) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 945863679390810160) (lf 1106053)) (node (lf 31339370061863) (lf 7895963154052764991516) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 107764958527556) (lf 44535523139655) (lf 44535523139655)) (node (lf 958579) (lf 8560117987306438590472) (lf 958579) (lf 958579))) (node (node (lf 11476885643) (lf 981891931620196380) (lf 7748542339243313807416) (lf 11476885643)) (node (lf 133602945163411) (lf 9298122875837170237480) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 107758515421232) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 136355549569144) (lf 9003056057440805912656) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 8265105220901695832128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 1044942878508122180) (lf 1843297) (lf 1843297)) (node (lf 9482761497348356702400) (lf 945857086750343224) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778273) (lf 1080983767000760336) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 990866691188293640) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 127558314983528) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 7674674288259443916838) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 1044949469739221040) (lf 10000343173)) (node (lf 128104447402121) (lf 8264979100320919928860) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 9932996703) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147495) (lf 9002893888271801679880) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 1008913530592428078) (lf 1098979471933669432) (lf 1187981)) (node (lf 31339772796967) (lf 8043618181331607306286) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 860288695843356722) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224522429) (lf 9002956940865608237068) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429905047) (lf 6862891436130552741904) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 1080983771161509966) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 936856484565352516) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 837761893560287256) (lf 1826967) (lf 1826967)) (node (lf 1630405) (lf 860280996711710732) (lf 1630405) (lf 1630405)) (node (lf 7181262891) (lf 630578721870413832) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 846770192460939306) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 107212047581200) (lf 7674692309255023198258) (lf 13355835527)) (node (lf 1400973) (lf 1117024659453181980) (lf 1400973) (lf 1400973)) (node (lf 1974481) (lf 990896932522786854) (lf 1974481) (lf 1974481)) (node (lf 13872528070710259515448) (lf 846758103201841164) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 1008913531397734458) (lf 1044938474891575356) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 1117024660661141550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 860290895269298232) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 828755799857102890) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 1080956279209656336) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 9150593986731289870426) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 1044957722653294666) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1098989369685868618) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 1116992771199516696) (lf 12953329821) (lf 12953329821)) (node (lf 1712265) (lf 909832137485139980) (lf 1712265) (lf 1712265)) (node (lf 16175194347) (lf 6936723444023752441864) (lf 16175194347) (lf 16175194347)) (node (lf 3211601) (lf 9002947950159027896362) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9731907717) (lf 107214866432024) (lf 7674692312553558081592) (lf 9731907717)) (node (lf 1071961176664260750) (lf 9297978760649094119464) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 936853737262678058) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018089) (lf 846753699786522636) (lf 17249018089) (lf 17249018089))) (node (node (lf 936828446616682632) (lf 1117005970372755534) (lf 1044942872938086468) (lf 936828446616682632)) (node (lf 35737953443865) (lf 9150593966940080570422) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 936852082962071612) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 127553281785904) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 7084387473004291375120) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268019740704) (lf 105012487651336) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 122609506025552) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 6789167522324991524902) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952419553314) (lf 1117005965339246616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771275) (lf 1098955282677751820) (lf 14832771275) (lf 14832771275)) (node (lf 1990771) (lf 936823494652854280) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 990893079265738800) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1098986069003108400) (lf 1138823)) (node (lf 57728185999399) (lf 9297915703657241051164) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 122608835264582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 991349) (lf 7305757404690416893960) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 7748569360841078079544) (lf 1155085)) (node (lf 133053122240658) (lf 9150593959243499175976) (lf 133053122240658) (lf 133053122240658)) (node (lf 14430134471) (lf 122609103093808) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 8560136003903971360780) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 756683904919994384) (lf 9003056058540317540434) (lf 85771907383428)) (node (lf 138001394393259) (lf 9298140903429819285568) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 107759388057668) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 1098979474081218616) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 9298167898639304491024) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 1044957718224109576) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 134155384815724) (lf 15638241449) (lf 15638241449)) (node (lf 3506491) (lf 8560136018197622521894) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3391869) (lf 1044950569250865200) (lf 1220741)) (node (lf 1044936279962468488) (lf 7600923335263932383260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 860280998456541222) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712130803) (lf 8560226073697495678984) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 878307492667850806) (lf 7674737350748855124028) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 9297996778346138517550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 882810542271004722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 1098955282677858316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1261038683667218440) (lf 8043483056850111528976) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311901) (lf 9298167932724164952142) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 108858899685446) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 107762072518724) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1116985074618007576) (lf 1318945) (lf 1318945)) (node (lf 15638077639) (lf 860285394758287372) (lf 15638077639) (lf 15638077639)) (node (lf 16846250155) (lf 801722106659618824) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 1044928579018031146) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 878304191582781456) (lf 9002893911361545863218) (lf 1122313)) (node (lf 1433647) (lf 6862972514117985091624) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 122606687453222) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554793) (lf 990873291277959180) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26939175854089) (lf 927848738507571264) (lf 7674737355146901635140) (lf 26939175854089)) (node (lf 3825655849) (lf 7600923349557583544374) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 1004413779926663224) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 1044928581971279914) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 6862972500923845558288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 1117024664016584800) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1098989372571549770) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 114359142285392) (lf 3522847) (lf 3522847))) (node (node (lf 15101075617) (lf 1116994970222805016) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 936825694683004940) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 747672312182259720) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 882803388063301680) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 119859854393368) (lf 846777892263657528) (lf 1138699)) (node (lf 35737416622097) (lf 9150422822457658785832) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089990970954113218) (lf 1044957720505810986) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360888) (lf 936825693676109836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 131955758227542) (lf 8560226107782356140102) (lf 1204243)) (node (lf 106115288719529) (lf 8265006138411358617658) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103322218653) (lf 122608163848252) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 846774596413128754) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 7600923328666862616592) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 860288693024784392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1044950569250971730) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 846767993437683750) (lf 3244337) (lf 3244337))) (node (node (lf 96218610196615) (lf 1117012562409111576) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722061) (lf 105014770171946) (lf 14832722061) (lf 14832722061)) (node (lf 16577896691) (lf 74774038839304) (lf 16577896691) (lf 16577896691)) (node (lf 3375457) (lf 882808885621522480) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1044943972181000240) (lf 1597579)) (node (lf 57727649128457) (lf 7895990175650529263644) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967751) (lf 122609506353232) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028069) (lf 8117414143935113560072) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094371930122) (lf 131952669949987) (lf 9002947957855609290808) (lf 1206980094371930122)) (node (lf 7852204083) (lf 9298275998224501112872) (lf 7852204083) (lf 7852204083)) (node (lf 9076798001593970114710) (lf 122610311200816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 8560181039900245147660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910023) (lf 864770297587499024) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029082) (lf 1117024661869101120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 1099000917779185732) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 936852086518841404) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 756690501989793816) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 1098983321566609416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016041) (lf 630578717843881992) (lf 16712016041) (lf 16712016041)) (node (lf 3440961) (lf 7674737338654227218470) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 120953527566384) (lf 2617319431)) (node (lf 12550791339) (lf 1080977170736201756) (lf 12550791339) (lf 12550791339)) (node (lf 1712335) (lf 860288695038050342) (lf 1712335) (lf 1712335)) (node (lf 16577880279) (lf 8560235080896750436360) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 1008913531129298998) (lf 9002920938456868274236) (lf 9731956875)) (node (lf 135802102669491) (lf 9150449847353957941294) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1004423675128807474) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 882796796362391590) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 1080983771698380886) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 936859785985917002) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 945864783331737670) (lf 3424537) (lf 3424537))) (node (node (lf 6509830173) (lf 864786790262095896) (lf 6509830173) (lf 6509830173)) (node (lf 15637995657) (lf 846753702135431180) (lf 15637995657) (lf 15637995657)) (node (lf 1639378441399517284) (lf 909808497716707336) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 7231952432688632627242) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79790579942186610048679940) (lf 981891930814890000) (lf 9002920932959310135346) (lf 79790579942186610048679940)) (node (lf 91277957943850287122169870) (lf 8264925063722461151272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107619411) (lf 860285396771553322) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 747674507178983436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 44531361882121) (lf 131954483134528) (lf 8117477227315245695044) (lf 44531361882121)) (node (lf 66524816023607) (lf 9298023804341949300790) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1044957721445335096) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 101165002326064) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 8264925050528321617936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 12819005535) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 990906280049344592) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 115458653913170) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 981890277923356696) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1004423672578670604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 6936741458422261956616) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 1044932977064558640) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5033271307) (lf 138551552344088) (lf 8117450199120411656248) (lf 5033271307)) (node (lf 1369121227842846736) (lf 8265006128515753967656) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8929206034056095482002) (lf 1099000916034355242) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 1098955282677366796) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 1008926176385433690) (lf 9002947967751213940810) (lf 10403094675)) (node (lf 105565532897448) (lf 9298167921729048674362) (lf 105565532897448) (lf 105565532897448)) (node (lf 794719) (lf 1004411581708681284) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 1044932980017791026) (lf 17249050849) (lf 17249050849))) (node (node (lf 6936696433977169445004) (lf 9150449830861283524624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 882780300131205128) (lf 565315) (lf 565315)) (node (lf 13282196222757368004648) (lf 1099000918718709842) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375413) (lf 936839987327270950) (lf 3375413) (lf 3375413))) (node (node (lf 100617059360903) (lf 1135030259721961496) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832672909) (lf 105015307042866) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 9002812823478508863496) (lf 16577880275) (lf 16577880275)) (node (lf 3490145) (lf 945859281344233520) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3228003) (lf 891820483057057840) (lf 548869)) (node (lf 1035927981128999046) (lf 6715371533333206204444) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120959836651660) (lf 122607895740472) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056519836713138) (lf 7674674271766769500168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 878307490923020316) (lf 8117459206319666413624) (lf 13624254603)) (node (lf 92487031319406406267060242) (lf 9150512894450206359592) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 186924762103890) (lf 105015977410608) (lf 186924762103890) (lf 186924762103890)) (node (lf 16980599003) (lf 7231952416195958210572) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 131956429316192) (lf 990906274479308880) (lf 14161240211)) (node (lf 1531963) (lf 1080977173152120896) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 945863686705791044) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 891813891221798968) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615890572) (lf 9298086833846011674640) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 936823495659749384) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 1099000919389798492) (lf 16712016103) (lf 16712016103)) (node (lf 3408183) (lf 9002812839971183280166) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 1098989367538040880) (lf 4630585349)) (node (lf 15637749927) (lf 1080963976596471836) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 127553281785951) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554908754148) (lf 7748515291257270468616) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1155211) (lf 878301994572759086) (lf 9003002001051137835064) (lf 1155211)) (node (lf 169332575797298) (lf 9150404811357684154414) (lf 169332575797298) (lf 169332575797298)) (node (lf 16644833494) (lf 134153237332016) (lf 16644833494) (lf 16644833494)) (node (lf 139105067049149) (lf 8560226075896518934540) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 6198808649475800924176) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 9150548944137946316878) (lf 35738222026781) (lf 35738222026781)) (node (lf 876611) (lf 945864779774967878) (lf 876611) (lf 876611)) (node (lf 3227913) (lf 1098981673104474172) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 1116978477548142616) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 122605479755788) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 7674476113383164837896) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 8560235097389424853030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 7674674294856513683506) (lf 11208302727)) (node (lf 102816082649227) (lf 9298140883638609985564) (lf 102816082649227) (lf 102816082649227)) (node (lf 132506252353743) (lf 1004410480183771174) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 765693309909024780) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 927848738104918074) (lf 8560235109484052758588) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1080987067548958766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1098976173398417458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 91269398102054) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 7895963147455695224848) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 9298167937122211463254) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 990902975072010314) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 945866982354993226) (lf 3440925) (lf 3440925))) (node (node (lf 6509830161) (lf 927841584031383576) (lf 6509830161) (lf 6509830161)) (node (lf 1613961) (lf 891817738975625228) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 81372988145672) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 7674728333653995716650) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061028098951421956) (lf 107212852920344) (lf 9003056040948131495986) (lf 9740061028098951421956)) (node (lf 131403384938639) (lf 8264961092519480180776) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 1004410480452206634) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114409) (lf 8560054939110678544396) (lf 16712114409) (lf 16712114409))) (node (node (lf 82209907429036952849072136) (lf 1008919579315667022) (lf 8560235113882099269700) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 8265123229802647207990) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 882810542942093372) (lf 139103322218715) (lf 139103322218715)) (node (lf 1827007) (lf 114359142055984) (lf 1827007) (lf 1827007))) (node (node (lf 10478164998020038606860) (lf 1080963975791165456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 96716463925156082222497824) (lf 122605479723016) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257831) (lf 1044957723055947856) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 127553281818728) (lf 3244331) (lf 3244331))) (node (node (lf 30239724216359) (lf 963883575726948376) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 76973062479884) (lf 14698504331) (lf 14698504331)) (node (lf 140753663541456) (lf 882780298319101960) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490135) (lf 891813885987192880) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 990899676335603760) (lf 1138821)) (node (lf 26940786663433) (lf 8264898035527627112476) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806795) (lf 107762072412228) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389599349) (lf 828737105475076104) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624369291) (lf 1008913529384468508) (lf 8117477220718175928376) (lf 13624369291)) (node (lf 133603213598867) (lf 1080983768611373096) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 108864469516336) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 828739304498331660) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 138554572824700) (lf 1098992666073202768) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 1080981571198697536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695248) (lf 1044942872669577284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 990893083024130104) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 9298140877041540218896) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 1004423672310235144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 1099005860212703327) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 828753598149492774) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3539321) (lf 114356457701424) (lf 1122437)) (node (lf 12416524425) (lf 1080966175619760156) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092016033906830) (lf 14966489196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 131954482987054) (lf 7674728343549600366652) (lf 10537246853)) (node (lf 31339772698647) (lf 8264979110216524578862) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 1004403883919212594) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664395965) (lf 8560280119092047478796) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345598984) (lf 7084252365015470014480) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 9298140911126400680014) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 945863683820109892) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 864783491727163416) (lf 1564815) (lf 1564815)) (node (lf 15637995717) (lf 1004396184787566604) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 747678911131074568) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 882798990016774186) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 8560136024794692288562) (lf 11208417415)) (node (lf 12684976269) (lf 1135039057962696732) (lf 12684976269) (lf 12684976269)) (node (lf 1712273) (lf 1004423674323501094) (lf 1712273) (lf 1712273)) (node (lf 13872496543863466164280) (lf 882786900220870668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 131954483085370) (lf 9003056046445689634876) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1135039059170656302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1004406083345154104) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 846770198366617642) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 9150341744470226436112) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 9298167939321234718810) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 111063493083210) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 945870280889876560) (lf 3408159) (lf 3408159))) (node (node (lf 15100813469) (lf 864793387331960856) (lf 15100813469) (lf 15100813469)) (node (lf 15638077577) (lf 909804096918732812) (lf 15638077577) (lf 15638077577)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 9003001993354556440618) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11342520453) (lf 107215269134360) (lf 7748479288848530505784) (lf 11342520453)) (node (lf 1071961176664227982) (lf 7084387486198430908456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 1004418177033715754) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956185273) (lf 882782497342357516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 936836693155233932) (lf 1135020368882270286) (lf 9003056050843736145988) (lf 936836693155233932)) (node (lf 66524816023593) (lf 1117024661198012470) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 1004423675799896124) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 9932996656) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 1080966174814453776) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171361) (lf 122604673695752) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 1098992666073096272) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 7231889380094826070054) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 981902372551442456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 1099000914021089292) (lf 14027415693) (lf 14027415693)) (node (lf 7852679251) (lf 945830694041813000) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 1044936275599491120) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 909835981346619440) (lf 1204359)) (node (lf 57727112241161) (lf 6715398554930970476572) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 111060607295562) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1024117) (lf 7453331357280361742344) (lf 1024117) (lf 1024117))) (node (node (lf 15944059559947) (lf 878301994170105896) (lf 8117504242315940200504) (lf 15944059559947)) (node (lf 133053390676114) (lf 9298167911833444024360) (lf 133053390676114) (lf 133053390676114)) (node (lf 16577650899) (lf 114362027737136) (lf 16577650899) (lf 16577650899)) (node (lf 68727329366109) (lf 9002857861673805905932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10470203524) (lf 783705503086870544) (lf 9003056064037875679324) (lf 10470203524)) (node (lf 102816351084699) (lf 1080987068756918336) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450596896) (lf 122608700719172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227907) (lf 882808890990297148) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614215221262) (lf 1117024658647875600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 105012488142856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 666609719791681544) (lf 16712081641) (lf 16712081641)) (node (lf 3350935) (lf 9002857875967457067046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 115455969345584) (lf 13221666949)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076880) (lf 105014500917286) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130791) (lf 936823496532164616) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 927848737836482614) (lf 9002902924058358759484) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1004410480989077554) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 91269397610534) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10330428900450345598984) (lf 8264843985735028801552) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 1117024662808625230) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 122608834936902) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 1098986071150985284) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 1134999473395925016) (lf 2214830105) (lf 2214830105)) (node (lf 14027382921) (lf 1004400582834143244) (lf 14027382921) (lf 14027382921)) (node (lf 15772246187) (lf 828743704423890952) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 93465736511530) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 8117459203021131530290) (lf 13745036271623)) (node (lf 26941189349415) (lf 7084333443002902364200) (lf 26941189349415) (lf 26941189349415)) (node (lf 16175079633) (lf 1098983323579875366) (lf 16175079633) (lf 16175079633)) (node (lf 16712130805) (lf 1044916486806503436) (lf 16712130805) (lf 16712130805))) (node (node (lf 44533509398543) (lf 963877535526600768) (lf 891820485607211076) (lf 44533509398543)) (node (lf 3825655833) (lf 8265006136212335362102) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 936849883938816056) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 93468421357610) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 7084333429808762830864) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1135039062526099552) (lf 1581247) (lf 1581247)) (node (lf 2007269) (lf 1098989367538212938) (lf 2007269) (lf 2007269)) (node (lf 3162407) (lf 1098992668220751952) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453062800) (lf 1135009369000722456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519692063694914) (lf 945832893937762316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 891810587452260400) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1006739467) (lf 123158389325848) (lf 9002857885863061717048) (lf 1006739467)) (node (lf 35737416572945) (lf 9297996775047603634216) (lf 35737416572945) (lf 35737416572945)) (node (lf 981902380672499858) (lf 105014769844266) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056315) (lf 990868890009862156) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 1117010368419266646) (lf 936857581392625734) (lf 5570256915)) (node (lf 136902151184567) (lf 1080969476167958586) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 1099000917242314812) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 882803393432158258) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386137229) (lf 7896071233846752313360) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 1004403881100640264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361843598311524) (lf 1044957723190165586) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309873) (lf 882796790993518630) (lf 3309873) (lf 3309873))) (node (node (lf 127005338443943) (lf 1135026961187029016) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832771269) (lf 122606956216362) (lf 14832771269) (lf 14832771269)) (node (lf 16846332147) (lf 1098953083654111240) (lf 16846332147) (lf 16846332147)) (node (lf 3408225) (lf 891816085010481200) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 108858899480624) (lf 1597587)) (node (lf 57728185999369) (lf 8264925057125391384604) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 122609640570962) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 8560136001704948105224) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094170578948) (lf 131952670171176) (lf 8117513249515194957880) (lf 1206980094170578948)) (node (lf 7852236851) (lf 6863008546213539004462) (lf 7852236851) (lf 7852236851)) (node (lf 1843415) (lf 127556167467056) (lf 1843415) (lf 1843415)) (node (lf 114852675792889672658288700) (lf 7674755338759085572108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 1008885487810838544) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 1135039060378615872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 909835989198389318) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 945859285773598780) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 783712100156669976) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 1098953083654496264) (lf 14430101703) (lf 14430101703)) (node (lf 9150666052579048063144) (lf 6789032397843495747592) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506497) (lf 891803992932794406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 1098999263142838320) (lf 4764803079)) (node (lf 11745452171) (lf 8043744272225569259548) (lf 11745452171) (lf 11745452171)) (node (lf 15101206735) (lf 1004403883113906214) (lf 15101206735) (lf 15101206735)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 131954483052598) (lf 8117504244514963456060) (lf 9731956871)) (node (lf 101717107859607) (lf 9298023799943902789678) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1044940128856637490) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 909818394126663718) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 6420223621556246741008) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 9150566962934502342742) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 936859779543466058) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 1044943975134068806) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 131953072652312) (lf 2214797329) (lf 2214797329)) (node (lf 1712325) (lf 1004406080392364044) (lf 1712325) (lf 1712325)) (node (lf 200118431989860) (lf 936830095480979464) (lf 200118431989860) (lf 200118431989860)) (node (lf 3195211) (lf 8560118005998136262698) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 1008913528579162128) (lf 8560226096787239862322) (lf 9739988966106397196292)) (node (lf 91277957943850287122137102) (lf 1080959579355201576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7718232147) (lf 860288695306485802) (lf 7718232147) (lf 7718232147)) (node (lf 16712130745) (lf 6789149493632830849036) (lf 16712130745) (lf 16712130745))) (node (node (lf 44533509398541) (lf 1116999922857476160) (lf 9002920942854914785348) (lf 44533509398541)) (node (lf 66524279136281) (lf 8265069186607118663734) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 105015709368376) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 103364025614384) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962124) (lf 1080959577744588816) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581121) (lf 860264503768612872) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 990906273606893648) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1098993767732379730) (lf 3326247) (lf 3326247))) (node (node (lf 1384581) (lf 1008911876090232856) (lf 1384581) (lf 1384581)) (node (lf 14698537163) (lf 1044940126306500620) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 7674611221371986198536) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539285) (lf 97863783039024) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5033517067) (lf 878294296783290396) (lf 8560172056890246201400) (lf 5033517067)) (node (lf 1369129474381381648) (lf 1080969474959999016) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6241804357) (lf 105015306240048) (lf 6241804357) (lf 6241804357)) (node (lf 8389615675) (lf 7674647252368028483596) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 131956026663002) (lf 8117513259410799607882) (lf 12013707411)) (node (lf 1116998273120780456) (lf 1117024661466447930) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778331) (lf 909834889686761540) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 97866467868722) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 9298023783451228373008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 891817738707189768) (lf 581699) (lf 581699)) (node (lf 1621361843598311464) (lf 1044956066809110620) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3391797) (lf 945847186716229670) (lf 3391797) (lf 3391797))) (node (node (lf 127005875364007) (lf 136355548954648) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960239354052) (lf 122607493087282) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577880243) (lf 6936804508817045258248) (lf 16577880243) (lf 16577880243)) (node (lf 3514795) (lf 990895278289027120) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p33903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c28f1c0ab23c548061c59200a2ff1bdc8bf51c38b5a470a8dbc1d1236d469630291a4a2fb0d448be466d86ba19b2896c4ef225909ae1ae826a885f142c21744c38a0e130a1f4c38907d110a62858428884f142c213442d8a1610b2164c35b05910b361ad82cc859f0d6c1674475871611d2190c35906410c6e1ac831a86330d6418c447d871611f223bc38b08ed1276284849c858f0d6c16342cb86b60b2a314c3590c510ea61c383a888f70e2c23d437386ae0dca1bac35706e90dc61ab83708997141c26544c78a0e131a262c5070989132628384c88a3b141428e5227870e489a8fbc38b23ed49162ab91a6a36b07348da516586b64592921c5510c4149062e985e8a47f04cc91ec7f90e7b20ac39e523b889e03b2064c269019203040395239889a45da3a7c74f032d48de29b86208ec320ac3b047e78ffe1f9a3c4c82b0f1148d62e985e2a46708f418c5231828e05f2917c20104060034916c52d03c548ae7618ec8a45307341bb42678dd2099c0d9522780a215c41d440c58192031401052258a720064102522389fa1bdc289521f8dee13749079195243d11e61c584789d873b0c2418ebca4430034103521f83760c9c90ec13d02c5486e3798501242a11743f587ed108220dc3fa87e30a26062c24852198de6137490781bd242f20040b1874b8f461d2a902c1c9240948560a0868108ba12ca909c6890635145e27e85168b9f173c2e68540a4231fe4414c82b1051483e27e81bd09ba144a906cb0f08ba2c4a905c5670b3d482636686d50d6111e63028478a40f1bec3594479821211e2902c4fd0dee144c8c1836a896304fc22e84b0a4070e242db8540863b0d6418e480b805e011c039476b8b5201ec295823910161e5c3b55201820211ea8ffc013003201ca8fec01700e547ee2848505094d47e60238206a3ef141c28484748adf15bc2b586e8a3eb08f418d51f38716040423c51f18d120c728f7c5a903b645b28bdc6fb22f547b637f8374a3d70e2c23c51e990261ca63f98728a1b3436486f840d21c9479e2b38202a3cb02dc12f51e383960d0c27b91de863f0d6418f51e186b21a2418f51df828e060a8eec6ed0c221a7a8edc1cb015203ba137c35d04dd47661ab81cd06e147368e691d0a3af15242be51d584d6474e2ed85d70a8147460ed807b04750de63858378a39f088c1658208a39b452c39651cba396378c06e8e6aa397037c0708d9ea39300d408651c79eee085c8085141870216b48a091c2a38b0d642fb85fb0635470e0ed807f04751eb63f987aca383156401c81e29c83155c3104e3b8d5e188a714ce3b1c82120c71451bf8a6a14dc349512b8ae244aa8dec70b08a614728ddc6ff0d6d46e638581d506ed46de06080eea36b0d248d9c6ff06ed46c63788368a35f07441bb51ad86fa15341c751ab80f645c23ebc54b0fad46a68c886f90dd119be1c3850b0a120ea232ec65d0cde1ba23bdc07f047103ce418877a81db03cc0ce80eca34f00d40f151a5821211f215bc353056d468e013838f00be468639287a6a33f009c0128e98a2ff0d3c8bf519d804e0e3a8cdc387009a03341d45199804244bc14682ca8edb21043b6519789fa14540b091958fee464e41b8744a3231a143418540a31f16bc2ef518d86ae1c1417b8378a3170d5c1bc4191832203928c4c68709de1ada8c3c13f096910ae28580cd0855461627e81c922fe14548c1c79f0ffb1ffc3fe5181868e1aca8bfc1c906d945f63408141061d45ee2e686e8a2f318140848294830f17d42a086370c4906160c28199030d45b6295916d0b851c964198724a2ef174c2f351758fc2210439c51738d2e170a8b8c02501ba026a8b7c52b22db205c4188802a2d7169c2df51698b5216fa8b3c6990b81458e1c785c30f52206e412881a8ec7458c3b151658c8a04b416547bd8f7a458e41887a4a2c31ef4418872ca2bf195433086e8a2bb048431781370ca2456e39f87ff1059456622091578ba2179a8aac19d033609bc36e82cc8cdb174c13741178d0e131a088c1170022044232dc65b0cda1ba22f5c56704560afc2e2c04f040d17062e285210b8117962f286cf0bd5454e2d385c2a29b03f407d81b28eaf45343ab442b8bba10aa136c35d04d91aee28585dd085d1ae635c86cb0d75450e003800322851d7e285842a8e431c843af47b98eba1fcc3dc513ba2761d8a3d8c8310f791c4638887b0a2a30014000855f03dd453e3d8914d906220328a5c8310ec545263d987bea28f001400185a904711f5e34c85c28e331c643eb5145800e0004407c55d07351c5638a880e8f671c543d951438b4e0f6a8a0c3db0e3a1da289fc5c3227b1ef489dc831102d1d6641987588f87154c2ac90ec84d30d74134471d8e3a1f0a89cc75910661d9289bc8310ead1d9e4128766a26b040408a51338ff61cde4118736a263049c0958020a25f04a4092802086ef0d5c1bb512d8d0e0524263512b80a2081a314c33b039a0dda1b5c34f06d5188e31485310c452b6e8958adb05d60b644e24adba2562b6c16b89e2a2570b9416982e3139944a607f85fb052941360cd81a30305411e8269129208e0a7c84e512985420a6c831504da09a41b414e90c4a24f06740d28182a143121423f90a0a24b1b4c36581470639448e46e9121915e09d4430511f85c60b9443d511d8062045288dc1c906d1) (ReplayFast.packedGroup 6 0x137c0de84fd23161b34991874302c54c8e3c79323061e0a0c577532386a21e3c38f830f02320a041655321827a10ac92c83d507be08dc5a883110ffe4c7e3cb8794a63b04fc25941918322293298dc1a5099106460c88996a6331c544014191886206f496087f723261fe439e86ef09be1d140c88b1d15fe4af619c8371257a0b44566827315320bd44ff931915dd4c4e0f9826b04d21b749895319823e05a406d812ea62f0fb4265531583e609bc989c1ab059906460c88a4ca6130ce495e419188621bbc26f874503224c2292cc0cd24b106460c88996a57f00a41c7870d81361cd43d74191837a137c21892c10fee464c37787fb0e6e1fd43b687450322025c04a870d1ffe0fb41fb900304a63fe47fa82370b4e153457f85bf257e205c56687b1016e4b441ed53118f5e0e3a984d30906ee2c72984d30916394c3e38d8768a61b15f4985c7150f4d1c3634a850d0e1a10c437784df0e8a4c2619c8afea54b4a941b65307873e109a982c02d260747d40395301a4aa491a97fc5510c4949f6343927ca5fb0e8c21452e3837a4b8c90752678392499a97dc52f0a76189297cc3a308594bde3f687f6a5eb1d243cf52878dfa4a1a979c6fb22ed4bc62a98231234d4af695f823d06ee06640ce92bca5df1b5c94e52ed833a0dda975c1fd0512008295dc13d2575050e0a1814500414aee19792baa5d307448d952e78292060a972c51725c748f409c52e18aaa189296fc6cd0daa1ada96ec735103d4b6e37e86890d6d4b6631e86e8a5af172c20a45ff8bfe1ba296ac1cd25a71c241bb52d18b960972967c6cf04dd4b363cf92cb8ffa145a964c029013d4b1e34384e70d6d4b162fa8624a58708f494e81a523c10dae19a86f106d54b0626f86ef0a294afe11e86cb0d9e0c7c0d2929ca57b4a7436b831ea57719fc18852b9899645e418e52b78e0e147295ac70724994ace410879aa5631bf42259286a55f13cc0e7870b23c94ab60a4927ca557145c91e8136a5531c5440c52658dfa13c4932527b89e21bf493d5133a266145a953c369254b497c09b52a3a25e0b32950c69109954a7e346814b051e0c8294ec23d04d94a6e3a392998e7a04ca94bc7eb0e851d3e8c9874ea52b166c2f2529387d2100a41ec74b10794a4603880eca51f050425a528d8182476a945c047040906460c88164a513159c1025287839e13d428e528589e21472926c1cf24994a0e0a484c8a5030694075527f8cfa12d293ec3df099149ee0ea91e4a4df02ac0e5926ea4f30f8c0495277839e49d627991e4a4e70f7c0a98691099149c61cf8428a4df030c077526d889e03ba935c02f03c549a68ca81648edf1ff43b752678dee0dac8c18514a4cb074c229851ca4c700bc9245261a3261cea92fc73f0f3d497609f867d08ba12ca92dc5d304d949662ee826c84bf172c12f52578cfa12ca92ac8210fed494e22685e4a4a30d5c1bc524f815605fa926c4f30a39492e01a92498aa6078a919c1210265486e40287f4a42b07348c551f5808601140d951e5889614728eac71b0ea5473e0cb8808a37b005403951b189be491a8d1c4831dc146762e9826aa3331e3c18751978212181414b51879bea15346f35185801a005c08a426786ba099a3b5c1db0ed545ee8e78204a2e70d6c8cc516386fa458a8aac62f243545061ae91d4a23706f48cb484986fa468a258c4ff0961144e3798512908f152c8b94845869e4612421c3592465210627f9214906f1a148bd483580fe4502419c35523c920c61ae91f4905714148de4825869e46c2411c37d23391dee2d6877a901f1c242f347ff89fe461a3f9c19f22a91fbe1bf880e86db0d3c1b6425d86aa097211dc1db047508e60ed82388a2b13f428a439786fe0e5a1cec37f07390ae61a982b883e307640f841ed83b207b20f7c1d903dd07ae0ec81ea84bf0d5412f43db87020f6a15ac35305690ace1a982b2861b0d44186428783ba0a1a3d1c34f22350da61a7836886cf0d3c1b3438f86fa0e3a1ccc37f07310e6e1bf839a88d70e0c23544b589fe12d220ac50308291d463d187508f431e8c3d0478d8f461e323a0c7a30e81065e3ff81968e931ffc3a447978ffe1fba39fc7ff0e7d002e3cb800a8ef31e5c3bc47358f2e1cd2395c7970e551c6e3f9871a8fa31fcc3e847338fe61cca3e4c8230f911f7641587dc8f0320ac3c047e590561f92410c83710691fb641b87ec8fb720dc3ed4791906e1e423bfc8370efd201642088048e3f210438f47eb90821faa3f0c8410fc11f1e42087c68f1f21043c7478590821e123f8c8210fe11f3e41287ce8f8320943e04775904a1dd2398c8250e611f3641987cc8ee720cc3b9475590621d52387c8310e1d1f5641887d48d932124364483f90861b22404c8470d91201e42286c8900b20fc364452b900e14aa401c8050a551d56401852a8ea7202429541978ea6065a3a8c755032d1d363a881968e3f1d340cb400b8e3e002a38dc71b00151c5e38b800a8e271c4c005470f8e1e002a3a2c1bd09fa14543fb88370e8a4872185c35106150c3e1a8830e86230d4418844b389fe12ca248c5010921124e2808492882f140c20b43d987020f621eec38107b90f5e1c083d6a48f13f4289450f89fa143a288c4fd0a21488e0e49222a4270d6490941178a0e045a405c225101547b61ab91ec86f307541bc51f186b2)) (q (ReplayFast.packedGroup 6 0x36229f7c35b06ba4fb6105922ea7d728a41ad835d044e479a9f4c5f923d54f9e29d8248a7cb01ec03e93e398ca4e6c67f47638ec60e3a9f0c35906b625bc1418966a7bf191c56d53c9804a4f229eecc3d19f2157410593d50af54f6e32493a4a7b34f4c5c88027273635246c485a727af0e3c3d4881b0b7d4f569ea8d0d0a9a36229eac5450a92344a9e9c22527214f4607c870ea79f04849b493cda2b604ca9e5c4b708e94f2606d8060a78f17e48f953c5801a005c0894c4d86b20d6c1ae82010406005c62653c386b20d6c1ae8293052214dc00b8208a78301ec04d53bf8e2a15ea9decc3d06b60d742ad855d0412011c5bf53b98f5a208a9cdc35906ba4c662db809104914b2e98c857c98af16a43aa4c538446469a3c5d2cb0f15314606d80dd192d313629b8298988b246416e891c98831c443f74c3d86b60d7461cc57100a2082261ac55d072d2fc603f85ad07b92ea603e809e96d317e430f4a2994522fc45d4802500522da41e38c4497e328a4001939b06b20d6c126825118a630d462085a917e24d0461c829b061230f411d82312296314440b8c4a945328a45f84c4b8a8a16fa61bc5fb052528a66298a2918ae0d6c1ac93411872312c5148c570a9631341ad8359268230e49cd8357069a1a549dc8251186a30dc5d485a900f6170c40e87330136036c5b4822f053a30f2626cc5306b60d649a08c3914524ee461a815718ae16a49de825102f62ea4626807b108e4b7404f53bd9896315a9dccc570496312e14f8c4094530d641ae8a290222055c9dc8c35049a2ea404f807500fa312a9dcc157276202cc5d453b180f6027a514cc5327621cd440f872d229631045148ba9276a313434e85c0a76b05e40884a2998820d6c1ac9341187228a462693b5186a4ee427b80350aae0d641ae86270a7609249ddc01b02254ee601a855706b20d7408a801b0492170429d93b78d2a189a9dac309276716a48e84a29812a1b6c1ac86d3033e069c1ad84cd02ba1a740c186b714520a0c51953b18e6a207c1ac835718a64ec41a686950b814ec61a58623049630d462985a90e6a207c9cd85bf0a8a16746284c4b989616dc12453af86b60d5c3358300a75b1eb41c753ab8c8e0c029d4c55d274f00fc1ce53a58aba475a9d1c49523e54e860808112a73f1a540ab834ca73b17e4900539ba72a30e41ad83572736315c14e82fd18794e6e9228bf0a73300bc9cbc55703c54e561ac835b05260a4429893938022078a9c8c35b06ba011c100538f86a219fc4025343833a06949a1538d8652048c319828305a60adc41287998f0a1e629c5c4710939166638085990bc517fe30185fea63f0084062931ea71309b4137824103ee150296bc0bb25ad4e1e36686dd0bc5022e268867d0dde06f4960833724a90206045808108054d1e0e380b9268e145a9c2c0ab0396060a9c1c1530d22131a99ec6ef267902fe05e80bf00414a1637e9284a70304f433f830ea6ff0d048f0537d89e24df2998c1d526614df637e83410d6d4dee1a28376a6e30bec9b8537989be05929bbc1210c5e12429bac7890f254dce3c8883ea6e31c148c5536f85721e344005269837a04fc2699269248d041e16f810685730b7c08f863105714db6096849ca6d7070c09b53698c5e1932083c11f26d1040e083810303654da637992ab83864aaa9b3c1c106661bc41718368a6cb0d640a381b2a5f3032c2e892f8a6c7051c18f536182920f942644b3796aa265c2198b36a6bf1774066842ca4f3031c93c535d82e24532986d30d071d4d6e340928ea6b313dc35b5357828e47c29aac2d312d14d4e2fd8624a6a304fc26b816281ab08f418f40d3827a0d440dc80d502be034c06d812f8e9a1cf409740d58e8e1d0c39e871f01aa04ba9a7c03d03e14cd62ee9334a69b06dc0b1529b8e7e1e2a74bd29b02d106460c88e9716394d2e1258182a69304941635347882a1f263e487faa68b02cc19f91de9d2f3a5c4cb5343816605f299fc28322f949d626d81c326793a5e93a8629067644940a386950c4602cc0be80ff022600b430b90051d2e036c711533b82464cea93ad33f0e1649d29a0c0ff05214cfe5aa86ef16aa2bfc0e3867f09b6185c99ed24724ab495434f533b8a020d443198283056e1e343645339818a09ba99bc38b0712131299ac0cd04dd06465268191132d4cbe1ef932ea667185c7b25261a4c2057a998c70b0a394cbe36586cf09924cb60d2875ea62b0bd48c586cd0d9e4c52995c33923714c9641e816486f31d243ca41918372064458e8b5508960d5c1bc82d10e16147426684e516a204fc30b816326431d1c95ec7810551475639e874c832329340c88996896b00f42af91d48323137c0de84b503222c7499092c10ff21fdc39e9193257a0ce47fd53218dde10cc59b93250cee19f45a8815307be132c990932d22f24caa996c2d105ea2a644ff805b25c54c9626f86ef26420b44992813b027e2d4434886170d3e20e43c082a505024cae19c831ca64b137c0de86ef0c2e4c8e0b1883d0d3d4c8619c8370896b064425a8b1c8e8b137c3a244b5896a293298fc23f04d912d6990899686230c4498f84b4a643137c0de86ef15fe04f433f874508662cdc9908acd016e4c8c9928aef05060c3c994c795264f1d240b1532585a20bd454c89ff00b6058c3a3873d02714c8e57f867f027a) (q (ReplayFast.packedGroup 6 0x8bc1e94c75a85231d2a1cd2110ca150de07f8035022550d60bd8110a867055c08854318242070c377942fa47e491aa0ecd9109065074614542d8a9a458aa15c09504a550a6283850b284f02442db83e8a84b03fca11c5fb052d508635784f8a83f1a5427c4413891e12342098411239d5076a028d76a82b5054088541b806e044aa0cc0ff0225505e2fd8626a82b1b64368940ca82706840d4817f04a20602968c0bb25a150461e38d10a81f1cc4393540d86961ada9b9c68126e64cfa959d2b30d3d502e12b81eea813082c922447d8a12141c2f685ef17b2040423e53ada75a204aa02c5090a0e50128e4c0ff2391501e2fc91f6a80b040423b51a587164692350c6ef0d41500e3488153063d4ad622892b4a803111421653ff89fa136c307851327fb484432653fba61615ea9fcc21d0af54a060cc9280a7ef01040f753f38ace4db29f7c791061d4fae8b785bea7c71a1c26153dd8a6e081a9e9c0dd01414f0e03e809a81ef0e0c07b80790e1d4ef60a484caa72301f49c8539b8aba00fc1cd53918b4e0f6a5bfc55d16fd4db615d8206a2931a2435951458abe4d3a8a1c55d0af935a615d82949ac719149b64d4f80fa169c89f83da9a5b07bc13e87750eb52ee61568bb89a471bd41b48cd39862193265cc66b1c75323e2a885f90cce1892636c2ad19bd31a62d485c2989b19ac3124c378cd6188a618c7a1105d1c8639087ae974730f461b8c31187a31345d1825105423022626c35906b60a44149853b06ba006c1249395189a30dc61e88350db61b943698ba318062fd412882310d6630245fc85e30d32095c5674c4d987a30aa620c5ed052530de1ac835b186d30f61ac835b268109ee12b827a978f16a44234bad80fa12ac1ee4b7f807e2dfa5c8c061170b47a42bd47e98ea21fa49bb4b7f881a0e6a514c5a90b4e31cc9cd8d48906b4fac5148c41106a2dfc5ef93d3004a2e425bfca2927a6310441a8d3318d228a461e855916fe00945d18bc718a615745dc821f1a3e204440d8c4b0b52169c5d64b7f9452310441a8d3316be30f45bf838d18d24fac37281af0da6067c07485e316da4fbc9ec88111036312c2d38b85189920d66348c4127d628a46698835004e15345c893bd049a2dac9f78b818b524e4241accd327d628a461e8b81106a0fcc1f783d297034fac0d7819f1a1a0fe40788d2d193d20d66698c6927d628a461e86e5035e1b4c0cf8b8118da33e45bf83f90bc220d40788cb9191d2e069f586e5035e1b4c0cf8cff17020fe42f0883501e2324c65ccd23197131b663485a70aba334c6208d3d106a0fe45bd8c8b0a8a08749c84835835e067c0788c971a4620d41268c6c9a7b10348a191492289334e9e98a2898d3310451493d318d2334a699cd33004e00945e04d3396f600a45af4cd397ca00945cb4c6980064fac5148c3d18d20fe41f98d691a9e3624699840d228a1ed43e083db0b5a093463b4c6994524f4c6898027172d31066698c4d18d231046508d1314524f4c9f586e5035e1b4c0cf83f90bc235a40788b9701c24f0a620cc69189a082c66993eb145230f469e93d3193e323c6458b6d07f20fcc01f93d9192e324c406840d188134f66348c4d19a628a40d7819f27a6348c22780f09a471b9436993eb0bc628a49e98d2d1a464f0c2d485a727c60fe41f98d3d01c22e02696d3eb1a1a34b41f98d489a4728a49e986e50da64fac2f1820b187a15149e185bf10321c549ee83f927b2348c0708b7e9a5b1b945148c3d035e0f5421786d327d6178c6868d2d17220fe46b1840d01c22612634cc4d19a64fac51486e5035e1b4c0cf93d301d2178c6348b91193e2f7c06d93c2a7db026c9efc72f0e4a0182634c6e50da64fac51485e3035e067c9e980e90446082c9ef8c690b52169c5d68b8518b64e6c6494bad975a4e6c5e64b8594524f4c9e180db01be2dec5c283eb17014f0e111835b06ae25ec4b393c327c20b4c65653df8dca1b4c9f585e3035e067c0748a29187a32846998b9719be2f942ae803f01b60184395881506b60d5c2bf897b05ba259a634cc6918954f662ae8d1f8a8a15ea634c5451452088c9e9820b187a0d6c1ab881d10321ccc38a93ed27b231a46478c830aba4f7c2be4c698a8a4fc45148c3d16fe31a406d939b013601f468f53ed8a8a4fc45e353d990321c5440e8733102e452c2a28a29041630f403d823901364f642a2822327a6082c1ad835704ea036c56c93bd16ea0b642bc53bfa77e20629eac5450aba4e462bd92a90b7d3576169896699d745241ed4cb981c24fb2626ca2906ba0d6c9174835945231349c893eb187a1b9436980ad04a2178c65c8b7f16f62dc45bc83f907e60c245c28b81081a20d265ccceb196a31fc1fc93ed01c232e2675c35919d6322c673821d061229ca675c6db06b21b4c1fc83fd0d6e4f549fb80e11ad233ac9f98d5ca7ef1b4c36d86b706b232846438c9b27e70c2434e8b00a7ab0d649f693d5190d4fb610e894ca7ab0c244b74cd394524f4c1c693eb14524f546698b91277a0e3c3d3871527de15ea669ca2906b60d749f68cd2a7b34fc46474cd3a7b20e349f593d510461e9c38a93f3145230f41ad835d06ae15ec2c0855b0406088c9ef8cd2a7eb036c04d53f3a7b20e349f593d510461e9c38a93f18aba15ea9ecca29071a4fac9ea88230f52206c9ec8c7322d2) (ReplayFast.packedGroup 6 0x2cb6a1485ef165a324463e4c47a80a1b640d48d090bde17cc68e8cb70c160c7ca124465a80a1514a14846518ce311c68481db0b520e0c9f54465a85232442324b2d812a2cb2648c0290a8a31261c785a900f600a46b94465812a11945968c7c8cdf4c2c8eb4465a80a120c63743b1970650a41d88c7118ce501423f8c6e8763076c5c189810a8a50a4a028c950cde3124684838308ca205c1d84c4993022e0ca028c950cde16a42a2837d0052324467485ed189211fc6be4c498aae5054313466fa852260437386e3036206b436f85070a16156c2af855d1a62155ca0a86270a7617ec1f480150cde3124136917a99d300a41be85a903b614ac8b6873109c24ec2648c1db006a2604283850b19e6361c2ab94150c4e17b429d852b07d21cc46484c95992a12146884c958b52076c2a28d09188e342c1c186970bde45b25cdc55f27f12e0e5c183f1280a26042a294292382082c64a8c7d173616a42df855f277d325664a85a90a8a16fc40c87150c2a160264acc6f090231c25cdcc7d1a622e2e2d493d49707156401a85070a162e0a38ec0051302141c2858c2f006a1c742a185490a8e345c6ca8b8387e25054313853b27760fa2596c60b04a51c764c0871d000a50a463c8b2d000200a40128d1717360fac6b691c1041608946528c5501be2dbe12b8d2c965b26040028c2f280a35eca148c7903b600d438e85070a162dbc1c78d172382082c5c1880d10261ccc59685a11715324600d93b102ae04525b7c7a70e2a2dbc5c18c29841647025c1c71d0af52dbe3d38715185e1c7468b8b6f170615f25c5d3b107d2055c5c4c01b02292e0e32391fa96df50146bd820b248a120c6ca471d8a12142c2af855d0e392cb61c1914b0eaa47442f985ef060e3314a128d9492931ebc39a93c088cb16a48a58755276617cc2f78307196e509468e43b19a2e45a4633400781fe0432002cc2908ca25240128029000a345c1e38b9a800b5014014802513021b8c36885e3000e00140128095036206841fb83c701de2e0c1d88b88800f34241e38b8a800b15140148007000600146818c470b4e16fc40b87b10eaa118c1ee43b1804a34f459280df16de0ec46484b258a12141c596494988ca325467486091aa601f4a028d7b194a02544c08b2512920f346a2c3c7080525266528095036214240d08507173603a410e80db128e11744a44b25841635145cd80db164a4fb26a2c6d10dbe08bca1e4d41881a5102674c6e30da2178c64a84651852501436881a11af63654305924519ea0ddc6528095036214240d08507241a0d84670822f173603a48fb4c9588ca30a44c086e30da2178c6a09133280a02540d886d10a1206842838d45192a3564305924506ee33a4906836119aa08bc0748b8323ef036c5964d418dc61b442f18c2908ca50148fb8d451a820fdc2418d029a83325404a81b10a1206842838d4101de037c59651f7930244ce2a285a722661cd440f85bea26701f46c6d433013d35ce28285070f5e1ea439a8d729b032f8c3d34d77881a205c3d893909ae7206c04f85c302ae507a69bc02d23fa044a60ac55f007a085c0f74b2d931a11744c44b258a12142c01f803d0e3b34dc9138c548c1705ec2828507284111a60e486f706da460c9114465985230642348465182200a44c08549071e1ea440d916b185d11961fb83811302353437186d10a12141c2858c1d081a30bc2f085450b4e4e444748b2d164a1efc3d8871d07221c5440b87530aee16ec2f684650c16191c34a91f70c3e3d7a234cc191852260460a8d731aee3044617850b0a12489c5f983b116ce00f410b8025287e307c0ec807d070235342a285a708d220342bd44698e1e11a43aa4d77982a26040148549071e1e9c38a850b0a12489c5f98d4d0af608445fd4d73982a35cc60889811aee0eec5b34d77805215242858509182a489c5f98d4d042e359a6b9c3b116ce025437181b10da2068428383f7183a03ac2f080dd1319359e9fd838e9a9b1424285855f0aba2fcc69dd227182933f621980b9038e44cc0734c478a12142c2af855d188e489c67e4d318a12142c62c92271a7534ae20383bf080934462418d7299e71424285855f0aba337662792271a5530a604a8c29080d3306014809f18eb1cd49884c29877e02542024be38e2a15da5cac0ff052d260e117926a9303260c66e8d11280e35dc0d881a1078e0efc1d68b951ace34c46148d8107fa0fc45f180eb1a9a03742068980985333746888983075a34c41df8d67185233cca038d770db21b442668c7507e6363435b8d4d0d3a1034a0e4c75899a337468883bf1ace260c1e38b95185233cca038d77036214240d081a90a0e2f8c0c180eb01ba0574499845d126930a64c18cdd1a22501c6bb8383185200dc089811101ea03fc0bb8cc117c60774a088b95004a0efc1d68d671a62037401f940900c21c8c387807d00f631d2a08d41119bb260ca038d770a0a1424253866b19ba11fc6c08c29006a044c08880ff02f6330414d8cf298eb31d46a65441808215841cd541d8a0e142c59784ab07e635324c1d41d13063442a1fc5090a0e11dc8fb80170a6e19ba4c1c983185136463e09390930736440d881a1280a35dc2408d8107fa0efc1d683c717c6359c0758d31172a03744c0840d07e235324c0c5090a0e142c4c0845d130550f633a91faa877)))) (q (q (ReplayFast.packedGroup 6 0x7448c553818abe4b029bec03f26f1486e340921a9d2f06dc74b537ba872145a050c6310ca10276050800301394de6013806126c346844114fa9a422145a721cfa9041e390a9a5c2630bbd4d1e0cc81a501d14cce013803d182a12b40305311839605f2986c523189545462af857b101a204c89b87ad22a20e3a985c0291acd4be632386228e431c841c752e98abe15ea305c2bb0c164db2972c5dd18c54b062a4930ca55b474c9c4527d83864b928b9c53f22e52e6e2678b9aa4eb00a41c752638dda4ffa92ec02527a547de2a293f8a3df10cc9a351d1837a4de28b1c6ef24e9454e27093328e8b0cb43a24be3837a2f8a5adc4d316b545162a69152a26715148b5512d89ae4972258c4d70961144e27e85129f3b1c248c54c578252315a6bdc217228935ce2e894009adb18f49c54d59865e4e026a9c68926f93536276936086d706ec1b54d3d837a4b0269dc4eb24f934c627692ac90570744415477b83b61dea3d1c6f70f452ece21f8bb29a2f111497c4d118a0e44b2684c199034a03ba681c55d0abe3e7267ac549104533ce03d85a9047133be01a817b022933a68a68114998b0f8c0638428997b00b40894cb78ac615943744ca5839a4dea64ac631056d324611e9402991305242634c798dba1b5c30385ce98df1a2c0a4846d09da131a631c5af07d1315e0fc82cc98ab044c0bf4c4f890a3d82624c55f03dd311e1199262985f17fc14b4c1d8a16030c0d94c19838204ca5f4c3870ae246425f1c4d3248d21ce439854097a306ec0e281c112252d1627e850116892f2e0df81c313252f1e14182a4978b0d1c9744bbf8baa15025d9c4e507be4cbc28e8199033a132436b875e908b1bdc4224baf8d9e1b5c3584bab839a0dd25adc13f16b52e6e42092f70a212d8e0de816296b706f40b249fb85ba0b6c4fd4b2f8de64da2592cd59285231f23f0d3690fc2209a557c5570446078a556c23d26fd26062ab8c4c9207006c1f448f9844a49aa474c17702211eee11293988c17005c14a452b84464702257c44d0bc112b689b872288bf076c12b877a87631cac3dd436589b62cba1b1c98107620d8c01983651a9a117c2ab83fd1822152461783f51832078c105847da77e45aa22fc36518660d9422f89810a8e35341b183b10dc61b441fa83fb183230bc2f08c1d0702169c256880308fa2f8a256c5090a1607644748bf3081a34ea23ec52b1036183c2dd445f8a12141c2f785f1183e46945ff441384a21aca1b2c3b1276a0d8e1d88005174e0d8c4c08aaf179615745f48545286a2fa45f78aad08fa50145ec83830db21b4428485070d6647bc5d7942917a2169c8b6890308ba23e21b1caaf1796117ca028bd916b61b8c0d886d10a12068427d85070a16155c922860b18a608bc5df83771766178c13780e904a64834592942906c60d9413a8bd115822b0c56284af095a104a557c45f280a2f6437181b10da214240d085070a16489c5b18bef248a182c11783771766178c13780e9241a2c9413a8ac308ba2b12556c5050a0e1a5434c84f902f62efa22fc1ad0dbe2eec22f82cd155e2ab25b1d40517b2120c1d68bc4955f182c8948bbf05362eda556c6d10dbe50f222fc50b0a12489c5e58bbb17d2260437186d103421b7c8c58bb30436178c22f8225248a19d45f786491531117e5d9855d0a8a50145ec83830a12141c5b1803f27f22034388839d08be11945d7920d06c2092c5df445fa80a117c5ec446583b6151462b43b1800a260436c86d10a1206a428583b108ca1a5435886b70aae4914125825104164dfc5d78be9176650942d48545176e16f440b8819226e1c545568bbb155e2eac913822517962d8c2ae93f8955f157c12b82ad03d92ab62a2825118a608bc5d58b9b16c511961d880050dc61b640d886d10a0a06a42838465188e3244128824d0bc609b418f8bc71892155ca128c53189e361462a8ca519ea31e4662825706122ab42688aae989f06a436c831f03621b8c1368c63193a32f46778c71189e0c2412b8ab098c706c4371826d0a0a141c34e8c89188631bc6314c918dc606c436885050a0e2f745f486970d3a2fbc5df85570496314c1368baf0bc62ecc5d58c6f84ae2b142688ac6988f1b8c0d881ad0da21b7c62382cd18ce2f745f48bbb17561a5c34e8bef177e44a41258bb704da2ebc2f18bb3055a095c5524c6781660442624cd951b0e1a7467b4c47988e155c31385370bf600d437386e3036206b40d081a90dbe0444089801722f609b4126934a988f2f1c5f78d951b0e1a741288cf6978f2f1c34b869b17d2094467a4bc797ba361434c825119dd119600286e30db21b440d081a90bc62f1c2328bdd04a209341bb8cef063e2c7c1928b00978f141c5a944658a0a11925c1c2e3165b04cc38ed25f06d111962678b568763308c6178005174e1b8c36c81b10da20684128824d015a302c35b8bfb04da178c1bb869d01d72c7c56782751331001600289810e3a0ec4075942917ee15141f88c1100523122075c3b1000a50a45fb871d184603ac6198485178e304440e83eb078e1ccc60e91ab16cd03ae4c0871d07620014a148bf71846025437181b10da20684a038c1f08ca30441f583c70bc230745b380eb01ba2c92232c5570b5235342a2802919d2458c2f693b68763260438e800517060ec4a02942908ca311c5968c9118dd) (ReplayFast.packedGroup 6 0x51960e1946486d31bd41b45555a64e2922aa9c49507a555462b483a8aa9f1b5c36789810d6555362279530aa875494aa1554b818610a2a93d52715ee0cac51c55498de61bd458b554796aa27fc52694f316b130c637a8c30aa771534a22544da89a0b94a9d537d8a9a4df2aa2c1c9037a070c4d05543963e550619b8a38aa7f16c4124553d962e070c4f0553b85c627faa96c52d2a5954e600a800d03f244bc0295537963e28e41978af68f3706dc930815f0242464c587879b0dea541262bcc5722e5447e88f88df05d621ba519c32506620ccc519553593be06dc51b553382422cb2a98c0ad01d954be129831d049154b629785deaa374ed43d184cd0f3a2ebc414951aaa5715349bc552983760cc4a8292f502bd549e1988325145d54961988333149d548e190834c9c8317ec720552188e6131aa8fc6310de651d22b1c5630ad608d2a8ec2df2a25546e304864ea9e3066ca78551985e22092a7fd4ff0e71486e27e921b17c553ee33e84d9027e53ea3bec77d0545535e30886f329ad545e08f863103861844a0880e128c954563fb818f232605829e6c1210c5e0baca62533ba79a1942572d43915ca54540df896f1332262433f86ed2675545609994f90e761bb43bf8bc716012b964b38af115ca06fc37693ceaa271bb40db95118c1e53e2a45c11f2915543e3679276aa1b1b5c36786b2aa1748fc0c79218a533047c94c550990de0b7c45a550786624d42a82c1bb06620da2a81c46d0c0d54060e384330a2d52ae26d94aaa8d70b94a3554ff827e1c7aa7ec59b2941516e29b853b0bbd4c9e0e08331165a0da40c793270f3d20960e0833509c220943ce879f0e7a1d24a2d54fb82c620f641e91dca9f3047c31894a4a42f1bdc1719216a9ef04f438f412985960b240948204a9eb047ca17c6ef285d53ce37784df29b553c60d580ee99a70bc49b3861119a5485e1989216a9df0cac06954ed83320dda991c4e1264553ae1d9849ca9d31bb40de94d8a9cf04f41958162a85f070c26d942ea9cb48f492354e38396030c055844301dd53861ef84c2a9bf070c931548ba91604caa63c11f298d5376908864ea9b30cdca6c54db836e491c3fc87f70e7a464ca2dd45b0265536626f861129af52bc92354d58a0244b433e87ed107d534e2b1859ea9a33564197813d2651533e78785191e15485e0e1923f09ba483c0c79216977f17645df54cd873e358aa65c2e3165953260ea93709833456c60c4b2d83822cb2a63c631298b1854a5254c383ea014a596c331165953060f982f9046952fe304864ca62b0e2c30285408fe70bd498a81f30fe54fae0e193eaa97b18549fe40a185ba0282a5dc4e5098552560e194a3292a1fe291fc1c3247e483a329c5f90c49193e32986bf0c9d52e62259284a96f03fc67754b38c221bcca5954b58c2e121aa59d4af0a1d52c6218850ea95f1fe43fb88291042193436191dca5374a6c15b54ad8386047ca0e50b78cfa04fc9914f97a16e433c8598f9703121d5c9d253f985e24fe2a55c333276952a609086ef2555529e0908130a507070c931860f0d86458a277c4ef250552969e6864ca9471bcc28b54a188a21792159c7850565527e3fc87dd090d0c3600d8017019d0ace3c782b304ae0c328cac18f02c24654288549d89ba06fc17586f32236036c971511b85d61bcc88d93eaa93713342885499825a0b3a980c3371a7a137c3fc87f70e7a464c098818f16c51a8698086a0a92f048c2485495823e1cf44148137043a028293ec1c30a2e1fdc8c993eb24fa063c06d815ea6e70d4c9b9549385ee19d2a48c3b100c1523e75386491d5552360248428a9171cfc41680a0a9131bbc26d9246a90f0a048f84c5589be0cd49da41458036051462a511b831e446aa42c11f19291c4e03087250e25520e26484c3029a47aaa40c49f244d1e2e379878aa8ff047c930547da4be3062a3dc62f09251e2e0e1878aa8f3047c0995261836e4984099547789ce1322a3ac6150c991e2e3c582b8a8e74e2c9f854718c620b7c32851d5a3aa04ca38ec1c106621c7409a546fa2b604daa36c69d0d32429aa35c331276951a612b818922721deaa33c153029611eaa32c6f328c704dc8ad864ca8c3203489b8188a8bf04b4166545d8e7a04d29fbd1b50c4506262b093f682d3074c22980ee82cf059c0c481688273133435b41358272062c09a545b831e058aa2cc44b2661515e3778744a337489c8cd8268a8ab0b5c53252a78dea4a9a4b4c96905d60b6448c496992d20b5c491545385d62a62a28cb1d05b22b62a27d44f05d60b644e5544f95de0b5c4ff544d93c20bac58e52a783824a9aa25c4eb0d6151260288204a88f19ac18251a1a342019aa22c03d26f1510e2af8c150eae15eaa1fc4a506011e6637a81c10f3150f65838433162d30c61b48c310ca150e6090811f15c950ce3089368a84b18c4931419183222d62a10c1c3283b48fc2885415944e50460e1811f0de64faa391c72300c14fb63c093eca76f1b5c36793b6989f3ccc6278f68a81310c49f554078dda18443265401808e011416753ff8de6070c28b52bda57a1e72078c3f901e14fee013942ca59b0724966479985721e641b453f983824b329f6c61505514fae91f8516a7a70cf414b53bf831e057a9dbc4f10d614ed691191830f454b3637b92cd0f454e2e8f48060a713)) (q (ReplayFast.packedGroup 6 0x35c06d80df16aa27d45779591023e1334a104a3baaba2644ac0955d12421b3c4b48a3b06ee06d437994c712cd2d461cf849c94771bccaba95450f364a643ce957693eb2d54526930116b11e6e4fa896685670cac1968a3a825f0c0411a40e3aae602cc159812f012a55743678b510f3646640719269068e0dcc8dc837705a20bd44fc81990d6949a63cd926904a246e2934c79b025e4ff44fc51998f36557409791991322494417a92a8a3331e6caae812f23311e6e367955d025e2d4404a86d72af655d4990879b24d14c86aae9575025e55ec5a8809524d24ae4aa181bf165a28e4a7d937a934f516ca968624856702cc09780952aba1b3c5a882b3134e0d1c1b991b906ee0b4417a89f9036a06648cc86b594922bac08f86b502661b0439c94ef0f0a2beca439484a3330d1c74bd1b913211ad608f86d70d9e53e409986090e721ad43c284cd290a0a7c74b49a7aaba04bc3678b510566025436b957b2aea269c3cdc4f11aa61adc19182eb165a28e457b813d093e1e6a596c2eb0dea2cb24d3d55d025e55ec3678b510566025436b959509e2354c35b93b706461824aba8ae52872269c497896d027a4c840af4ae5838206dc49742b3aaba04bc5a893bf056627e492891b905a20bd4191833923310ace9df955d025e2d4404a82eb27fa49448dc82f506460ce4ac38ae5149e28bc51382830cfe18c408f82b3104e501a572d25105ea46e419c85c70646557424f8ae4a7fb04bcaae8b5105d629245ab951315d60bd4a4553bfaaba04bc5a8957b0222112c30a86231ead4dee589915389ca04443119152a5732c7c13a8acea553248492882d12ad549ce0db9562a4d355740978b51012a5654aba943912f6269e5e889a696a355e45aa92512b1646e2209c3b31ac504beab9812e82731b5c3678412825f1b3c09c812f26f5275617586f324d25364aaa94db16a61334a70412f8d9e04e4652812f05a20bd44ea81c716a226944e586310de6536450083472a1a18249fe920ea4c318c4a3a4b51838e1b3c652812f0de61b5c5a880e108664984a638a26a4c3071c37981350e7a1fe45f19247099a56440e386f329b213f4aaa8af116a6047c93994ef16012d46a08949d144d275609c812f2aba248417a82d10d9e329437981c32ad2259c1a3950d0c1253e209cc12f2aba55d44ea80b30271248e1968af682730bac0e186f3012a2cb451c892302712756059955d2aea070c09786f3012a56544ea492392460384971492383861bcc36b86cf24fa248c88d4b2d84ea54a451049f5a4c22b624eac97b134f55dc49c879f165a0cc43a493be9247133419186b682731bcc51c94d9163d04be09c80952aba1b5c097892313fe2704abe85d116a227b44d392a91405269e3678ca5134e1b5c37783370e8a34f44ea87f50fee0ce43e3919306e60ddc96b8b5b05ea06641ea92b913e904be059812ea5530d1c2f283fb237504beab9812e96a310c42f2412faafe562404a86cf01ae0b449bd40d78386143427e955d0dae1b3c954834706e60ddc17a81992a8e2cdc07080d71a762b345268aef16a20d5408f813f025d551e52683472a2a13348dd52a98a1a2d6452683372a8d16f695485bcaa2b070ca0ec5112a2a5072ac4c13924a65606aae8996aaff04e4aae92532af155ce09c9252aa3726944e98a01027a137c33f883d23a1522e08886150c463c5209cc23102721b3c9bdc25106e504e6aae859b2af204e49aac2eb2ae9334e379862f26f513d613a8a2106623c0a09cd55d0462166cabc813909ea55d40df95790aea334c24f958099a70484ac444f58b3615d4aba957b2afe560436e84f501661bcc0df8cd329162b62669c2752b262884198951a827355742cd957902720b944bd4139827255742cd957504621b746699579287225ec0e093cc99a7262427ac22728bd04e6aae859b2aea25ecaae859b2af204e4abd857512ce18c4a1c8cd3133213d4ab941398b3650e42ba897b03861b5c36789670c624d5494c8cd306461fe44cc8139248d565e084847aab2b56544be82eb1239565617182e51245564e13a81c5154a2b3c510833526ab18c416e8c30988b4d5462282f105be25929aad35512f956461a391baaa3730c4a8d86311545563e1998331127956360cc851cab170d7c191834706de0642ac4c1330e7e20b430a864ea8731bd44bd526184ea2a928ccc9a5139628044e98631280e04f433f82832332209a572d43924c22b9409e86111601561e5108aa52a262b3aab9c9392ae625eaac2c6d70d9e4602ab9c1bb2ae554a6596818f2a51560eac08988aaf755ec4c85581958609d4587557f8de6070c8ae862f01c24deaabec9e304ea2702abdcb1704ea2b1aabcc997163a09d4566557792f6541449c557593c2248413a89beaae70cc461843a38746014aab6c2530dae54fcab6952eaae3462cab7c19b059955b61478020aad7265cab4c9391332544c4b3556796aa2d6426f8a4c9327264c4cd84df12755596a8482dd10d5558e14194d0aac3237c16d88c0aabf1154201555d80e25532a67ce4b02ba533aaaad4e9167150365248b572a262baa27ac6d70d9e13d4a06444983a6030c22480eeaa7b1b5c36786b7099a552402a9555162e54f4aae9246aaab1334aa49555099a0154911955da8ba1fe2aadc22f044a0b32aacc2cb04520b3aaabc08d2a7d) (q (ReplayFast.packedGroup 6 0x45d424855178c6e18d42a0550985da5422a87c62f0ca145869e191612721542602d827726d6497c8bf54fb82421bd4a3e836ca8f70484a3d54f98e0a4e22a70c5870b224642a6dc6f90d6153661cf935ea99f0bc48bf54c78b824b7404e406788e6132a032c0670002019238ec2e30e3952fe52f894d04ea29faa43c615290d52767f68ff10d2e3fca88ac47f090a4452a45c021018a011c13754878c2e2a72a42c389070a101aa3bc5f908e94ae695c8eeaa8eb13543078f64a8e70d2c35c52b386661bc49599366a8df1b5c36585e2a8bb1a1c42e945d0dae1b2c2f1945f8b0a163c8c8545d8d0e2632a24c0b3030950561118304a81b1b5c36585e68b1b16342c191908bd31c042f453fd807e151410e9472a7df057476f4a4f94162a0c1978a6e86530ca452753ed8dde2c7a522c4dd099e291293ed27d15254efe106821b1f293e86106821b1f414ede2a49274a6f7153493a5155899e45528d8c5b12361454e0bc915295cb06fc57253698d0e51da9abc2df290913be34384eea6971914a2f4d6d8ae25122093c1271ad935363478d4ca6870d0c9ab45bb8b764cce3e68818a64300a44a4c949071d4c0647a845d11fd4666023919895db2bb477852b99de2121477052a98e6a207c2e052a78ad6080a941c11f02422b8a93ecb1704e22b1a934cd63094d46c62b5934aa347154ca694e3f890a11fc71f51a19e0a3c542418f0ca33315ac1025195842e4cca8becdbb1b82120c6e45153806244d27d8c45d1e9d271e16e89c69f53169c7d84f319046009c8d04d9b807e00f47cf4c95807e00f47bc4c318c0a565a596c5b10bbd268e4d18b2c8f931f2496b4ad585be2b525e5c2df29f12cb6aa2953493f71b94371810308ed27564fd89d505e227224d3cb2d134d2d8e7ac84831e612d5609f84d316c52cb6ab282f12a112bfe31882b495db468c7744ae987be10a24d1d545038206ec4d14a4d815a100a51dc23d028e0cfc18f4169815a05a24fac1010c0d27564fd8aec934f558443d4379865645f41bc9350932718443798fa9165d25c695c95252a8124d637286e30b620924aab808903650c3e64a818f061d248e33f832d039220fe30784db26791e6627884510811035e07180d68f273a2406d8e068e9b0cdc4bf4745a32e358a2b4c04103e1038e2cd925281af035c0c880d72a1e038a097c12128de4da2071d55d0d9e035c6529575025e55e4abd92b9289a038c94185178666248a071d55d0d9e035c6529575025e55ecabc92b9289a545c3cd833f01c504be06b812f03230d2c36b86cf26b104be06b955d0d9e3294aca812f24ee55ea097c6cf194a2664a55897a81c7448c36b8147063a0a2c14493630b62090c36e81df03c2008489785412ab615a4a9c81132685035eaae86d70d9e1b7406b80e305ea0dcc8c5925106460ce41a381b50332066c1658281232e04bc0c889ff13f21bcca8d80df134a274c3a28a00832306445268a4f145e2924308867f267a133426884c7148906460c8851715f62d5ca6894fb099a131c5a5451785d61bcc93e80df086627520c8caff0a2e2d62097c12f13fe244c48d892513f2184433f84df267904be0c8812f13321dfc4c84191927624f449b82eb29ae133426884c7126904be4b8899b13265342071c0e32aba55e4aba81910e9a0bac3c98a3902221e649db8d5309e22bdc41f84d7025e2c4a41fc1bf29ce39543a380db28b91e66175957b2a924b8c070949c8f275574aba957903220bac37a827514421c7406d8b2c8e9b5574aba8191037e55e495c95430e9a28e43bf94fb26f655ea3a6c2752a32288227ac4e102c50aa637691b083235574abc94392b2a55dc4bd89390f3a0cc49f6412f9766269a06bd55d0b8e035c191812f06720d1c15481910e9a272c1a9863105b226944e98a01050619fc37684f48e9b06fc3a68a2715e21dfca7d8aeb22a62ba23bfc2eb29e51d362e3835305be18c43a68a4f145e1bb4141867f290a1e1c3c48791100e064c187474d85be1ad4a898b008d6b047c16f8283027a53bca4286c527de1e1a0c8c9ff15de06fc1af8a4d03222bfc5ac81d50506145eab394d085530aa449044f59ab21e4c3c88789107e065464a42a992d255aa097c0d706465574abc95750f360aa427a8341037e047c16f812f02661ce43c2948505062bda27ac3012aba55d4abc879b05be522a154d55d055255d206bc0e32aba035c8dc95792aea1e6c1808517237255d416f811109ea3c0c7258a3901be533a28bd55d23720aa657295790f360b7c318811f28725312097c63105be30c42ba811f05be4a9c3cc805503ca04ba06bc6cf01ae0b441b98ada81af035c51d955d0a2e55ec4fc8a49158e2bac1aa80b70c62047c3678377033206fca0686b50266561439d873d0c121dfca5282a90d8205643a6451781ae28ec0f081df01c6557436789f52aea0dcc1bb822f044606640cd819d0a2e037c07084331b42366443c89bf134a27ac19582570baa2efc1d189d31b36090cab64517aaea071c4d289cb0c621bcc28b94e90ff2280441494bf2b0927d651d80d701c61b3c4fa8373045e2d5406f80e10222365a5aac1c729461fe439e86d728225054a74813502662bc406d9591099a46524fac0d71476038caae879b06025044a8b91cb2a7a4ae206bca3b2aba1b5c367957913fe2f2c5aa837305a2) (ReplayFast.packedGroup 6 0x2cd63488d3095d31a542808ae709fa108c1ec8b4515c6290427f8b3b15d2189c2fb8d3095d30f6428084fd08621544ac58b4295c7140427e8b35161a0d5c0ab86090d8a064c0c686c1022213ec5748b4689f7140427e88f309fe2cec27d86872ad2559c3748ae30cb20b5c6024b3582ae140427e88f309fe2cec36284fb032606343608b35168e1a1cab4811105c62d7460286590dd12b9e2118ae6966b1824574c33726452b9e27f8501094a2ecc59f442388462b9c24f84ff09fa128c5a64ae7886213f43608195031a13fc36383d90846127c1cf842507b21b1c27f818d032a1b0427e89f315ce191c3298d62884b18242aa855107a601544f982eb28c5108e211843107be4c1a211c4a30dba2ba40d58425093a11bc1ec85f9071610c421180cb018e069469d861f004215542a8840300560f4a574c431166a0e7c5744b35886249c463d83d90c121b1c27f818d032a1b0427e84310712127c251839f184e2d344f9842d18622efc2aa855107a6015459a946298f70f6436384ff031a065436084fd0bf2309e24f84a3073e27cc5a68d6315cf2b9c16f94c4982f05340104c1387ca13ac1ff4b9987be1d7a594c1a50842132a1eccc7b09fe140427e8b2907b22e6459d4b93884e10a436e8437835612721ecc43707b231ec2188ca31726304c21384290dae06942654b93994610dc2188b93084e10c421b8ca3172634d42758c1697270f6463d83b9075a0eec6878b930a9e1214ac98d7e982f328c5948c2718f6140427e8c170c2e2d1a60bc38b182d34d621384290dae4c6a262c4c3098a1b5c9964d2782a64a82651cb2918f6140427e85031646128c30a8b32985b13ac2614c1788da2efa594c4a5093e31ec27f85011652185459f4b29893e10dc63d8431182e2ecc28185011651305e37e84e72b1a4da25a0c68b0d1e150221bcb4107be140460b8503086210dc27e8b2326622c141ec8ca3185a2c9a651c50109fa140c2528b22985b279c1788ca2982f30b45a083df0a0613f424f84a316652d0621b8b41093e305a651c6c7031a0654360933a982f13fc27e8c17169a30b630a8c7a9833030c2164c17886e128c5a0c50109fe10c427e8b3b26622c2c1ec8b41167e13fc28086c7032a1b044f782f1183219425a0c4ff09fa14042528b3a886f31ec27f850109fa10dc60b8b3b09e22d0430784a5167d305e281850109fa13941ef8b2296532c9c3078b2898270eb41dc8d0f090635d221bc43718f613fc27e849f1733128c30a8b4c966b0b443e5c2df22ca2b9a21bcc7b0a0613f427284eb07be185c59a4435801e2e221eccc130f9631ec1ec84370a8e140c27e84350f9a1f4440c881307762df45cc91f71919304e1d687cb87b2304c63d850309fa10d43e587cd0e22206461a8b8d1a51304e63d83d9086e56649008cfb07e234825ccc5230b7d2e3634b85c0886f151cabf95990f961f3438887a7186a46b441184850906008c0148d43182e120c2428437171a0fd46b84b8d810e0e24242882307ea30845c681010092008221bc4831826349a1eccc7b0a8e10c421b8d15090a120c6c18c2d1af22e6424a8d35186a1c441ec87a51aa20e3c01495889733040423b84b722a6100a1ecc50309fe0f6221bc50309fa0f1c5cc83ad1a6a30d43da87cf194610daacdc7cf0f6956261ea95889a8f1ecc61a47bd805256043de838e9a872f241dd8b60982f2f3c6a38d4322a6305a595c50309fe140427e8b3b073e2caa89fc5a7227e0f5aaccc50309fa0f5c21a95978f9a1efaac5c5030a0213f45918b450ba217a2900d5971869309e1c88c270aa6343c28184fd1a2a10d43e58711186a33ec3e888130f9a20646468c4b0a4647dc1dd8b7c984f31ec6139201090a14c4610957f0f961c4461a8d2909064e8c6b852018a86140c27e920100520e3c3d387cd0869480663d848324010f663da87110f821e941ec8003071d480663d8c272402565c61a958aab2f140c27e87b50f9e10d2ac5c50309fa10d429885430a0613fc3e587cd0f621e9c1c7800307b2565c1fa8d4327463482900c5310a0613f421a87cb0e2230d42419200ab03140c27f9580984f31ecac58553184d565e1fa8c16a4032f5c5d293a31791328e0708ca2984f2e4c61384851afd309e2a184831aea14c4ac99201184d564e25b8d4b10461e943d883d71b15562e63d8553005e120c61393a11ae956266c18be707ea3542609c4851a52454c609558781ba55b21ebc50309fe169c1eb4c358a06140461a43c98792363aac0c07d07b155fe28184fd086931ee63d8d1b0a06140427e83c51b1e0f1c1d68435173e34e43e5871127512c8624f8b20aafb00fc1cc53338be611aa63dd57d17da140c27e824d18f6364c2d4854d0b7e4ccc21a557d9952037c014850309fa10dc3e687a7235a364aa39c4f728e555de37f8372aae7169c1ee556d804a0182ab5d26b0a5a4a2aab4c61b0c3a2efaab3c35b0c761ba2994c5ff05254aee09e9329257555862e987092ac214642f355658c2e1854488556188a24cc2aaec6010bfa1ba2aabc66925fd55568a793f086f30a0c1bc5547887655163e787a8aa8717dc2fa86e8aa8319a471d553d8aae189aa9ac689064112be2cb84aeaa531c048bb52558dde136c30b867f24aa143a12fc0bb04bd54963ce879f0fca1ff4a3d950127e2453c3f7551b8266))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec3bd536989d6045a9a7c92104ee278299dc61b0c3a1502996c34523b1074e0e980eea64b0b9ca2949e593ca0cb44e74c4998920b5c16989e0a63b0f841d44aa785ae2a9a98dca99132e09dc58e4af9866e2be2983c4f90811452637f91489893272c1718ad88473095c2d48c49001208e222fc45f1f8d4be62d48c4aa5b308bc9cc529784a605ec2044b21964255d23a9c53b0ea54a1e94b9286a5430674137529784e609c44bd528792be09dc55d51518a924542936c029240315242af8d669f1b08447c651c3a61a15ea5c7c54901be2e3a290c02900f6026c396873522961ebc11c8521071d46ee21989ea9df702ac9364d8789ee10226c2c1c7294535e632294988cdf19bc67a4803896e30c23a9c2412281118601f855d070600942a281db00f616a440187530f661c6c23093a88ecb12fc0aa47598eca1dcc13e41ed8422157c2a28d1304ae1d943ac87150ee607b42bc82dd04f52c160128b049aeb09546794d618aaa189a69ac5c32276470a698c13d065e05923a2c74522c93466297853b0c4d344e12b8cf2945728cc1598a2a9a1b02cc0c14d0b896e4e72683c6af2a7933fe29d847a99f3142496c4ce7868e4b4a0b4c0c102d10c2e09e830a95bf073456f4cdd825a19148b282cf03e60c1266dd343063a1a3431344ad807e083c2b08061095a4d3a668c353023e1d423edd24709121f6c3fb4cb58c7e0c141664ca3876610ba328c213042e194264ec70906e5322e34491ba98f70d1cabb4c71988e1792632c52d0a6e189a613c32d061d131638284c4984709dc177917e897312e423a4c179862358a606c45d26ed301636e919905992f762c485930a812f062a685490a9e44625c7cc7501392dee29a852f0b3d2d7617283330c220a925a6c63b05952d162e785e2953f20d41ac835b06ba322c5a68c65168a2d745e08ba3196a2f745c78b7b041e09446738309153e2954156823119a12f765ae8ba3196a322c5a68b4506b21b94369835b06ba178c558828315492e3e5c78b5d174632d45e08c8b169a2d14632835906ba09441198ce7061229525c7cc8b106a08445ee4b5d991620d46028b4d18ca344c6458b4519e61d943ac8835031233e45a68c651a26322c5a28cf32296205c2d48c4b1a1a0ef45a68c651a26322c5a28cf30ed21ccc9f2809516f634cc9fa4b4d991609345e08b5d01b62dec1258ce7169a2e3c65a4c05841e08445bd8bdd988e34325aec35d06b24c6467f8d13049a2f042d3824b19ce2d3465a8bdd1a662d749e18d190e6a207c3eb4bdd8496339c5c7cc0d171e0a7c68c4b8fa48a08bc14d8cd096bb0d741ac931919fe344c1268bc127ca0e0441a81d916f634cc01e93c30e5a1ec4387957301f212a4683939d18192d3661e8c0c968b20d412b8c64967f07040e2891e967b1e7441487e50e7a0bc4379947b0242543c597950926d6151c01f952496674fbc7244ae986c632745748553234e308a574c1b1166610c459e81a101de2f7406f83c51a1606b436886df0416089c1188233059a336c8c58b8f15d24de42a78d870cce311259ecd85078a342c2a68b3d0f52206c126916918e12cf61e28d0b0a9a208c6238b8e966735841e583629653076c03d870e964f208c3d4881b0a9a16fa590c2d70f352c1606d93fc8e1b1c344114ae98a12142c01e803f19b91a8637786a0947f3c042418efa8efb0534085430f85b20a0c33f86110efa1e143c7830e93d3137c0de933c93cf135c98e47d988ba185c26a848710821fac3ec498b89ae4d4494b88408fdb066c8c547e38d7e1af422e849109661b1e3f687e287b353fc099436d86ba176c37441958a0606541b684ff13161404590419593160db41ec86090d8e140c0c681950d82140421884e52662127c2528b05164e279c17894a489cf139c08b498b8a0213f4281836d1646128c28084fd0a060db4591898b07b21b1c0c681950d822ccc31286090bf627a451f94a495cf13ac311415182a2305a56fc34525a528fe16882df22ca2b7a4f7c4a30c49262e2ab83d88f974c9434f44238e021bec30f436d86da108c1ec84310cc64cbc212c6a90c450db621184250e160db4573849f13dd10de0e88370884b10c42118ae706da13fc27e850116760b4436786cd073e10dc4f98c310f950db65738647147e108c36783d90c121b1c27f818d032a1b0428084fd08622ba459d839f085a27cc061864d28c6262c212882f01c2187c3d0836d0dfe2c42574c50108461c1c27f849f16792b9e2118ae709fe140427e8b3b0e062cfa573c49f08460f6427f84fd0cc62d3251fc42315d21c1c51f8ae70a0213fc59e4b0b8f424d9a573c42307b217e436786cd08622b9a574ca3f07b217e421186cf0d9a13fc28084fd08622cec573c39f086d28fe1ec85f908461b3c365843107be109c594875e886f10dc21644fb87be0e7c69a44c585ee2eaa211c4310846131427d9287147e13ec26284f108462b9c26249ef89fe140458582f113dd2b9e218933109fe0654360850117662c2ca6589ee89f70f6497c84fa947f13fc2808bb3147d2b8e2fb85f91911131627d864707b2188c27f84fd0a02108c59d83d9086213ac27f84fd0a022cec34383df290617e42624a4182a61a4418e44fb88462b9c27e850113e2108c5738b4509fe13f42808b3b07b22b8c5208ae9168e34449e38b5d09f5) (ReplayFast.packedGroup 6 0x477445c88c10c7212727cec53300260ae4461474f861e4c2426c959f003e14fc155829902ae1d3c47788d30a0653ba3a7c1b9099a3e74463850301720cdc16b874f027e232c27294f311991d3e08f83530e9e4d327cec1b9099a558a187c4d92b3e0c3c05c8870861f1364187886b19a71fccae04b9b8cfe0cbcad3430fab3e2e6c984830f027a21b25cdc50310e10c3e984830e91e70b643189406861f0d4c0dc887d10da0cbc18781970f2a573a187c53f0a6614f429c8387071604640918873093a18e4187887a90eb1b74135485b8d9a1272336c8751a4e21b2310d5a30c42568c63d82d126120aa427884d9099a567c336809510aa572ca8a887890ab06e447388cd10ee140c05c8351027a2144349c74f02c119b6ad18c7b05a24c2415484f109b206e4266959f070a0e242758403086219b428180b90d26233443b8351027a4754428c3870716047c090884d917a358c4794693803e055c009810f10f20b440dc853f070a0e2c28895150ff21cf409a80db13022bb2336c3870716231c47388e510e22e6c47194ad1ac622da26cc4d910be558443044d9803214e41c3838b09b2213c0de88610e121a4c91a8575109a219463d834705a24b4c0ce866d0456081c6b182f710b6334c431484d8e121a4c984945710a91a4e218917689b3133426c884d10c6218438491b50c5248a43498864909b07349b895c089b3073426c918d10c5136643087f310a20ba48da92d510ca0c8c42684ab8386535a154d5a30a66004c25582a905731fcc0f142a990a60aa426c88630c622184ab0885f0de6567c42c85030a7e007c1c38389236a56f4427885d09a60ae419193d3067a2154141937320ae104482d42b9aac2217c37992d3033a213433681e526de2f8a154c85309b2218c430956110be21947ce92d525a6213c0da819d109a0aa433687f903ca1e2415c4f9d90ca136443193090d270c8c429830f10a91366299801309b20bec0f144d990c213642e980190a723e740ce866d0b32081a26cc7090ba60d7429f801f0a7a0bdc31d918d2a6e06640cd819d03424cdc5a6925b0dd24f4c18986928957568c26c84aaa2372434379890696b7309c45e478fa24e09ba1a4c1cd069247b226cc0b3068a007c0098113030912aead19485012a4c24ae384ab28b257343c784d916b618844874d318a7e14cc3134b5b8a7e006429985390dfe564463d834706ee1b5c35c819d04de081c17b86248a2b0d1c35c44d989b2188428a478fab7e093cae146218e1248e228ac1b90a2a34c44674515a3261fdc69e890689574c2404a853f003e14cc3f984ab23724944a6495610646093c1a3911d05a21884ae18515027a1e3c43e947f11851e3e09e878f28fe22fa3c7c87528ea21ea28ac8b310da2344a8988d289571fcc0dc9309012a567cae684ab0a2a231c45980b916b6234cade878f09a6232a5adc4fd1a7a1fdc400919316b60c8cadf886d119604fc6684b5ba3a22d6cadd478f98f621b417d911b11a11456ae69309003e14fc3f982990372515c195941109a62d6c3a191930f1e1fdc99f8515117e1bcc2e985991181504627e941129de230aa08d5bd18f622ec43a82d105f6504448044ab8fe606e49848095119a22f4255890b2b7234c43a1878f2b9f0a0c6ac44ab803e0e241c595bd068e447447e832b095557361c2838908620ffaae5c43311d5572616f9410ab8f0e141c483ff089a2242ae2c8831ac6222aae1c38907164cdc26181a50dae09b2ae0c5330026078aadfc38907164cdc26181990d960ddaadec38907164f8aaddc8cb02764cdaa77c283112a007c009887d021a047c16b94ef1db553b637f833d29da47c2adcd3092b711366add84d909be23f2addc88f09a22232adcc7f32b72223c442888309a2309c4468893266e06649b855b989b2137c47e88cd117a4cdc613819926e22422adbc4e109b6223aad1d5a30ba62372adac387071618c431795b3916a358c46b55a391ba0e141c495a32b6311341ff55a5812a56b2ad1d5a511ba568c257c701095d568e27b88e12b56236c42b81c709da236433e88df107e0c8cad883fb2b4556c61c283892b5f02cc20155a5899a567c46a885711ba56ac46d8433038e221cad7917725e61bac47085150fee464cad255af889a2372ad6c44d080556ae383845122ed56a6228838507120ffaad3c6172645569626f838507120e2c20180951a62231469388d9066e2d6aad1c32d04a608f44624c2d87120e2c3438c2cab1b13b4ac6559f8bba567aad0c8c50cfa349c46c559f870e0e24066842eab3b11341e955998166101aac9c5d1084d56360a49336ab17112c20055898882109a35dc0cd0d7555fe892922889573c6c79084ab1e3d5516a119197020a045aa9bc2f706e5549617b863b0596066c8c645838a5a14dc2c18b44aa1f180423a54ffa2564cd2a62c1d123195296aa28438a947557423d5231867e48c2503ca09142a309c5035499811e0fa218ac5b5062a0922a2ac2e328a94dae08f82df26d51dfe19b877ea9070a2418152a1a5420dda350c6170d4151ee9da894aa8c7266413b8b1ea8a709dc58b46a189b61a829a7d34f13654fbe36586068147050c0e581b301de028c8974a2f896e13e2194d537065228bc19a8b0086530c9c1944a85950a10cc54953e5927209d45105377833a1b3c136513ba2d2)) (q (ReplayFast.packedGroup 6 0x13dcad840a1899e1af48aa86f308821a0427f86fb06a20e1c1c58893224622244458d63110602840b188810b9620143fa905b0a25028637992230ff21fd441488050142171c3494893899e1af40de889317c51c7e35e838707120e2c88d890711fe455426788f51ac622fc46f871f0a1e1fe441488ed02c622bc2e588eb087a2e4a476c63105ba4ed432683270c1251cc448471f870e0e241c58431172623acae585cb10c222bc38f8163243e224246fc3870716455447a8d63117e18c434084fd099e0d4490d880511221fd428785130862071c38f886091ab06f426e88d1a41e224e3fb919329cd218e22e949685730e141c382b88fff172c457474fa29e450a35ec90d0e9e24241c4838b0d7a349c61688d1122219fc3778f9d09da224c0de832f027a569a35ecf9d120214fc299886309ee1894449813f0e9e24240de84cf088223b446a88df0e86464c3f587f7241e144435e89e70ffe48e6206923891bf0e141c495a502c1218e3a7853f0a66187c48884f910c60e141c488de90c70e2c3a78909088223b44318433247a185c2269104a47b1104476874f121210cc1c28389247a05e4ad6523d870a113447bcf5709063cb23a7c90d2b521394480849f0e9e23da91cc385070e3d0c2418f288e9f2434228874f11da117491c8f3d870e0e241c58f471e9e103479e5239921a4ad446a521d89063aaa896c34902752f8e3798be2a23f0b44abb4cd3a47a144a5aac6ff271127a60db81bf109d23761c3838b0c5e44b23d1c33305ca1e8a43dc389071620149c7867d19a5219e1c4838b05a2447c433887b24a24cb448488930dde070c19b84df248e1fdc8c98b5523a22372433c2d10c220bac9288877265a219c19b89e90cfe19f4336486b8a7e14cc29e8539070e0e2c317863110e6358c43551ed85de3152426c387071618bc318884c964f02e405b8b268cdb0e241c5866ca3a30cbc90e48b7870e0e2c45b8d6311c50d0e1c3838b0242047c1a14b2f8de60e1c1c5864d165e44b63188342a2470e1c1c5862f0c62571288ec9e9267a416e0e18866a0af4f4c8f6434f869e0d540b188ac99a723f469388cc964f239cacf88ac949b1c141bb48e189ee223a46ec8d11a4e240246dc63b059111ae28084ff08d5236639687b11759235e38291ae91ab007c0098114918b567c89148b581b601f42a6870c91531c141b94899844e081a443c54d104521be2a68b2680c74d8403145698ac215a242bc6750ea31b5435946938aea178a1a1c8c31ac623ea09dc89911b613f442b875111c2058c4548355070a0e2422188d50176113c09d886f0e3e221c0de83430806235c04a88b50d251c7e1c284f7015610221a1c86f06861fd438f486f8ea2238442b8c2d11b2113c44c88db070a13342698a4d08111c7e44c88db10de048409d875111c230b446c87e3248d0d0e42b84430276058c45488d50176226446d84fd06aa44b438f413b8ea2238461688d910ae04ec09f8141110e231427b83432709110e1c383890885226642b875124ca238242bc8dd070a0e24ad688570ea223847ce84f111b6334c27b8887037213340b188a9016e0254071889904e6039439b87fb0a213e761c283892b61110622088c099a710c421988dd118223523a8c751110e02cc46e8385071256b2526c0ab110d237e055955e91830e1c1c4959290ff0e141c484f30166562a3a8c38507123e7446d87510372215c2298a4c8ea3416c43f88df0dda415c669816311520d54ada8f9d11b64474364813d11821d4445a88d7225b0484437511d89fe140c46c8bb311a9416e82d81b710dd416e82b838b0712231469388d9027e21fc46f86ed2b6a058c454835519a613fc36488c10ea222d4a6a88d6916b0e1c1c58d63116a047c437505787120e2c33f95a09f3b334c43f88df0dda56d40b188a906aa0e241c584fd037a137c92387f50ffa20249c795a099a7058c45483870712171c2e588dd2b122352460c16311520e1c1c480b70176215c46a84438886552a43fc87f11b606f437783890716230469388c5173704f45cd48c190fe236c46c88c10946235a460c4df037a1bbc89692f7248d21fe46e816311520d541c2838707120e2c228874f11aa21bc28180bb036e56a426684e511b2100c09f809502c21d0c3f5871f225a047cad9474f870e0e242e88447084d13663778337037a569a187c885112a309c44142b980e20f4a0b1c16305530e141c4844f1499058ead182a902c60ae418784d9261246d46528705121e243461388ce8b330cecabf44d991220c3e26c959f0ba655841878adf1112223c43f843310ce57242cc8892861f082cae042b982c6568c15484d9061e1d3c15c932d068a0734acf83770e0a4abc56f8877038e572c45f82d10a7e14cc29e8539070e0e2c6b1887310fa264c43d42b98a66004c15c88828e9f0c3c8da8866861f0c3c3a795c0861f0c3c26c81bf099a0e1c1c588c11ac61fcc8da888b10fe0bac090805b026e1cf43fc8513111e558444848c1a36a220a3a7c7f311062304310c1cd26e10c3e29993092b3e133426c830f00260ae2187c883118622cc0e692af194a0d1456f832d06e222f438295cb05a252cc4604163ab460aa426c84cd2b3e0e1c1c581b90c424c24187874f1f3a334c45b88b30a0602e41968351027a19fc0b187430e921c7c41d81190242) (q (ReplayFast.packedGroup 6 0x1fe44149565003a14fc00f838907161e8c09d840f052a23cc4598d271176022c2cc8882881f14342314401aaca02d400e86bd07120e2c4698d27120a133c1bd87f910522cbc175887c85bb1af420782dd0c1e10f447742dd85ba10f420742dd880202d400e86bd07120e2c47788c711ce1bb469384db06f623943fc87f50fee19f43f288290fd6208434f832305ba22dc317845d0922063c92b42dd8c62501c16882dd11d6327409d440f880202d429f85330c3e00741c283890716103c872910508fe442447b8441118e349c36484f888830e1c1c4838b088210a42138b93034a1b5c2659300881f1af430788808803112c35e838707120e2c1a18b930b56073c2798748868702d400e86bd003e004c1c4838b0686183c46988fb1a4e21fc482810f1f610d0e05a853f0a66187c00f838500260e2c872910508fe23dc88484f3021d02d6218853f0a66187c35e84010c261e5c26680b506861724272840f081a16ac3ec86ed11011f6600e86bd070e0e243ec88e511e219b4aa589e927991f6629f85330a7a14e41c3838908ba23ec471888b10e6552c4f48337216d103e00f8013070e103a2e4c0b50f2e184c200853f0a66187c00e801f00260e1c1c4838b09f2349c2e488c7081a103e0878f42868702d429f85330c3e184c3ec40b58c261af4307889507160e2400e88d31a4e241409f840f090610c400f8013016a043c79e40b5912a06542188387071216ac47788fb2b3e552c21488b110ca02d41aa81b910fa0d0c3f447978c26103c29f85330c3e007c00987970fb211fc0878f648fb3007c009838b021e3d7a3cbc01f00260e2c2428483021e3d623a4c01d268a231a309c6132aca14fc299861f07161d24218838507121b247af474989da13cc200853f0a66187c35e87d90f2e11743a447d988620e141c38389081a3d0c364c1790805103e20786c909da559429f85330c3e0e141c590e9081e1b241c48431070e43643cb845d0d7a13cc3a4c74908821f623a4c6bd0e921f6647788b711ce12cc438474988620e1c1c4838b0e911e5e218838707120e2c47284410e932e4c98046c9881e184e21883850712224a207c01f070a004c1c5840f021e3cba2e4c441119d103e29f85330c3e103c1c2801f0026043c79b45ab870e0e241c5848b172622dc47788892a3a21c2207c401086214fc299861f003a1af400f8013070e0e241c5860f11a6349c482845d11f62e4c477810f2471100629f85330c3e0e141c484012aca437a200c53f0a66187c1c49565081e0e2c880847f08023d340bc8431070a100a259c6310b55103e00f801307120e2c2078483021e3d1a207c53f0a66187c00f80130712043c7a64401870a0e241c590dd21fe120c881437b8de6143a187c63105ba1932050c387071623246b188b2803b007443f801d06f61af4364860f0a7e14cc050861f060e007c009838707160454196830f1e4e358c1a6888b08961f6499884e5111900761bd867f0d921af400e888f2b6e183c196911c803b12cc20786bd06f61bb433f853f0a66028430f8307003e007429e83850712183c26d89231eca118c0b18299049241947e7830921961a7c0bb883b08021ff4a5845ab85be537a207c4a708c61af41bd867f0c1e12cc491813b039a103c318886b22c60c8c96988be881f248c0b184ed099a16ac20788ab0b96239422088fe8b5713f4376867f06a20e141c488090ffa143c21895ae881f248c09d81630c1e1334376867f070e0e241c585c7081e16ac5c9842f086206ac287849d0ff21fdc36688291042501c34f82d106462eaa2d5c7ff11d5103e0a0892302760734266867f0882103c19192d2881f1c2430786ed107e1a7c0e38839107620a43fe8797280e143c93f82d1081e4e2442c44b386f61af45ad8463870e0e2c934437b8d92028435e8387071622541bd8d6311f621fc48591552b1a24121bdc0a10d9222541bd890b256a243a1bdc0a111861b2444a87490d7a23741a884fd0de6226c4828141099e219c3fa87eb100a4a3c259837b11de567c3f1437b88c616ac26788670ff220a4425837b070a0e1c2e585c9082222c40b182dd165e184c241916d21ad226e05086c92b1a2252449c0b308011f8e3f188b090cf144c0e1887c8e930e241c586770d024ef448246c981421af43a488670d92242c37981bd11a11f8e2e588808d931af41a880a10e92219c09e83870716224c36486c10dea243c0b184412b5222c447784e5017624143f188fb1ac6230c43e82df068606dc8ea47e38fc60d0c43e489387120e2c33b868129762412364c0a10e921b24440c8ef0882243a364c6bd01421d2443388dd121e56a427289050d9256ac45846c98a0604f41a883870716172c05d86c910121e5c42088fb1ac6230c43e81b719a1219e1c4838b099a135c26e890510ce242a3a4c4e10e91219e99b84c303321b2c8f24749865e1af430786ed0cfe1a7c41d8749107220a409e934d10ce21ac32640a1985a028242ec3850712566238fce99243a3a8a050c0a10e3e21561c2838909e20ffa38fc44b01431c7c050844d0d2623f435e83870716215409d8ce7101e066c25386dd09392156379885d11822394a8088010f42038c611889a8d270e141c480ad2abd028638f844d01420c1c1c28389080602541ff88e1099a1104056885510bd02861c283890142) (ReplayFast.packedGroup 6 0x4cea2c1c0130b05220e00993388ea7004c3a9488180262f7243fc013168121f60098b4482a3004c0a8487b8026522a0a1c013028521e600994e08b1b004c2c648778026545a439c013254521c6009956890db004ca2f486b802654e2434c013177d219e0098c7890cb004c98f40bf802602fa431c0132559218600991d290bf004c97545cf8026173a42ec0132281216600991a8830f004c0c3485580264642429c013225d214600991308043004c01045418026150234fc61709b61a7a427c54d109114fe29f84028d271bcc349484d86824b0a33ec6f50cf9212e38295368973180425c48438e1245da0e4c1c9167d2106112956a80cf053403348398dee4fb20cac195183520160ca8c988fff065468247ed832a2e1a3f4c1951ac91f960ca8d5e8fc7065465d47d9832a335a3cbc19517a91e560ca8d6a8edf065469f4749832a356a390c1951add1b260ca8d24818b004c06246c78dda52ba35ac32b0d691af616c92988d270b7ca4a467d85e254ca27ac1b709e919b631f8c568c670b8c993461f866e53ca309c63f22e50ace19282b28747032c1d145c98376541a2d5d259233514fe20484ed07d114f637e92c68a730654676453385920b1c366819b06e9118e17d88a888b30734973445389ca4cc2221c6cf25d91106367819d2315104636388408717016c09a438985920b1c36687ec870f06dc6ac84df0f2a1ff416e43858a9e009c15687210ad10dee32b86630dd10aa62a48d6682c718dc2b9413b89ae138426e8b4e826f2ccc7754123837a06ec0dc897881434a1ca5f408b97a20d9a00fc59d03c500761e6840e80330bec63d40138552007425280a12b8204dc00c853f003e004c14a811306f622fc47a890710f2048c0b1942f0276243c17d808b1de60a0c467437b81c657021a8d29d034a210a154d5c101c6007425295c1003214fc00f838500260e2c483887905520d4409d870526e20bec0e68373021e0d1ca9e91a086a3218409b88bf014223d4091801922421bdcacf95cb27d50d3e3b78510826f007409b82f92b81058e00c801d094a241ca3e917e826f0e1c1c58d63069e23d443c8121026e22840b18019003a129448386f72a1248fc430889103963bec00e81ab018248941a1434f826e00741c383850d260d4215cc4590bc904de0b183870716358c00c801d01c621e447a81c1024204dc1a789070dee1674a0482b8826f038c43c83870716358c47a812102c607041af801d003221841bd8055026e129439e89070f3a1bdc955917f118a572a1bdc0e310f20e1c1c58d6311ea04840b181c1003200741c2834f120e1bdc2ce940907a5058e09d801d0e0a0dcc19c837a823318cc43140198232058c00c8879003a0e1c1c2859d2b39058e00e859d079a00642f288788233046400e8385070e058c1a8c59723fe56720b1c01910f1046608c801905c221a208cc2d1023204ea05ac4532a61006600c82d1003a53e41c440a18946007200cc2d1003a006429c8351016a0b8c0b182090142103e2ce8234816b02d41bd838985c604ea1bdc01d0a7e007c14b952486a3007405a82d123fe0f441c483510c760dec207813b0e0a31ec6988674881f038c890435180aa007425284a305ae22e445e88530a0204840e180b511660d4416882e302c604ec09888a7265a1ce405b94f711050e26168801f070a004c1c582e3027631ec0898d3115d90dee00e853f003e07cc14b88da816b0b8c05a434f894a00721a1c63b05990b763779246823353e400e40b585a2007409d870506720dca050c2d705ce225a045c37b0275007635e82dd003a022c178840e81170e2c1c4801d1a4e028416e834f03861af437980b50116448c1a194bd0a25022e00e808b268602d429f801f070e0e2c9348294803b028416e834f03861af4045801d110a104461688cb099e144c3fc873d02660b7404586bd05a20bc489640a18d7a0d3c37982dd0116007408c920f185a1fe446587e5082248fc16f8c0d0141104616e801d023e0484050411981161a241c586bd069e1bcc16e80b5070e1104178950b247e04642538323093a1b34208444181161a2409d86ff067a103c208c6bd069e1bcc16e80b501160e1c1c5920f0ff220a491f8119094e1274315864d0c121aca207c08b02760cf488f434f85ba02d404586bd069e214461688fd081e217c0df8b2708220bac1ec4411816a022c44788e110b90f6627f83d8881f02d404582dd10a2007446686bd23c6223c20786f52995103e05a808b185a23f400e88cd23c6223c09f82dd036e110c47384ff10a20d3c0b1813b115a1bfc19e81d101760dd416891d485bb0aa416e440189a651aa16ec08b05ba13dc42e42dd811630b405a82dd06870d0c26784dd11190d0e44784d711f90b7605a86bd05ba21dc3798513241e071c42742dd86860b7422e801d0cd90d0e20087f910521af405a88770de6022c29f85330a7a14e41c3838b0685100600e886c868721cc4358d630686193416889a706f70cf4abb43438c2a1af216ec6bd0c2a527a031c02700c502d6045844b10a9022e04580b50686242a05ac6bd0c1e1bb404582dd0a0602d429f85330c3e0e1c1c4837b06860d3c42688bd10ee0b7c4839407089a209c87e90f9082221ea1a1c49f06850dee1c3838b1ac6118c1a1c44b0685022e35e80b50802136c1bd88010f42)))) (q (q (ReplayFast.packedGroup 6 0xa3c2a04b938dfe4a825c8c55d05512e1e465854096ef095c8a84b738a924c2a5b3c0110bfd2d8e0e880ee96b700f42af8b90969f1bec3114b4781fe00825a2c6970d3a40125a0c04329192cfe8e693c0967721543584b3390fe25da597c85109392c9e1f48b2582a2131a584c19f035e03ba574c87f09852b8636686dd0bcd2ade0aa81b294b71d4c2a049f796120b6c57049ef8d3a1a6c88749e992ba09c44bc49e784ea296a4d3d3c116521cb22ffc5ff052925de2d983e8922316a469a490f87ca16e2486c27304ee2ada485c40d22c124260778d09021602fa0a7c14f120f052c01049058e2a1042480c02527e91f263e48d3c91ff4ffc8c194ce91fb480c20148fb89c2477247ac04f009606ca282c0270a0923c69e385f913dd23be47788f11ebe121479748f188fe120479b48ef96c63d92476cd6d18720be48b248eb8de651c48ad936a91cf18eca4948e5839a051c19d817c91c7098ca9f4005800a4c0a2bfc0050afd0dee002837a91c3001499448df800a528a009c0050025196e002865a86db00141b648dd800a30ba466c0052ab9232e002954291930014ab348c3800a33a245ec005196d17fe00285fe916b00149ae4859800a4d92081c005020521260029304906f00148fa4267800a099a3e5c005106d1976002865c8dd3001442c46e7800a457a371c00522991b7e00286e8836700140d946d9827a19fc3e546d184e209cc4bb45ef8a6e17f4167955925150f6e29183da845b011c11692888a1735042068d910f69142633386228a0f037442444678a62167a1b1c3ed07a508ae29b862483630d1418241a18b4e4f52002c00503420c8c45e88c8835b17eca9e41a984564fca0d0c1a1000a22f40d641a18db206a41b1831f0342001445e8c33000a17ec2ab81b086c70d8c12682370342001445e8c47046247044618467164a2fbc5d08d1d1b2a22d46554467800a17ecaab41b1a8460a4c00881e305f24d4a0d0c5070a12001445e81ad234a06841b141ad8dce2ffa0d0c005046222f48e088cd1821001637384670dc61b640d881ad0da214240d081a90dbe141c65791a519b20e0c2858ce50bde00146678c0706c6311c4628b77059a30fc1378c852682076418f9429049a335467086b3177603a42a585a70d32036c8b6896b03d2258a002c4670dce32bc0028c06918f01ec0ed803d11951b9e3738467053e231c285c50b06c5231e61988c706c5234e00681e291a308d48e048cf84ae1d62373c4670dce233c60388c986c61b8c0d881a1188e08c41258b6704a223241368bf7174e2fec0748257041e036c49f48cf83ba119ca028363117a33641c180f9188e23145bb82510496338461f8bbb18c2321401e802500f6232e9878d12918f4bc467246e79816119c45e8cce88cf1b440d082d12316119c1b181ad0dbe1b9c165866715b5226e48c82d312391b9e23383630aa61b9c37186d903621b4444d856f044e078c0068011040a4a74a11489b88ce17ec0d08363035a0b44368918b0aa61b7c1668adb052a004400f471b8d2a50b2233c3630aa6311c16881b1035a1b440d086df118e079416688cb234e462c233829d05421c6c12880e9000a2edc640889b16e5001600294b715d1226e06d859d18891c6e16880350dbe06b41668c470db206a438d8cb288cf0b441b188cb280a00d436f81ad118e07941668c470db206a46be846719ee0a6c665871b81fe4d0418f824300420ee444d446787062e8401e8cab03ca06c4371826f03b214240d0850704a2092c0748bef18fa365401280db00f6344c12b876912b62564233871a919730cc46591c10a12141c14e8c1117fe4694466c483183d232e0d081ad06c60b4436f88c703ca0b34368918b0b3a2b6a463c363000a2ba4463829d054223244628c3b296e310a464c5530dc606c45f98c0b044e159c12581e304da003410248c786c6316461988c58aa6089c8d348c39822009c5b348998ace2262460c2d715ad22fe016810c917714d4945450581ba1c321b2c58b0a81001636c80050da2133435b836304a20d92002c0050a0a141c09d88bb099e135452548bb8a0e141409d8a4709b6290a285c66723f50d9626683c507961022002c005099a504a002c8bb0696501445d8177117e13541b285050a12142c1a28bd9000a230466c8673094d23062828b1b05c627f245fc36511760c8c2828507068a0d2c58885070a0a2d3c37885070a0a142459d89f31163070445843659176141c26d84cf06ca0d2c1a28b1486cb22ec1a584cf09b622ec191850706ca4b3417189f686cb06c421891db06c922f69788362917713340d081a91a19142e28285090a0e2d1c22e8b4e86cb133c283850b117610cc1b248bb89b6263a45cc6fb0bcd22de13a827714b91d3e9d4821f0e9d22ce343944a91431c546bd82ab114122c60908b82915f35e418048ad8e0649da072c1c701c922ae634913d17e1229e225840491434eac2be489b835a06c402948978d1611cc644489189da052444848958aa2189a449c5910b0e1502448c1cb249d15be2b7856706c5223e0658020907f071c41f488d8d5e17e4a3391f08eb31d64679488b8dba1b3c33a4889869606122c0c037274115fe2b385510cc2457caa185b50a81147e2fd855728460a4c00881f303c510462c0851f0afd028e20881188027004c05148858026) (ReplayFast.packedGroup 6 0xc1417e867121ba008490f8891247a0aec23c828911660d34915821106523c8a91ec10b096e102291ccd45060a0bf41ad85b30bde0eec86e90d901424d7c01780730a7e12fc91bc1d7106d487e4bb8c63119135ae9af8d6b093917be8e082fd06b60c146a284a3243e16cc2f78111197a49bc00d853e8bdf53c433584090bde2bb205fc35b004202fc14b83e70122004c9bf84f88bdf0d6c25b84b92796487460885ef00364b922d9c5af0b663042912c4b715d9487e18284a30cd635148918d370812487457647ef9dda3b8c2ae87ef0e2220342bb521d896e11da7d0cee10052392259fc5a9167d29c64208fa114e146be12991af04921b2c18e88d72905486e935880b0aae3df4818821527b511062148441084d33de09a81c329c9278e4f18cf705c60bac54052118c3a1ba28ffc705194947f6984945a926b10a4213935f033a06ac49a511d8e0a18ec88e51fb8b6a16c432c51f58df22ffa8f2c6dd10f5469654291a4a3c753fc9af4317961210242018c190dbe12f41f44299862e4f9c14c512f848244ba8eecff11cd63f947f78fe70a9a349247ec5350a5e23f28eac4a723a745944018d62a39b1a740ae94c683a710240e980bd19ad190e3218645263a307a8ded17304a546a623b84b708053eb60a38faca2e745cc98c51a594d22a4c08389b2a33718c408f9464a32302fc5b15183885a45fe36e86d70c0e21a28b9ca41284d315e2018c570811458666b840888cf14dc233515f896e49a243dd0d9224621ec050513b805e44ec050515ba2a22a628aac99904e62b3a51eca3d127210cc5245151959a09cc4cb4a85950a25328a7ca8b15362a4ca5489b2a29b21a42165141859a0f34a78513b90160322898cd79094d44be0ff8540a25b307c43942ef85de2cda891c01123f944866b685710b5543762268c70909343740b58848a23f4e1c439511d85ee55c234fc6ef0d3d446e0e18132a2071bb48815119838253ea87fc1b721fd444e17581348bdf18142f7430f8dea0c3a5c7c029171d1d4e29787528d171bcc90740678d16019a2b7c1e50add0f660db83d8a20b06dc991470d804e1c32881c2df2a21440619b95a690df16a44374cdb828e336a5c1c1c1170543fe090951a8d8f184436350f98a9a44ea4c5c32b131543a61969254865f0cbc95d50df842e510a86ec8bf01fa212286cc00f23790916010814b8296091247ec53b11f912fe25f84029eb317ec7ac50d7827a4d32865d0cb13be0b9c53e50cb85c60b844d850b790a60b2a82dc2ef05da270258cc24b2a4527564ea8b189183230417182d313910916122831e88ab3f8c6ff820f1f110ae615c84549fef4f0c96e916a8573311c15c4b6796ce078a7c6d0731fc608746ff4f75807a157c5b74a97a77e3dd410a900094e342647c68fea945b28b4198832b15e928b651b83251459299e5338a97152a309c5384af9952e26c453e8825141d0a3e97a8166848b0914147831c85670acc57c4fcf849a4714a9e4fb18b9e333a7d6c08d0491115622a95309f3b0d34a9f8252949f28cc5274f658b2e1792605cc0b0dbd160e38085829ebf1bec35b4f598bf2042a7a3c5d3254d3cf647a82049e5f163c2a04efb894e13e42378d629c9f1a6471c4d95a422144a6c8c6f30c2a53749074d8191964bfa6bec6870dbd35ee36b86b69adf06dc0994d6b986217bc23d4d6782424a926b2d38501564a026afc53d28ed356e0f282030adf20d42b74d599af235b46b145e18d961b5c2f04d418a8e2d6a69fcfad1ff63dd47fb8ceb1ff134f695a84a69a6b15249d68576850f03e414349e385ce0b8417489e28c8315042b9c6410ae511ce2398116948f133c5234d31aa8e49d2692d2750aba36025adc21716b534762969236897f0fa425f84089a1b023c0a883e89a0b52948d64ba79a8210345d34ceb8b5a33aa2ddc5bb087133ae03f840d19d6350267cc40d2722565c21c4cf7935e0b944da4ced936e0bac54e4b85a2ca2b6a3abc7570ad101965c2806499d315242a2901299cf06fc49b4ce59eae0a7477c4ce1983e0b2a66cc1ab0bd609ba617cc2f0811335e272929299ab100c2048cd189ca509a553cc1f059d26e64dc82eb154d26e64dc89c0999f16e42a04ccb841e48aa65dc68d064132de3fc949a93730b644dc4cb3833e06bc07448e78e0a239a356c8f504011a9e35386ac995f0d74135826d009631f2655c04b040d326627c83fe990b0f4c251955099031be44644c7d8ade081a460c8c113bd302e67c86410a8115ce1d285728d43070c350483f838e20fc361926296332b5c6058b1888e311c42534b15899e136c58a4c7983862472630c8851115316643f950298af12dca134c43a84e13ac2044c3f820647aa61dce4f1cb6120c72946ad8d5a1b7a619d20307fd30be5178402985b12147874c1f8c8618fc2a044c990fe054426446658b661b7a32cc6590cca1b7a60dc10b0189304632f86710dbd303610e82a898170b7c4ef4c078112033a5ffc8770ce92feea478e8897ef0dc41b9819d259d2fce01e8bf181c254aa3e1c7c32226120c88c4bef8ae621525f1d34726212f665ec8e9285b7259c16d897a97bb1bec43686b297b3037c06d8e1897ab12148674bbf8df21aca5ddc18927721d725dbc54d294a208a0bac6d50d9619d20b7c17502de06ca5d3d59b08712e86a528cf4851f)) (q (ReplayFast.packedGroup 6 0x72c1dd802f249201b420490dd24d6155c4f182d1111621ec60c852f0fde044429880051a8a128c9e585b280db0324204806d24d6155c298852f000a351425193cb0d4e538c0b446a78fde05a608885b2819301b4584802f2492072c1dd8005060a421474490792132157401482a914e24d7c9468169019116ce47b8f4e80db49ac297802f0396351486e90d9014201b489d807306ba14fc25f840919a248da24bc6f90ce9072e0179249000a40b467481cb01a239d48058029071e1ebc39a809d02ae044477341cb800a402c0e589e3224649ac2988557094647ac81884832051072e0028feb060a448c93592d90a62128c8f58cbd15d900168e083d1000a35140e59251092e53c48db843727122d545b180bf0d4d125e2d98497077600140e5925121ba00bc935880b00e631ec9968557008646143b2935f085a222c38e915a8ecb2a14617820d24551c7617582e9136516ce00281cb24a235142d983df18f64cb498345b3800a072c9288d450e3a00140e59251224632f49358c7b265a155c61791a0892f00140e590dd092e02fc1dd935f0b6600bc93580730aae0114021842d180a222ca2745b3817e102c3e14497800a072c9288d45092e16cc38ed4f1236e10dc9c48b5516c61a9e36680bd081250d4017926b1082464499683390a5e14c48a083e9185e0a4c3be45b3800a49446a290dd22462a1465e82e9166e128c204921d27322bb224bc1cb000a35147f28e6b1fde00a42a4838f0f5e1cd424b80d1236e10dc2ff93c11f55125e0028449a24632f476e41cb800a35143b280d116123424a7883bb092e102c2248c1d1832072c1ef926b0812155c088888b13c610e43e6881909f21a542e08f12892f1d94584800521ba49ac29781d30fde125c935855713c6222c0ba89e300aa312446486eb0b6628444d9871d14fd125e1dd8409022249ac2ab8531000a351406484a327964682064c409022249ac2ab852d1a8a437425391d323f203241298c57234103262ab802f049603248d0952d145e125c35347efa3b602f429f4765800a43741dd8765081601b43f7802f24d601cc2ab8043111610b23f7c9e30f873f947358fef1fce00a42a4838f0f4a1c44a20880b1ee51d961dd9123000a43743b2934f0f86191c2528cbd150a0b9c7888e4b1e0e3c142a48d248f8743743b2800513c649ac89d855718ae34dc8d047658776001486e87650c8e129454285b323b91d961dd800513c63f947358fef005215241c787a9103649ac8ee8ff10aae17043088ff28ccb119c97f45b385ce0b844f043178dfe35f2036c3bb26be0282009c5ef0c4d00166a2801300da46dc002870503a22d8c05e835729e2342460e90dd0cbe0f1c1dd85b324d654b418b45ff86724c622f7d45b119516be2d7866480db004c00284a50e0a35141dd83c700da32941ef802f24d601cc2048531008613e421683472a9d01b60028d371a8a004c1ab85b3078e19ac33984a500da448c86c82f70e0a437454283e908b200bc4058073194a102425f88b3106e133425b84bd036a0dbca97883104a608dc91582111cae037c4cc8939065e25ba22cc3570bfe0a448fe829480db004c002864708b2102c33983bb00da00bc93580730a8600ec3f74459a2464364009800506ae351433583c70b66042665e922507d103be1a284588187129c0968d6a80d333fc1f44005802601a400280bf81862d8a002c0131a8a02fc99891b90e16075400240bfa24601a41dd83031a8a0f7c253812d0c8a35aa036d12306ae00b445f8073039a010c424842d0d9e48a2034c3c70606004c1ab8d4500d24cc48dc870b03aa127ca1a80bf29e201b45b180bd09ca335c4bb8c630a761b7c23a82bd121102fe0099331237207543858d45000b448c86c8357005e001465283390ec901a66a2806900260c0c2538b63017a46dc03694f10776191424e919108de04241f488bb1af101a61dd83c70606351486c926b081214bc8af83e8802702fc18282fd06b643743e183bb0bde01a403684a501de030c9af801324fa26cc508921714fd03be18284a500da01a4a788d0921ba0bf41ad82d11a8a0f1c2518891017a0f9c04880ef002606d42048253099a13e4191937f149e29bc5058a7b131629e2527d3b51525224618282fd06b616cc1e384a500da01a41f4802124720c14335867105fa0b44448923d0512102445984cd15f2293c9da8a7e8bdf0eec050935f0bdd1f0e18282fd0c7635147ce94f100d201b43e194e307c6008433583c7077630649af811123320b3c0848aec8f870c1417e8d450cd60f1c251923f00360f9c65e87c2a47f0d6c2d983c70cd619c490f9225247314fc0885225a44a4ae27cec305017e351486e91230bde0f7c33583c7094634dc3e1c47715d917be2528a848b770a3416740bf988e4b648e082fd06b60c146a284a50b6648e468494f1017e044465e81cb0036307429f40bf8bde0eec18284a5247201b403494f101a20bf431d835b1a8a02fc20580c318324d7c0099199198a0f7c167802118620a24915926b2a7e3e7410885430d2a1f0c2dd85a91da902fe2f78305094a128c91c806d00d2342486e82fd06b60b446a2923f003602f41f3809101de004c0da926b04a610242988323099a13e405f9535249e4ed451c8b0f1626262c57b524f94922d2c5a1898b15f548fea788d091a8a) (q (ReplayFast.packedGroup 6 0x132a5ecd3f10af6157c6e84bafa8de481a469c55711a52eae1fd85e496c73534637854096ab3c9c14e8ef49683009c6dc4b3990aa1aca58dcbd901be03846d04b099cda3fec06e8de4935710244d5840280a72c24a50805296132c0c029845129fa1c1c2f385cd22ae458400792489607166c5234af98b9e179a55bd31904a5014e029925294d71a941bd49cda8da42b434d90a480a7165c0294455a00a400c34b8ffe8193071c16e405381921154029823513c5219e72480dd1dcd03262cd845501924d2c25346e984ae437a22ad2530796166c22a832300a60ae443387930812133453586e9139a092c2a68af9160645a440e87ad10462adc1c74b039bb6083c7b64af99bc621bc7d54a6ba8f62512433c25108ab0f2c43387930aa6094c02985850772115457082b90812100c048920316062be469e874c88ab11545354af9824e2be2581c6fb117213ac8ab8c6295f3100c2db809108122be468b94d91ae60f7c0108249033a13e401a923095f3100c0488c57093a214401a86232341219e1e588668e9b563c3a6892e90cf0ee42c78585094e02c405380b315c25034428849d226a219c1fa8f5f16d22bd67828c2d1e29219e059940d07fe219c1268fb090cf17e4236920709f1014e9298c9d0b360ce41a3870907962b84ab8858f0bce173c8c5819b033a0ee402981cd15ea188c9248011185e0a444334af5814e02c40108127094d2b5e2418e1a956f00a46cf4a97853e3bca48fc1b9123d072e0e381bd122503260e580c8815f068c0d28052814b02bc052887291b7236c03649af935e24524f3c9e714f129c64668474863b32ec127831c94d741b47c48dff1fc641ac5f99074935f26bc13a89a8949f2a0413a8a60948f00cc92449cd9c1e3e3c1078ff08dd33f94700820f1f1501b603686e893570f7c27c4155802e05524d3c56f1e79126e24d8c3e93171c1c22b9240929300dc4614907874e014a47bc42d01964a223c9d1cb0f263faa46ecc1f0599055600a815511e922fe60f82c8917704a48f34895804e017a43dc5490a9a42a22dac0271b6d16c644985b10b6a1b9a3e1c28122c9032606489b505b226aa064c2eb01911ba60ff87c28cc3164433086550dd2232c44a48498e0a2eaa0e5c2e705d2072a2d9c32b066e2c0a224c869084d091e18d831d048e241a163c13b09b6291a0a8caf5065a2c6a087d4db02132ebc5f740c395ae2c4458680a315e9010e621840280571774aa84005800a010c0159248809305442654045a3762482021c0450186010c0029123078e0f3425284a318e2043c3828ca5117e04249cc824d24d614c48f585b3005601cc024922b11de0fd45a08a8504223d2479f8ceb1da904263828ca5224622fc084410f800a00ac89182c70166043a163c3cd0086128c1e39123058e04269cc926b0a6247ac57640c3800a00ac02380ad00e5010e8e08043008b02b40024043879a1124002802b00e6030c0228303265a461486e8c7b24a2010c023804900aa09441b98bf70d9e456c216887b27320422224c3cd000a00ac02283030186437463d932d24a201cc0218047009222ec1b986cf085a2124a2789491fd5030e06183cd058f00140158073008e010c63880a1049a09a2061c9e3008a0c0c2244045800a02b41638005005643640398047008a22ec46e83cd0185237643982bd8d9a0dca061c005058e0eec891802b00e6011445d90d9016643748dc8043008e0b4493592d9049a14bc298826922b6237415e8297280645240618c9891bb4614021804707760154a008d790d9a1b5436e86b3085a0424542914e821345540848611147a0cdc7934891982e129a022c30500890b1e00280ad06b6001401590d9224601cc4298047112223dc16388730d9a1b741b9833911b923de1e6926b0a6214bc002824d25b200ac03990d92246224445d80b321ba01248c291b9008e23dc15e82972806030c5a08d3f22923b9c4a4ca3d066e24264cc8b5708662ce2061c0c307d123de02391b9226122ee1288004912300140158073008e43644299123060a278c65a82c710e60a5c36a82511122461476e4891800a09349b1487ba34a456a42dc57310a921267fd8fe3152e2a1241bc3ff085a5262022c005005601cc023804521b20b3488f91e48fdf1c0c37e86228efb1df44d847c393560b4c4d7477d8eca2672002c3cd00091d964d69457136d07fe173945482c707fc0b1471da84e094a353c6e3022512f6351868712ee101a16ac6a50c4d074e770847f1dd1072e16a89cc81930b9c16b8a6a817f2ea477240bd86ae0dbc19c8ab680db0b9c17082d5138900168e0800500da2d8c05e8357017e46dca7883bb1a8a4374017926b23222f14297952d0a7e0fa420481d3185e12f406494f92712216c25340c998223bec1814005988e03241dd9123000a202c65e81091ea6394479d855d16e63cb2084cf5304223b02064c06d000a351473a900b0052032406891b7021210dc2ff8fb3205e05a62a68948821303240368b63017a46dc68480d1000a402c1be8e75005200bc93583bb1082464429790191efa03d48d780410496269c7d940c9800a402c73a802901923fac817854d071e00bc92487a7205a0eec38a921b2031032689190d9000a402c73a80291a8a40bc2a6838f0f4a1c441dd901924d6202c96c852f1efa5104205810880db) (ReplayFast.packedGroup 6 0x18ec052904d0685222681c888896731be41a5935891e3031c938459381660644878458990c254fa0c8d47309ee02cc1df84050696449c2aa819111e20eb46888253085a509a166c6f90b12164c59c426fa8e602cc1a584f7209a449c4448d7b25be447c129859d044e08c413782cd22524d0c97d8b868ea31b343a850f1869643c288fc34b016651cc92290f0a22317047774c99846244425c3cafd04912d4e1158557170d220635c86b70456155c42a46858d62334c34286831101126624c81b282d732640b58b5299a705d43584b3da7624b746344a4d967a533a305c5310a5a182a223c44722ad264e0f28835242123a60e189928dc7047c16b911a859f4a440e8c00501d900b6002923b11d200b2060c1c319a604ca016c1d1149a0d5c01681d128324f1408986e301f603041bb86cd059e48b41024a4d949a0c0a016c031005a48ea88cd3f702212cbe2d4823a91b7236c4f146398c722cba6bdc6cf1af52e4e1a38b92a22f113405042298452001288ac60f29ba5222888c2270466014a878c4f70309247e0d2891ea1df0b0410150eda9d6129a5c1d283170543ae03091e9228540fe36693ee98331be4a868c19177d39b63bc827e8d871b0ca034c3f9cda3d425a2d553094d126624c8c3e8d371a6c5a29044a07b40f434c903ea1cf509c18c471386fe00fc38950dd804a36ca86cc54b0a8a410a084c6b124120422869c55f03e13ea62d48fa8a1074e2c2be506f8cce1992596c587165a19727a4cf49142538ce5f7821d22f931e67768e331b65305e60b916497e712ec1ff4bc1a0de41dc241906a845714b411546918d224c5c9c14aef97e612724efcbc113be43bc2a590ec93bf15142a390f081e30b4c1728aee81d303c407441c9839231e24bcc1c913be06fc4bc491f8356042c063486d836e247a2f0c86d0bc140e601981e2a067085c82149df839231e44ef500383e64cd269ec3771a7a129a7ffc39f08913f46a1e897a98f3071c63c416b890a11fc81c410d82d604327e7d25b195609aa7bfcde701ba39ba5e8c2171efd27661be837f21a526865e889a0938f271c4ec4b2389fa14042818b229f8b09cc55e4f9d9c723aac06d90309f13221443b836c9efb15bc1044f75877e0eb42144f738036052c1244f6f8dda04ba79dc6d112b1294e13a8a528ab7156c2bd4e2781b6394268bcd171b5336a47134c0782264e8479d4b53a066120c81f49db8b3a492a4e7c261180d0b1e4ed89ce827704ec1634ad587a635b402944cf899e136c5a942db85b624824fbc20f1ee9176e56a89f689570bac2554239842208e218ec66725fd0a66346831c811b023414c41638bb6058a7b6c2f12231032e06592fc88e70534239431786ae0c5a7afc33d22913d6e038954c96cf4e545b34c0d84a23f3a463c025118d290e0138c0c858f0b1c5214f499522134c54a44938c1e124a56ac2f115a93cfe1b9937706e13cf61cf83d29b53038406f8da89e7703ec24e4efba142420a447cfe51cd63eac6f18ff3111e3faa0e5c1c3039518fe14a8293020a4782094c5370c7e04a277cc86104d92fce3668bf29deb26a453082f114ad0e1610983849dab183c98d4e299daa3b724e2c9c51c5138267088e01090638225aacb551e05230e01a88c29de73f8c7f9829f1fa13b5677882a11dbd3a969aa957887430e842ec84269cdb3d5c2408f4e9c7f098c9444e33842e3ada217d12b0d7610ba3f0cc0b1461124e31781210fc2124a716d4631535389e6f880dd1ced375e26d87da9ba307d44324d69802235a429b936c9977217413481a5197536ee8a591370ef63f140c48f6e9b47031c2164d7d847e03126b9c22f000901c603880049ad7455454d4d4d90ba4a7c0624d45841e36ea69fc19d0a392c6e07080df1b45110e134844304d52c2658d8b089a7b066c24e4935a63224d2044c089009b01340674245a63202441224ccb801a4922448c301112222ba503ca071425306e5768ccb22f929466d980df1b2d031606282689463306c78e45b38b6629441968a308d7b1af43fc4d37842208746eb4d25953a2a5426f8a129a2f40ac75280db1c653426510827314211936379864c99ff09cc5634ceba2fa036c61d4cd7894a188a65ac1cf09e64d12648cc91289125c6159860115d91d364b8874c9933403480a8481201d324608980fd030531c6004870c9887128c1824c2f82da4612616c495244d307601a8c5313e9306e77c829f1ead2f56159860111dd292e2428f16915f22bc2534a3387be46fa43ac269034a06ac60d45bb90ea16ea4fac26b10ba09a436e86d7018a03fc4fa4a2b818a09b24f2cafd0226214c07f82ce8b77217413481ab0b7603124ebc9e5064a0ccc4eb49dd80fa1c321d1c3a314950ace5158a33056510be6b68201254e012c217488f8a9e27722efc5df0dbd031e063888e82db05cc0b681b295fb003c9dd45df8ade177a525d279004127ce42982ce93e31a1ca8749dd80f6141242dc6d710b5276e88a90e7090243ba4e8cbd52161273e88b90eb090644424e2ce3f1c4e1204716415182a20ccc1928afc8c03500c618831b06321804a3340a3938a273c4ee80a313b527264e489f313a2028c4f84a43949613545214c198d122382605cc312806465a602cc311922465a3dcc7b90ad12fce36a86dd0dc2302a5f7cf691eb6120c79944cb90fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c561d68f429e0331c49bc4efb9036027419b85c09d934b748b448f99e6e153401393d70b52093476c46eb9ed61bac79b8ef111f2396c77d824b1e4e3c041e88f690a8a082c11782251e2a3b241b092e9102a20443bc881b04fe45ac06f8f4d07d63d5a780c55924d53bee72d8ef107a23da42a28ed922d2205c8a58cf31a263bea47ccef107a23da42a28559049a3b648b48817229644dc11c88f91d911bae1e88f690a923dac7808e5b0dd649d49eb87a70a461c542bd8f8784160012780c3d11ed23bc42a4824d1db216a48b493d7102e452c89b914704723bee12a88411d913bce4548b208d770fb435d4c5981ba350231ec63d18b13a160d2819d02fd0f6e3d88711007e10341ed839a95df06ac1658caa90a321445774c898dae32246314e43a512014a6fec1dd27a11a6e91382c888ab115434d903c9b0f361c77d90a69b0f361c84f848320f9361e850848120f535d62a286e8886b0bd48ec843523920af617a82bd216d22863d287a7226e2282488c54d122134de7f18fd3053a4012521c027148534467798ccb85360a8404d4cc986020c14663c22313c932fe01880b3000d1b765908b4d1d4909be36686d50dba09ba571d06b20960a748594a41906a07941e2823494530a6c63f49cd86b60d741ab8ccd1642321a461c83506b20d6c1ae83570f36230c12b8c5d05062bdc13a93e091870d6c1ab835d0f3620d43f3828316e2330c65f88318a8a437a3f3c35906ba2ac23b9ca291b110c464e6907720e21a5c83a414182820c42325ca41056613b40c2457986b206640d281471185150e059853e82970cfc0a5410d81fa043223ed06d2182192486242b18b5245bc8b442af8d5e125a12dc6d50d9a15bc8774259a5de20c211dcf8d0436086470f4197807e55b207bc7e7032e03dc248415b980e129a0acc63b092d026e04d8251049641a47428fe11f7616a40ac8dfd004a036c9e0872d0e6a452c40f8d1319e6312c7c3825518ea419a0acc09b20d2092c7dd85a904a23a147f08ae32092311c83381ed18963e1c40b8841229635d204dd05115c6412404d8e85006609348348fe11f760d840ac90670aa6291c1138f8704ae08ec0ad825920aa0ff483286b90d3a2afa12cd05101363a14019824d02b2419c2a98a47044e2b8c8248fe11f763e1c12b823b02b60d841c68c99157508ee4548f3f071226e20adc9f51e0105660ad815920a9056e04d8e850aea056c1fc85e482b72b8c824809b1d0a056c8288fe106c241a41fe90650d721a7458f415995c6412404d8e8520d2056c2a28575049a3eec2d4905102b2179462593d7102e000c059914b04760c1ca93415b993a0dc4454837303361b34165944e82b3026c74290690a8a09347dd85a927ae009c1e68dfc8137026c6888dfd02b208947c3820b1fc2037c8318c4720ce157c936905507d641a482e854508f905666239067238249ac82a8543005205641c787a70e2a0eec9f8905882b3311c8338ae302b2412204dcd111bfa311c8338ae32092026c0acc21b1fc1026e6888dfd188e419c8288ae320923324663809b0c9608946658fe11f0e1dc43bb87790abe44dc3998815103e07bc0f8825904b60abc15890690a8a312c04e85790b4a05640ad464b9a2200146fe409ba0a20024000809b0e5e1dcc665415b82b6192c8e74d11804a41a47f08d1120aa290c8338d371f0e23147804d37a0d23f84688905515c6412410c80db2a7534467f0905115c641241b0821901b600948e6827f20ca1ddc39993c307e24172665cae320923f841b0827e98eb089c5c7cccb25112e1e06e91ab281e55b25c0c0dd16b52b8e6b98dfd20d23c0497890670a8a2b8c82a91c10a56082c7f08f870abe00f486f91f704ae204c7dd8729049a4f247424ae3a0d23c0497890671ae637f40138ae2967308c49244ae394863f8254bc54d27ad290e2a28a430a464f5a448c54517011eae69b8e42815702ac0e846eb8052396a277d415112109be36f837b258902960598593014a13bc8408e8f005209bc43d8c7509de02940ab8e8f04de42a42c990811fe22e3c84d809d01b60f3470744ef89de02942c980b31d0e09bc83f854528e61a540ab8fe50b82207440c87330e2a027406880db1c024e64405820b25d23e2a277c0b3014a09bc43d94730b260d2c34a815709de3a340148a9721222cf47df84f7030a49d43d287af0f561ea438887350fe2206c04f809d0b86002429185a30dd62ce420446eb84de428c1a5869502ae12a4688918915c6138c9d186eb23de0e6c84444ef8696094c052826f10f6164c34a815709de170c40e87ad19ea2e1c1ea8a971b3e0f342014b8789de2e1c27b9473014a0d2c0c28d87273a40e459c847f2119361e34a8d112742008ca164b878b26361a277c5931b0e169c0529473069613dc0c2903908fe2e1c277939d211940e6052834b030a423c5c3cb39156e344259cc43d284d2ade01a93a0952f01f48a292dd2591222654b8f1486874d2c6b68744814b0d24137834b014a2b6c37c8857069202940368adb06860d2c2c988890d121a8c0598ab7080d22261a480a516722b6a1a1c61b0c3a1be41a588630166449c12986a304823e22052c4f7069202944f192b1094e4d2c0fd916506961ae497d85fb0aae1502052c26f06961be431d86750c3a2ce43518855014a07ec9228888814b) (ReplayFast.packedGroup 6 0x1b94369871b012a09345d182ff1ae6178c461871b04a21b9436982850aea0bfc2f18d73106a084454f835906b60d5c06880a90602191c661952716f10bfe3b4871b012a319c5d1824d050a15d437286d306b60d741ab82510bc61e6c17f8835199a0ab465847698e3602546338ba3049a0ae412882ff0fcd1c6e3b9876900e21c6a3f3c35b06ae3124666471b86ba0d6438d93190dca1b4c14285750bc61dcc1ab824b080e2734a93851709ee03aa326c6310c991dce6b98a9f106a0a14699821124011c6e38d876900e21c6c3b98357050a20d4108855f06b60d745908cdf1122317a3b9c2850aea1dae37286d30bc51da61428575106a07941ae8357046a014c65980a08e370a1454f8d730e362dac5218c768e3735cc37286d3050a15d42f1883504ae157c54f854906fa0d641ad835d06ae32cc3f3879b05061c6c5af8b9716e231043b5471b8dca1b4c14285750bc62a7c41a919501b62e8c46142ff8ed22fd2142ca9f050a0bfc4638a2918e609345ef80291b121dcc38d828505fe231c514835919e20d5c1598a9f050a0bfc4638a2918e636242a6835d06b24c646a4824d17be01f40ab8cc0945328a4126835d06b24c641e584029453094c04a8ba3015a294a463c285193e2fe49788c8717f2320c61e8a2885ff08dc14282ff18ce094a17fc2ff05a6309217fc237050a2fe417f8095174630243b4c83504ae300c41a835b06ba0d5c1b08aa1055a2ff217fc253050b20d40f28769050a0bfc2a982d304a2231c5328c9924d6014a529c2d318ba294c62f4a6585a60d6c1ae83571642300a529c83506b60d741ab820d055a1e6c64c8a6514a6250217fc28517f10b4e11882fe850b1da41428ca10496316c6238b6d10de2a7a0f5c1eb19e50a1663388c7187a2a7c1be883506b60d741ab855325e2469c623824b19321e6c5da8c6d050a0ab41698c5d16e2095c06d8956850b20d46568c5f050a2dd25dac83517722ed2463c07119650a1614288c68ed32a7c69e8029193e20d41ac835704963624639854d1a261da48a58733102e4ec49cf8c689a7b09445ef4cc3807a009c2a4855f210531b641a8c6d19850bfe1ad83570ce60bfa65cc6a30d5215ba45dc567117530ae19b809c8e5f192410f914289df260461b861b09de17dcac885fb0a7614ac2ac8301154e066ca5c88ae8beb118c31144ef930217d42fc8c37197219ac1d686a909e213ac69e84ee8e4b031c21445799cf60374817419180720644003857923e101ce01780728e1b4e5c00894228d7700d4335911904de3322325d3df013912b67b58e7b01ba3da20cbc23125e2154c59c800d032e3b1c944867324160f2c0d4c8430609065e62392f11b8e08c45238e5903523bbc06d820f013a1cbc1dc8725032e3d020d4c231148e4bc46238dc71cb206a406d8eee83534bc41188c471b8e2ce40118eef03523b1c1dc86731e8212b4155830283534bc40d483b91e81148614f800283534bc47d88ed70462154c59c800d11324a2489781a90a423bfc8e08c471b8e291c72c8f2502ba3d8c7778f351856008c1ca803f0d76192c7a5807d12021c34396854f0706000c2fc8f5c8c9708c459c800d1c7e4a240d48567001e291c97885531666509c32e83ed09d6192c421920a8d771aec9af43b1841e51041d881969f6308c45238521046e094a290c231148e4bc472c91c11e6a311c6e38b39001a092c7778ed701b6148412a825725123b1a7b5c3cb1d513da61e5902e9d53036c0708ea89e9b0ae44d944b5a4a6253203fc38100fe12d27a1c0dd1fed3cde111912a9e033e7406e80e11cf9015e954925c8017025c02b800a9de3036c7fb4ed58b522a5a349c20f2a55041e08389670d262642083ccff04e6041a55fcabf150609cc4bf4e5b887a4d7a597c21d165d395601f90ea8f170f042f3472b87da4ae202fc0dd004a1cac39a805f001245c2356c00f22c1194615f86ac820f297c55293ff0ff220a4379878b0c6219440834e53a562129a109c2131d6d0f6e01f83da9bfb1b5c1fa952118c5322e76a8e2c8d0316a40128a9683d744e40f541418d0205021c1c3831bf9273e2a6916a8937066c24d42dd89b60b72223c707088d0cf619e8c8a92f325e40e4c50d039121b60de886c820b012c4e7408d820a02324ecc38113b12f561918bd4906f069441b40bd868a02f2684c20b1a110e2e173838a8c7b14dc31e449b8356126a3dcc7b9288103be27680b301dd372627886b89b8315041f28fb085bb070c16e4595806e44d21b2c59506c931360db81b90376247247cce550006120472948958902370205ac00501691bae6f980dd205915c629b852d1899018699a857126bd000e030800307723da2001cf6b00063cdc03083bb1cb63722030cf6b00063cdc7808f570a9a3d0c3758dc9004e208c01f87a50f5e1e9c3d487110e561f3440d8ef11486038454b85c108763da4030889511f2148c10c8409073a1334a1848f987a237247b5800311f13c56013821724013c061e68dc900063cdc7b583cb1cb63da276cc2eb00c5396e5218ef0965f036c391c5491e01000e1e280030dd637221edc07d004a03741ed872280073bc47a68e5b000603841fc8f5680073da47a68e5b1ed63c5410e854527fa4fc4001880d102a0934128914b0ef23b64793827f064a2cba7c6c0552a993d367b48f6b160a)) (q (ReplayFast.packedGroup 6 0x3c1c5828f10914f10fc69f914c912b000c44a8dc28ca7000c3248eec80c349ec2c9806123821294a5c8111033a0eb41e283c704d207cc2958adb1dba3c446db8f131c962c1478340618aaa13c437e8241047e018435281871f120db43298a290aaa08fc03082410dfa1a940c386df0bba13c463188a680c313c437e853d0d721adc2aa8855089601844bb84049453139c574819907d64a1235dc11100c903a607486ba8ca303a4328426f81d209ba353c0e90d4d27b60748b52939b03a460c494981d225224e3c0e91659269e0748c2e8bbf03a42ef416d81d205b24d0c0e914d526060748a70928303a46c0416f81d205ba24dc0e9093523de07489a68cc303a4330415581d2055247ac0e923f516be07485ae8bdf03a42f748e181d231f232cc0e90cb1237e0748c10919b03a447a437b81d20dea465c0e911c1231e07488de8cb703a432d48c381d2233245ec0e9119522d607488b4820703a408147cb81d21f2a441c0e922f51976074865c8dcf03a437346df81d21b7a0d9c0e9036512660748498906b49248e0800d1c85202e45486228aff03a4131857e8b6303a42d8402d800a00b45f147ef8c2a000a239c01b25f6189423983e88fcf0cac032463f8c7e484a3efce0f041e3e3a109c7df042636ca3efc219041a36ba3e6c0e9278a033c35347ab836e51e23b4c00f0ed11e2e19f825886d30bc41b4476b844607840ef828e8ed3006c6be47639ba2220a3a5c24b04751c6e17a8c7a8dd34d9c92f91128dcb004414490b6802703a400946e181d222f42b782348db700a476a45db887a1022108c20b000a084225ac029152d08462ed84b50416084410e820f1d8a00d492287ab09064e847d342118bb612d41088dc5041600d492287ab09064e8471e42118bb612d410582111b5e00d492287ab09064e846e945db896a082c2ed821d041e47047cd45db896a082c2ed82112382373a2edc20b238238aa25ac5db041647048e38c790bb6082c01a9245096a120c9d08bd12069176e10585db1bee491463c460b8bf226022edc60918f2082c8e084b5006a379c24193a11bdd12d66fb90331f09090e1218020860f088c30581e28473402c1ae8307049608e48574307a0f249141058fc7047242bc1288e9921c612d4712919f01b6233c3ac8f9904aa231487093fd21aa30e42ed85fb172a0c1c59f45db81d200d42ab826f15fa42da25ac2330f7643840f68f9884730d74a1b823886bb03a42ab86ba8473414c14d907880f317449af88f680cb01e478b8065078a3c8a032cedf00ca3c7403c8f1704720fe47264239847236e4792854500f23c5c01283eb1de23c6a11cc07907863c5a032c0791e2e15641ae926b06ba08bc7818edf00ca3aec108857508621794792854500f23c5c2ac803925d2203440a8811229644dc3bc881b047244cc7678f1b012216dc8968f5b049a393406f8d5d04fd0d7676f80651d763c942a28db901c21ba45ad8ecf004a0d72032c5751dbe3c942a280791e2e3d6c2ed8db9043a038425a82231e060eb478c855d27e2019440a82e31cd9176e03c8f17044a470203cc0791b72176c369cf5b101518662a687630ef5176e76f8f250bb63c8c75d82110a9a186476792e90d272034346d14b226e08e230cc5db1e463b7c75d855f04222dcc1ae460d8a8209243468f728bb701e46238db880f33c9476f807914863c8a03cc07907963c722d6c03d0d2501e67928027152e16a4767807906bb093472640799e4a009c76f8a970b523b3c070854d10461e9c3e6843908161ea440d85c108761bbc2d284310f5e1cd41c680951202017c92e8c5700f23c7c241910486b712140014359844e482a147c23d1a99022e0ab82e3051e022a1abc7ef0a390c66175943284b308f418c81a504b10bfe1fd8252850b07d406241e98e961f7a0eccd111a6d06be816855d2031069e97083d280ff16b403f419f8bb6271c4f64183989a2b944d040e985fe07640d38285030620d40f281af033e1da411a876b01d20d6c1ab830106ba55d40f482d3894a55ea0f4c35b06ae0d743cd811f05a21b6c369942f01d619ac35841d983060a1437286d306ba0d5c0ec80a10f161daa0ecc0ad000a32ca0d3c285034e4ebc1e38285148247020d3c2852382082c0c1835b06ba0d5c7ad83fd07e20fdc07181a703b22e746b98b2119c507661ae8357050a470407186db0da61b8430a86172af203ac2ce84970d6635cca1a8b64834f0d6c0c1835706ba1e6c41a81d9034e2f345f58be517a60e042d386170c321834070916d03d2257a0d3c835007a060c36d86d306ba0d5c0128c512ada1c9c3988901278201f46358d550496185c35980ea83070a1438d8c8305a635cc64f8b6d0fce329c2a38ca103060ff41f883f71762324c64b80251e85060e3f386db06b21b4c1ab86b103060acc1a68c8683071f9c653871b1906328464d869705a6327c2a38d7316da067c0d381570166060c5d8824b004a2cf462d47e78e364ebc641471b8e36327c3b4c3c505091c6e3b48835042a15d4168828503ca0d6c1568bf918ce2ec41e383bf046a2db46598c5112810bfe1e3828585fe0a145d88c6717f10a1617f8a9f00520a1441a871b190608542af835b06ae2b6c3b9c64725811da663f8c3d17f11c6e6b982ff106a0a142af8a9f06b60d5c5b68217275619ba17fc2850aea) (q (ReplayFast.packedGroup 6 0x1c8228fc20b040a4c240029249001a492c8e0889905ee54948cb851f22fa08648d04205841647040028705042208142c185e311ce329425181110f7e14b42988207002e1ef23dfc7050422082c4738ca50222470400281e3001a004410385370f7b47ac71945e38aae078c984800d0a3e5494103866b18f631922c1c705245e239ca92884b0aae140c00942058e0a160c2f19235040a4a9c006939711cd1ede6a28ebc8f6b0b440ef822510e62b6a34dd0450c9241022b6d165075215b434d419f8866067a3d9c4bb0c451e5e883869922111e5627993308f1f1a8c35486de8edf11142e8880e87930f244f4894a8eaf35dc89944f788f24d2c8bc426799723192104c5370bee099c1044115806a54f425d8114822f131c08b8c6510fd001e01b85fb000e13dc6b04749a486154437d8af88e43092c1344719838a348a33ac67502ea18ec6ad46c98ea644b22bccea90af11b1643380e11c4d13062608bf28d83036c9be46ab8c3a186c4308c808d0b30c44464665949e09dc7e2459586620192281c5950aae17ec1a0829700361abcaa282930c4a140c12884068cb31d5c9ec459584a21abc2fd855506820a5c1499545003618941df8503080916261f084488a7315bc10245038d561a944648871243d0516007814481ef44841084031806203da069c03101a51406018880689ff00c440444fd8d561a9436f44e390e2196225dc0a528e646d425d834b006a155c97d818719910d2ea3980a50976187462984bb28e6029457e861b0c3a0d2ca1b8c672686094c2c488f50cb20924351878e897702cc878446b85363f6ca1b8ee688332d1c85b43e78df21a121ebc55f11410ede13388f68757233410341d383a63baa1a4c11125620d245c284a68733292c79341298ba604a49538052832b15747bc419395de09b445d409f8aa222f42a0403180620f5c0ca403198ce0e6427e809f0a06064c0184399889600c204fc43d0063027c3ca854d075606541cc8029006246b43de87a50ede1f541f387e308d60eda1f3d43703290ede68587488757027c0c6c38d0811027e04f843d031a027c28184fd03271134598418d8896027a0bfc4e90292073c0bf409f832a0e6425d809f075a1ffa04fc3990976027c01883ab006a155c1f38406813f0e641d583b716fa00944a086c50a06064c0c686c107da340403e95810f8a1cd404f8d15220215146a743e78832112c1f68b2b16460f9c1d283a710fe199225dc4bb0d920efc67d44bb806213fc28084fd07ae1ffc1e287e9186a1edc3da87190fe21f04ac087950ede15141f887e50976055c27186950c4630dc1e386470fb21d3c3f644bb806e13fc2808595000e04543a487e301ea4cca1ebc50309fa112c226843d16610e663cb839917862f9c1f583ab07822f3c5e48be10a720f5a235c5f301f211aa1cccbe70a9a1e5c1e58be107322d84002820b0976555461a44bb9a860e663cb83cb17c233d43d2871113f60ecc5e443978bf254f2018c031077e12ea018c39700622f0c6338c0e80631ecc1cb8399090a120c3908bdb1ae200c49d047b389760e5c1fd83ed17ce2f0c5e785a707ae1ec440b8ba5072e2f9c1cc848317ae040467787d7177912ee1cb83990f2e12ec3d9874922a606523d9c48307fa1ffa25dc7e50f2a0e6434b854b072e1e5c24287ff07e644fc3b7439787320e5c3ca84bb0fca12143ff83c5075a0f1c3f486c90fda2c1440245399a8e1efa25dc39707321e5425d87490a96140c0ca87b30a721a646a7876f10060a7c3f147b3820233ba25dc4830ffe12ec3b7848107e21f9225dc4830ffe140c9c887bf0f660f143f483ad186a1b221cbc397077e34541e588b71b150e5e1df83cb0732152c281850112ee343c01483b3235a1ef469787a50f52352c388881b072e148c42384ba92ef22dc4bb83cd16f925de1d98cfb160a32324a0c3ab076a343a45bc3b30732153c3de88b71aa212141f68d82916f153c3de8029235a1e943888c351a420fb42428d2889770fb46bf449989761262390c48518410f2645b8a7d04e62ae21cccd9319520e6439083c9076e2e7a1e4c72107320f246ab83eb1a36290c51443c98e42169c65489411a360fe45f683d700fa1f143d88735102e240462583c9173d25061eb913d139d0e661cc8d38910f1514108857a87330e645cf88870e221e9439083c31a3625049bd8bec910f221c390494198ce000a443cc35079e363a1ccc5030a0200fc1cc87110f4a221c4bb8bed12821c824bbc5030a0200fc1cc87110f4a1ed43e08721004a4e446ab91ad12ed28a61da8d8e93f7140c280957c92ef0fac68d494187f2346a2cfc5510cce167a0c0c54d18e254aa030c0610c45051e0a3833b03011036206810888ef27ec186847682fb3eb40be48f9887e493244ac3b9078a01e41e8805290d715d410844c387e6130a332c02108de2c921d1c32b21ad04269cd803f2921018633286fb128100ee1e284a5089613c408486fd0722189445e8d7b0a3a066c0cc92b102223d640ce927b078e52841c983ad23820944125820b00c2035c2f78cc507460084295803b10d62b6c7d58e6b1bc62e1c7f546839dd63ba4240800283f7427484983db211504261e292b102220e44278927b0dfa47046e484a511661ac459d82510d060f1c1d6849f08ea042444a88f90a5607ec56d8edd1e26) (ReplayFast.packedGroup 6 0x22c26684e109ae4adc9988a9d1522066401d88b309ce304ca2385f9093e16948f5898b22462b52045ca13136a11440b2813f152213949988a8106a2139422882b90a7a00ec2048323012a022a0b2ca13136a114438382b9129e06e42f58a9109ca4adc998819915020dac54e853d007622cc27384090646182422d809502ca07a424345eb9426114415c894f037217ac54e803b09e21e641ff809507aa05843a187eb26b6354c53a45eb8d2a0d42068c0d12636174c426835086d70dac19a92f509e9178e52385e48bb30b8c1728a028b6b07140df89e081e303c4a2845b18b4e4fea197c4e1065d0afe15f8261036516b630e8f888b4b1614797408f822212ec68c40818102023c0d944b9a57212e457645a389460ea22c8c63b10e5161e3cf87fd291115c608f863105064a6c3d545398cfe20f48e84529867618a414091248a3f35b4953842c834f0f4c0d386230bf200ec934448f884e1c9407f917e88d7241440c4429889210a42fc85fb123d11862fd85030c4d06be012870f0e5a3632074cee7156e03a208ac1010bf20452074c0e9206240a40d78483201506be81783ad1dce0f140d7902d0ab200d42308ffb0496078c7d9820b1121118677380e9206250dc14f8fda81d340a428f8ee70aae3fac2478ded248a00d4a1b8fdb0be611ac816823501d20eb40898c672032006c8178e7508c23ecc12581110976336c311953d11c617dc1bd40e9891e3fac074846b878a199c805847f205638ec2358ffa8a3f0d7477344b598f6188a247cee7000a082c1e3900b07a20eec81681af091e40c41ae8feb18ce155c73a811115fa4cb413780290ee61ed2247c005045e3fac14e848f1fb503a61e9900b1dce00d4074903109064e8481440e9806a49142ab9437022609bc074801b002e42dc11a8c39096a13fe25d8110896b189c31185f7094600ac1bd448f9dce03fc65e448d985a125461c93cb0855116646f84a6859f044401840ad815a0b3a217c62304250b161508002858700942a28b80808b01144fc4125802e2262030c1ab0336188c25d8948809f089c9258567009e081c16182c5024a04b494485eb035610bc03085d320dd10be2a991c1148e22245aa824b04da1b5c43083cb0c0e46a420440618ace198403043ef95b60c0401843cf8dea1bc45ac43c38a7208421e0c7ef2af10ef64c088c30c810ed69af8934875f430c1cec697217d05560aa8206871f165c380923480ef2c14856403180ee00c4785838f07ee3c121c7cf1300ee00c4785838f07f6392a1c7c07700623c2c1f68f090b4e12d20b4c0db0b5901de76e80771c9600c47858169078200c478583eb1e123c4c78883c30a8a36dc116c0251de105a67828f1302d2153403b8e4b005200c4785838f0f52206c1e58f0f1e2208445218db7171a1eec00141699e0a3c4c2a680771c9600a41c787a70f521c5440d816923863c420b4c0311e160f3c1da8db70d823c1a03bcf0f00ee3c1478980311e160fbc78485a704a23c0c34e942d079a16d203bc03107f23c2a018c0311e0a10c403b842f1db901de0188f05075e4702018c0311c9601dc1268ecc80ef01dc6db8f130a9a16a42df881722963b740b48f11152e451c12a8257045a3ae20b4cf130b5215341c6845927ae451c12a884080ef009c76a8f128063147c788803107723c1a018cf13006236dc01f80dd005202541c684310a9a46b454b884f081234c43d287a90a461334388881b274e50c42e040318a3e3c440148095071a10c46008f130a9a3b7406f81691d9a49d454b8d311a0a4afc3d287af0f52148c29485a30b4a102c00480770e221cd440d83bd18ae02742e08f071e1a06f4377839d091a13fc24780308a3f4edc3d4881b1e26147c78185c10ae2037c76e4571a76e1ebc39a8c2a8a3f4edc3d4881b25f2092c76644599e0a15d475c855f08b2392c1088b7288b33c1475c8575049a3b741088b771d9910be21783c71b6d10be2f28f131e223c2c070842f08b2392c58283ad1e0d1166788854507fa0fcc059824d1e1e3c2449c8ecd09c2135c455442f80aa54c21d7c2331b6e089c75c803d1dba082c78983c507963c145f88f0a828f07340a343518c460c56a4381110005084e30b8002840b084c105820511ce549442583390e190816102820b04260844217831506a20d1c382856f067228ca1a8c20504260844105912b062a17643828377033a10b4454856f0a5a10bc1f683df16ce48bc1a891bf0ae21ae218ac20b04260844102842f0e0a329400282070406003400b91850bba49648f1831507d60fb41ef8aaf118e23ba18ac37306461d2a109c7050ce6462c0ce9251242a084c102820b18f60c542168b99075e291c9834315887a0812109c673042508668e08a470805084e102820b0bba1c14652800502222e3c106c2131b6e083c75c42058416001438282050b2e4924008851f171e447422c8315032e1f7c10682191ba90c561058b8f249647042c387b704162e3c9248023001e492c5238597042636d46cb8daf0b2236dc8d687a52296344c2908db100ca0c544e345918b2e17bc32a86690b62224c6ed85af04ae1864702458784162e3c924800f2496165c2c38591041e08642f1918f1666197475c45e3841e082c5c7924b148e47043db854d1c8a3afc06d89dc8a3f0814382851f0ce6160e8c58373033a)))) (q (q (ReplayFast.packedGroup 6 0x214127917307d2131c05881a3034a530c6864079a0de16141e283d10cce064c29d85fb00f204a45a7809e80f3108c1dc83cb053201e40c985fb078a021c1ff8409049e06a48b94299832614ec2fd83b907960f1404383d108460ffc204844f07be0ed42e888370531113e127844f22e5108eaa0828a83270f2c2a885cf0846179a043c6670aa20f2c1dc8509032649ec37e84f107fe1024043851f0b3e534c2338b7b0aca13f4262451f87960f4457087cb0b4a179c2fd94470251064e1e581930aca2b842cf41938cce0f2c1e8906f0df61f2c2d291770bf217ec0c983031ab2129a271ca0b04e624ba262c53d0dfa229c1f441938a6e014c0948ae10325117e1e5858b1865113e029919d049e194221bc58d0dcd10be02782ca86eb0d0496d434f90e213f219ec4cd06790cde02d80051b650b361a792d08403436c22f8f9883ab1a5421741d1866e01920a3c86d0396339a099c6f9059a215a064c1111b65012e100804b0a3d01661f983f9084d00b60e6814718ce477a005c00b13660164534811f05ae50bc549802d129a06fc88184a5011501664d9800b0192016453f811b85c6185c95e936680b301640ea918d005a26cc005894d037e022c37693cd1516127c02c40c980b2002c19b832d142232d453940598016185c4d9802d129a06fc54982dd0dde1fe44008dd70e7a20a43d0936714fe02ac539833901920cdc50884c501164c94a0391130c9e18b402c82a8819326cc00582dd10021e849b38a7f015629cc19c84db09561aec262808a8157185c33f832d22c5002e54d84bb022226cc508800b14fe0b8c0188305242e1294549400b95360d1c0558199097628444d9802d129a1aec1958a73155a47c452f8355016e002c4258a6922f2047c16b83d926d22a3a005ca9b097604444d9808b264a002c01840ab953612ec50880ab1526137437f89b3005a0dd4168800b01160bdc35d8a69065652b45398a850d12138c7af400b85a22a6c25d8a1101562a4c26e89b3005a25340df889f113a1bcc28980c125c604cc08d805901ba002c3d7881f022217046c8853119ea3cd205ac4d1019102ae8dc8347094a02a60ab8350805b3d340548a7f01562a6c0168a11036e02d40e88a93094a4cac8dc808b14e60c8c29c41d1815229fc05a802d142202ac54d8f4d03a20ce453992730efe29a4a62808a83a302ac54d8f4d005a28440548a7f11ae1dfc04540b5805a28440558a9b015229fc26684df10562a4a016c0a914fe0d140548a7f086e02a40168a7e815702a45e28a7e815302a405a8a9281533d34171844f015213740558a1081533d340e0922303a202540548133142119a6006801503fa21ca330d3e514711976558827512dd0e3e42a86ff23010dde2cb859b112a455c3848304851706a42cd8b390aa6291c007844d0b2e166ca068253060a0c0c3848377101e06642e6953f0b9e0a2ca9741a9889a0e3c2cd81a88ca315841c786228c833654327456197ba166c5238253089a2ce4007859b0cd222e497987492a7e17eca768304834f4c4c11f86c8832315648e0820b1cf2069c746852b1306398c6d5803d075a0efc74e8ea701da4a542b080e11d622dbc6968e6704aa2e9c1258ea11d2a0fc498c8eaf0d3a26640c88e56834f19048e081a7077e3a9a0d3ce790862038494a805501da19544b382d1075a19447598921034e0b8c3318e5712f64854088465585ae2482328c29d1cae18f47404641878e36aa31ec0ff28350c1e183800d1ad10466090911b22ea046224dc49b16a918a62f78d068c3316a4625868d102d14064148500875f0ebc86241fb9d2207ec7084607a52a47022fec0390ab2166c0f141e7928a079c4ab45eb8a423b7a2e9c00300ca0a7c77e45ada49608421f1c3e3087a100a298c3bf1ea9139ea4c90e689c31be42d642df85be466a03cc59b00f104ae0958906850b003414244d98a8e1cba26bc1a30ca101ce117807289370b14444443580361b921acc55306b10da60e0836886d714c431e42b980761e62158c5fd093508662f78540821f482408741db83b60ac20f4c0350869067e2a493d682a7054c348418f804a31620b2c2d111b5058637c8cd2823b174c7e740d196363dfa04cc90d1e75025e622819f13a9022e04c83510116025c9578a948133025c54a927b01172a6404b8a9501164ad4509408b82ae0ae44a78097152a56ac332808b012f025c54e809914ea19fc0b08a13027a136204cc1610a1a025c6928a9d1426034404c8a8115320ae44a7866502c902660b0809701a2298454c8709153a284c3b7844d01322a1c2f287c907aa0862068c097153a05842868d2514264c2411e8a8115320cd415c894f24b22a1c21980d124cd025e54c8161142626d404b92171501025e37d809902c214340c78f49068e32741688695012d026615c81e9129d025e4da816114260ae44a781bd114a228c288942106d61fe408d811d012e026439e8717026a206c08880db2221063e34384eb2b2100b6054802c82c32a640b0818f089a03a20c7c44d15be0ae44a7866502c212ec54e940d147643a453a41618862063c4a7843315322a1c0b088950bc9063e15c8a9882c32b7c25d8a9d05a252ac54041338ff21fdc39e91930266063c0b0436b89ba5072045c08b152907a62199159150d059619a92048117284c15c870708a2) (ReplayFast.packedGroup 6 0xf1c1e281ed221a0ff41f88eab045a43f211cc177078e0f1470c90c107fa0fc474990b9045b08b4074420f8aaa188c31386470bda4b2a0bbc695218618f4830829b053e426c61b910e82e327bc3cb410d80ba083c295810c82b72c14074410d80ba083c462810d075a0f1c11c80370c7a1604088941b15fa50d40bb817101f6056c25393310a3a1b3485b8adb213a425c240909482b7358c24e86cd01d2462c56d815a847318f408683ad078e0444a0d80fb169a05c40bb888b0bd24704074815b26e231220add09b1c0e42648428b051d11043601b855508c209bc0ad86630222506c0868afd278a05c425d80fb216e0824313415b8aaa09bc1d680370c4600ec0ad420f80ba0f1411c83c70496083c074835d221a38e47d2910f1aea3f3211cc05d006e18242ac824b0c0e3d6c4fa80e90222164c1a2861701d5083e1e388d08403102c8b941ed9c6e393c70c41eb985201720c9c035168d017602e83b9015b17941008e99015a43840c990e10a8a438a0c9c1eb04160954074819320f2083c12590e31f8e1d640f680db1f320894712420f841e41e20f5c05d01d20eec005821d1c49064e11782231c4a437c7cc40ad81d2438c0f5820b21c202b411c835f032608bc11182fb05ea38947cc82571f8e093474c80db1242265c4b395c904963a5a12bc27b0d1a1dc20c9c0e904ae064c71280db04023a62107c20f215d064e83c884107de118c1b983710326513a12bd251265a31ec83c80ad133224e44c8820f28ae42bc19c896e847307ac07490e1015a08e4857825104963a647e3825720f20fbc71280db12f60b8caba4257845e088c71283751f3108e60f5820f20f208bc1118f991e5a389407490e118ce08e474c919f21ca036c6a0420f8542439411c8f2c83d701746b681898422002a02ec0e900ba0f9c0c490e10bca002c10e886b108238920c4c3e703d6083c056805d01d2456c03c90e5014218446b5818918f5083e07480ad00ba0f9c0f580a123fe044479641eb88460f9c339830321aa108c1e88e25007e438c1f3805d01d20aac1458c750bc6092c7cc8e991f8e083c12b81ea88470f4402983e700ba4a24006924907cf4a541f380e900ba02b4aba81831e590f9e1f38423045e41e2211c3e700ba0fbc16883e708c60dcc1b8944f0d9a066caad43ef81d22104119825104963e6487190e11d3207b47e343e787a608c483c807921ca0a8414e8f2d215e414c63380ff19de102202ec25500ba438c1f38231045e088c8708e2510623e621f3c3e7000a38921f3c0e907ce43842f283a287cf01740c4d2f11e59017602e818907a6492c796418980ba00bc0c49249018906260179079031203a2100cc671e59062610d924921c103162f2800a80bb41e49af825521aa03a410581df03c20f9c11382331f321da4712803d03121d743ad87290ece1dd402e824d018a09a442e826b040206946fe405d81d23a648cf80db00ba0b8c13c43e7a1aa0954870855d04160f4c1128f99031244dc406888721c50e8e10e800a86eb036c4fb4357a27233ca177cfd105de2a12147c2b3051e1d32116c54504590b2621782c885a73b7414e8eda809313e41f68048836b22f4a9e4183806a0444089941915fa12ec07d80eb030606d4ac1812105a650bcabd8703039e23e43e642d385a22d3459041b58306044425d80eb006a2adc57e94190c721284476957b1af21e6c59094f48307044457e8035030606d44bc87cd09e60d5a0c1c111097603acabc86ed006a506488193cd0f36560c8b294151af1046605083a301d612ec3308183023255e406b8ea507821854018830107ce0a641ba957b05a636421f3c4bb03061984195806509fa1914ac18121279a034ca1c42d3aaf6552426e92e31ec6290c3ed4119874603ac37c84bb0cc2028415882d311de0f9c459803b05a20be4251957b0f36560c90b811916250b4e1d180eb097619841f784dd05a50fbe03c83a30c8e4a1c7b18f6108d617021d1c1d5094a0754abd831d05ba02ac40082990f424d9c22d9383094648321abc4bb01d60d5c0ea870311f10d5e05984bb01d6185c01a81cf19220cfc14c8afd28324f14050843f11f20d5c366809b05061e6c663841885630e8cabd849f05610e8e22d9575063a0e8c07542b188f2560c22d9575084612ec1f786610c560ac487f82d10db9108e55b80eb094a07521f7c0a113e21bf436f84a501ad0e8e25d81830cc2116caba921709ba0e8c34592470a2255e435f897b01c2128cac18121092245d409843a38976198426e8ab708b655d43fc87f70fba464c24383a30c120a641e083658d120d045df431d89b6185ca4f82dc8533197457b424f8d8623ea0e8d32d022106a633988a883473c5c2908ef683271b34ab7412993fa016c4ca40af84620c12042c5db097901e633386230cce01e41e58085077215440578227046214ec2fd88bf097631ec08883ee8163214425340af8b120d92042c1290166044405880a7010a0f441e58c8f078a01e42cd83b90cce089c18e853b0bee17ec0c988750bde10941ff83e9015e131a0c9c53b0bee17ec43a85ef084a2c9c1ff4129810a0f2c1e28667081238ec129409f966e01141758030810f28f40e88908810b0f2c1e28085049a100a042c0850cce2b9ca13408587a20f2c64783c500f20ee42a8845f08120ffc29d85f70bf6)) (q (ReplayFast.packedGroup 6 0xf34038c5e500e20c1c0e8806480e309fc1e38e1f21820c4c74a80dd00e20c1c839959500ca506c31e80fb169a0b6a11dc23b001509fe866827f000a0dd4189825286eb40042f2827f044a0784017830720e64304038824d1d2a100c47e80df012244b432a896684ff4304858854d060e41cc70f88230f5e1de4800823b01c209fc1718f30860f0c1c197ce950627319c0324307a19a0b44860809500ca40046b98b091c3e094c18391c10a56082c7ca803d2ada1c9c3e787310eea206c21d925d04fe31542e043079c3e433486090b108062edc048840b04f60442124c3ed2175086e032829d286e413a0f7c0db200101c60388f8d1c3d0636a7e800482e33d5c2418f4e82d300cc59c407f80fe4a542f1414b82e20eba00fc007003d01fe2f2807f188e00ac0a58c75032e2ce4011860700ba2a5c2d480e90516092c7b881691bbd052e03f80af988e166c41a407f80fe003401c8403081245dc38395291086311c05780530772475444c407f8b364922015c07f0055031697d89ec80ff0eec07481ef02960e3403980c5045e3a24112814b00fe4a54a26944f13fe31ec1c48e4117f50316074814b1d4e031410d821d04223a241148da68297052c9788e508297394474481ef071a311c6d380791d561c7c1dc8e9b118a39841c284f71cfd01fe03f8e5106ba07bc1c6814a80ff01fc1758e8880ff00ac03f92d900fe01e4753802b03de3a243698e610abe08548eb880d226e0eec74d82d70ad101fe0158d7300fd00ae0f7838d005639440a5cab70e3d03d6111830680ff3a247288eab01ea50d403f40f5831a07ba03fc2a11d2500ae0f78da7004e0e3403c85571d4e15241898e51006a045408994191d464f1457e8111011e09bc07a8e7f097642dc0ee85f32a7a319431185f70296128c1e9837b075200ac20f8c3904923a7c730807f1cc90c4e1ae8e5085bf4a544ff41ef9ca2043474981ef1d5650dc14f8e7e83df3a6472883ad021a3a4c31e8e7f03de0a6c74441ef8aaa00dc335811104de188c6038e52826339ac7f28029026104d68be80dd187504c67f38fef17223f92058cafd016102b602a807301d201c4056407387a6128c252807100aa0014037806b252a01cc369813103c204d40f783132aea060c16f806500620f54162842901590c4e99a80ac83df04d40f082510496100c1ea82df266a1d4c3b4826b10ba343436b853f111617ec30d8b18826b0784996870506e600642c182510806102427c83df07ca18a45ff413187a61b4c038800500d601cc94a806f04160234098813503dd09ee47e853e83df426400286d31ea6044c57e819302224d243108c48826b0014369806f0416191c208880d10261eb49bd813503de319c94b811083df07bc3468ed283df1b4c7604135849a092c2018e89115202442c88c488263191c87b910b0262426c7d1855d101a010489b940b03de434c7e582550556092c7794131a1ee4e9488540ad826a3f42046c0ad0c8e04c480890070aba179413d83d3000a08941058f7700820cbc7378ce9202615f432c88910a16203415582ad1f5e402438891371faa02442db839b03de102c12a942718ae4c640468cd526d2150c18980710222021a197c13118ce3b8213dc1311fca35cc1e9413187a6001494a83d300e2001425280ad026209ec25280711fa2015409ac04505c604d439d873d23261e749b389090df212ec51e82cf0b92485c33588b3169509ee022820b05f64cb438283730672006451e8111028e0c8c4848f331e6a3ca430b93d50cf616a48b1832f15f504c625283d3000a01c4105805509464d7c1ba86cf02620bec9968373088217fc0888ed11e663cd45c58f288263082c4bc95752af6560c0908131030609ec7998f3503423ca21bad35f094a0f4c002807100aa128c2168427033a0f549b882df92f255d4abd9583024204c413dd5750e721cf43f587f905ba03ac25d8661022212c490b811909d62c4a0a0c96f0282263212bc035083108e663d83472366094c0ce826d00662abc09c41a783be07840f981a681a70cac069422dab92038416f41a380ca148451f81a2841f0d34159806483db19cc5f741eb9dde36cca958ee0835f4dec4118d9e82ef169c46c93c282b7126423d401f82b605dc00f83c50bca2d64311847c82ef007c1e2815b20da1794abb944c82b70f1486190c10a8a0f1c70c855918a603a47c98619007a4ba47e08813049a1ca47498b092ad9007e01b8559003e430c86085450c8e0eb485a91431022206c2e090c2800f04340f5805d0d2a001c1e283c7075a05dc70c90c1216a430c0ad85450c46191c251866322864f1c40687112736102c633953d080a044457e8c89117905de0038177035e129402e83c70d2a04340b886090aaa18f40888cdb109235940a889790dde375a0d7c66b02e105de00386950c4605c20adc171073a4312003c05d078a0f1c1d681ed07fa001c1f8815b21f63a9c71a905f21ea0e0403e803f03ba506c07a81ae82b701741f883fd021a05dc1d683c702b638bc879822d1d35056e02e81eb021a05dc2a281ed07e2001c1e3869506fe15740ad8e311bf6169c107415b80ba04340bb83f107fa08e40ad8e9e847315741bf805d03d604340bb854503da001c1fe86950b4e08e473f820f83ba083a11cc05d021a08b40bb41ed80ba04340bb82390d32) (q (ReplayFast.packedGroup 6 0x4c542e685e70e12278a04bc07f0406210c04b408386ee1792040c58f0b0a0cbc2cd8673060a1c2414585e70b9a4c542e79157281a2b841b78843060601e41e283b9067635e4096836b024e23dc04081a5010602f219dc4a708a611da197c673078a0ee42cd83031ac6129c2cd83050e12179c2e6915702d21ab459c42e5806a219400d84188103100c2d78081166612fc1db40bb888212a408f832f06d21b741a983a92ac2142c22384c5017611443ca933106ea13941ec82e4865f0cec41784410dba10fca8f832e86d30c1c21f86f5067620bc22086dd24c10cee21f83230f420cec183836909510cee3a0878d08821b7421f84a9023e4d5c19d8d6f06e90cee19d82830a791b7616c843e8da3098443146c9a8a61242052cf5b014904a67ad81288d873d6c44d409f9eb6027a0c1cf5b0305138e7ad84e285333d6c14c41199eb60462158cf5b05610a3e7ad828e810f3d6c04342ef9eb60bba026cf5b0099051e7ad8146812f3d6c04b46559eb619520f3cf5b03cd0c367ad830c87833d6c1e043c99eb60f2223bcf5b08ed02267ad80888d833d6c55f46bf9eb6322a083cf5b020d19867ad86608d233d6c716468d9eb62c82343cf5b222d19ee7ad897883933d6c0e4466d9eb63f42082cf5b020902667ad809881d73d6c07546679eb635aa022cf5b008919767ad874c83973d6c0e546599eb626ba328cf5b1211193e7ad8a3c8c733d6c8aa462d9eb64542315cf5b22b518a67ad8a848c333d6c36841239eb6048a303cf5b263517fe7ad92868bdf3d6c9a745e99eb65172050cf5b0141178e7ad879a8bc33d6caca45d19eb655d22e4cf5b2af516f67ad95788b6f3d6c4b445a59eb62cda067cf5b019d075e7ad81d68b3f3d6c49045939eb625522c8cf5b128d16367ad893e8ad33d6c49345659eb625122b0cf5b12dd15467ad896c8a7b3d6c4b945399eb6250a299cf5b123514c67ad895a8a3f3d6c494451d9eb6254a285cf5b12c514267ad895689cf3d6c4ae44c59eb6261a25ecf5b130912c67ad897489533d6c49244a19eb62622248cf5b132112067ad897a88ff3d6c4a5447d9eb6245223dcf5b12b111ae7ad891688c33d6c4b0445f9eb62462227cf5b12a111067ad896a887f3d6c4cd44399eb62592217cf5b125d10b67ad893888473d6c49644119eb6244a1f7cf5b12550f9e7ad893a87bb3d6c49b43c39eb6265a1d7cf5b12cd0ea67ad8998873b3d6c4af439b9eb624721c4cf5b12f90e167ad893287033d6c49843759eb624f2197cf5b13290c1e7ad897e85cb3d6c4c742ad9eb6263213fc63b13c908ee307910483d305dc10f809481ef093407b415b96f6482c46e410395ea4684081815a833f1c0443e40a58cc21f9c14c40959c42067c0bb8545014a384c1898da1012a0fdc1f58e1d1c2e169c8b588170f622eb470d858100c90296052806506ba2adc56b8e22814b029411d80950a320c4c6d083ed1c2e01f471081e926f508ee6ff8e1d0476388c23f8065022a386a11dc29d1bf250dc03240a580ca00d40528e2309064e8470d40a580ca00d405285570c4654f408a924515fa4f1413781130cc6386c336814301f611fc70e81730412103a100c07d1752055c0f4c5a70f4a1ea43d8881b07ba4514254941e833f0f2c04a40ed8c0a47aa04ac09501da4bc403240ed81da02546ff819f012a492c032419f844e166c2ce944f0a66513204ac177033e388404a8de50a8a088c6e6820b01da3864974880d10262054408868d0fa21de440d8ddd2266093470b8b0904fa10e412a8200833f02540bb819f1c26388413f83071681067e71080ed1bf237fc0cf829d1c45067e0bb8545007237fc04a820b075a38549ec8811103617948b485c12266377434a8e170c4654f404884630cda3122020c2ad0082434a04ad1c1012a37942f2823a812b067c7108e130bca002c6338094833f388470981771682067c29185a90552377412680959b42102404a821081db0194172832f25e237fc65f859b01da2c2432a896703d225ec1718920865f0b940328e210c7a0c1e0bb8e1304fe00a46338da085cb019401a91c1249249147108e1302ee388c6338da1276e00a416dc7a9033e206c29185c10c1e34d213fd1ad0f52206c105930d0551007e1c6801e8437494c1a385612aed07be10d859b03de0fec2f14249a8de0f0a114c2e105ca022a10dcbab03df113437d85e104a21ada0c0d0150d2e403a0a0c4110a8a16f204ac0950452088c0a0924500c905060bb8a431c4601942418ab71c3502561148de502ee33d407a87a910361334014809503020f540f783ed01d2179458480ed25f2067c5d081410b42102c27341ef896e3ff4241806506ba40120c0c1771bca33d43d787a910363fe48a286950e6a00a45d481570f4a1ec403e9573095215147a180e9089613e20bbc17720e635cc70f90cd065e0604858937b0f5e1cd416d832f03de4324038807d049107be0c089d100ca00d40bb9073219a0cbc0c090b10a9a491496c8aaf0416387c7ca81ef288905de0bb806483030efc038417784fe086c8668e1f18ce3a54012820b00e2400406d8307219205dc85d83eb030242c20bbcc671d2a169c9e181770e6a431c40f8115108e433a183cc671d2a01c418383f721610c1e70f80db00e215341f689dd21750b6e48090008437491410d90ce84ff) (ReplayFast.packedGroup 6 0x286c5128a230672184437682e9133e286402d81bf025e287424f80ab143d026605480bb04e609dc191806d01322af4568833913822acc09e838b0e76464c27a4099817606e40548273017a0c8c04c833901a6270c55a813d07161cec39e91930ff2057c06f807f27fe114456540d3867202a419186ed05d2034c416883b049d034e0dc82730e7e0e2c5cd89ba813301b419180a9017609dc3608305027e026431780d3024220b209fc27304ee04fc550861105d2459409082810f060a8a09fc2e90c620484416940682431cfc1398277071626f2069c2e9280d02ee054806d024202ec23082e9027e142c30886ed01a60ce428495050f3a20a40a9830f0a39054e036846105d2142c308850903761bb4a82879d02a61e0423593cf16ba1f0c04c415380da0c12069c50b0646034a09fc0a900da02f410d8341027e0c1403684610a120d0c23d867d08d504fe23082e90436142437a95050f3a1e241a08593060614743188283056a07940b140bb815209c409f80bb06720d0418340bb815201b405e8271027e054c174832302aa0c0c05d821b0df6154421c81e705062bfc3c38791267e17a46ad8163815e08420aac0bd015209c409f815502c5062609e921905720f220b1c39b043612a20aac0a905ce02f422685e515c2020401891c90591054e1c4821b087d04fe036812582220752090c0bd01520c8c036851f07ce09c4271821b067210441ba84230c2219fc090916307b9048628f827109c6086c1ba806d07ce108c33f841106aa111c1c085cb023a127c1c2411d8dda18bc2808318817b02a419180a1068a0d1c19c8667017a10b4036862b0dda18442b0867f027a44142cf40d38b2619fc09e846b0dda08ea05ec06d0c561bb41398d0903722e6c55840a9801602a405e811d09760cfc069411d940a282c13a856881a701b404580bd024a184432c8323069a047433f92b522c60f2205ec0a900da022c191821b15be0ce45038a15133a282430882eb0cfe02f40698a0f08ae0204a5040d380da022c50a861122c502f656f8569037e01b4045821b142a1bb49288343141e283447480e1025d02a6036808b0646002c054813f0436494419c80bd01a6184409086ed1362299c17593cf06862a22090c06d0116184405e86f30efe137c23e89ad0eca037c36c40d380da022c4db844f19da29dc35a80d314da04841a18a8c81071114041413f8016055c09f815500da0d4209fc06d01161854005832307921bcc90c84dd241e04fc09e946b0ff21fdc08e856514f61f748c9848702ce116c06f815300fd02a603680a9060905560f782b8824b2a0c5318275089d04765378a5504ea14e207fc9e70b2102a6036800b043602a205ec1b7037211f2036c0bd00da0494050406d817a049403680bd000a19c4335867323820b4425284a30bde19ec07f824b02aa084c348800b04221b2408e8e33224248cc4f880730e7a1ac42188cb682ab03fc05e806d000a19ac33991c1006a4e84a1a82c70746271207fc0bd00da0bf4002866b0ce6470407f8035286e319c9d0811104fe2bf4429878b04a612ec13081d70d2205b419682c7138a087453940ff817a084c032869109760d94a93406d81fe01b40aa8031006a506408893c5022612ec07d8c65169a44ac99a85a282ab02f40aa85ef05ce002a0aac0bd024b081400540ff81fe01b409286570cc60dec1b685d718c2058c922815502df06b4a92415581fe01b432b866306da0dec2eb80bd0bde04946308691238201cc018815505ce0b8c055831d094629e4539845b08ba054c53d416381fe01b4331816311a623820b1c0bd02c503fe05e80ff02c704940c4415580621294865412789da512207fc06d01fe17dca9e40ff824a1b5c36a806d017a12ec63d89930c3a2fa408885ef02c607fc018406d824a02f40c480bd024e049403681590d22222c31d866905ca084a036c125111605540b7812702aa03fc03680bd09761a4413091a7049614b418882070b8a269a07fc12502ea222c0aa803501fe44ac093816f017a47041258073177e0f3415981d780d2002a0b7c26d195614b48d340ff947608f48c28a2b029e03fc1904155824a222c0ba8155047a4a740d28cab064214b429b93930529055609380bd024a222c0ba816f0936092c65786f902a905be1488293002e4f72093c125111605d4382837311ce092c6574125824a049c3828582824f02f40028127024a0444106800a824f01e405e84bb0d22049400585ad0425049605e8127249601e4092815584261a42092d249001a2264092824b24b2003c8e08a470df20f2c20188b3243d049e924800d113204941259259249647046238a47017a4cb463d9309040a4944a928629050206b48cb877d19d6113c29c8569070e11fa092c567148e492c2a98253048215fc13185410936180c32d411d894209dc58740bd889a3d9204bc39b04e626f2034c095043a05da029c0a10d0e01fa027c23d197500561e283d100a6166c2c28097017a081c00a820310863d1c6558125009e127c1dc858f01062b8408e849d024e2d8c03483ff02de315a093c2031956075c1d584c1253a055205ec3c507a2014c24f83b90b1e16140419165182e358c98a860510fe17342f3870907ca37045b183ff020a075c24c4097878a0f44029849f0772163c2c2859b0946020c04b91651ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc3d4881b0062459c708811501c9039e6ed8d9f0db63802072cd9f1c0200a4704807900623834922820b152e148c5b940b98f264732056c5d50b7102162178a37086628d40418a3880ff003c37c86b110f2058200ec4bb001e01fc5df801d05f60be4a1f8689139a543408884af04460214518804b266a0294a938ede810b007403f800f05f227345df84a3022227c41df81a280ff00740078132803b12ec036800f09462efc08891c10971003e03c84bb02221874007808506821a940f18019033e007430d80ad016e1aac27088610ec61d4c251807e815b187400781e3010a1a9410580ad0df2191c34a80b9110a168477681411ddd02e633586e0810b187400781e30032067c00e84bb0df213fc35b86892a4e0192025c64f0b2a19b2007c6570c36187400784fd10c20d3c3528033006a00e40cf80ad003a1be43358407231e15bc1a3804a801f00e40078033003a1be404286b6815b02b41bd83c700f2007425d83cd09460eec4f8811100e6074a056c3cd003a187430d88690b9e0f1c03c84a5077602b41a38d7a816f04642e8401d803a1abc25d86ba803b13c405c84bb022206dc073801d0c3618742e7801900160cdc00c806c803b039c05c84bb028e186c30e81b70b9e218443485c70d5e133430481a9066219b400e85110ff21cf43ee86e3090e2aec22d85110fea1f1c08880b701ca02942f18b07082e4b5c1ca83d51ac6349c90640e5816e14443fd87370fea1db412e80e5046e50aa00ec4bb099a06dc30e861b10d221842e780b903520cc4516866d022213ac342801d09462c3200ec4eb1622117400e8f4e8353193c5248661037228e2073c0b90c3618740db85cf10c221a426684bb01ce06a4217864f07ba19840dcc2e3108906a6198848081cf186c30e81b70b9e21a425e80b90976186c30e81b70b9e21a435784cd01ce158419581b881cf02e425d81470222186c30e81b70b9e218443484cd0352039a0dcc1470c9e0f7428887f90e7a1b8c42583ee835300640d4862905ce19ac01841a9846e01b424882cd0739039e35186af0c3618fc18d91e105120bdc0cc90568173186c30e81b70b9e167c278861b0c3a06dc2e784bb134a186c30e81b70b9e21a44f581b906560cc430d861d036e173c43480450976044443085c70d5e13343048695017227844df89f90352144400c87f90fea1fec03687dd0eda1f1c39b848925a2097c20a80e712223c547b341b78d460dea0cfc61b0c3a173c21b819e834b0ecc2464041842a01020c4c43d09f505f6331842481a714bc0694165802e0a120b1c19b09ad057e036860681af035c0164155842e0f5a0a9c8cd041104fe1688348827b11cc311412f80361832090c2d90ae104762ba88868217036c1d8410780da1afa07fc0551e01034e29d8588817b0be40d340bb8bc20b3a054c3991e4102866728f0a81330bac2cf40978d860b8c16b8438811717dc0ba407f83ee0a4c2a088630da206940d5810b08ea1a3c48740538bee0b52025c6d700261adc2818251080e463c2b181650061007632b84bb022219ac1df83cd07960abc3c78053003a012a029c44d087a46c417f404b80da3bb46d98ee11e2a3ada016c05324a601b4016800b012e02848dc82730922014c0028069042218ac02582d106060aec03f842d29d20cac31c94ed0ac101fe02580530016084403683030576025c0028069005a09cc05084bb0b32199c196856080a701fc005806d009601fc04b80a1237218ac029857505a200b413984911b2210b203fc04b012e0a2a029c04b012e0a2c025809700da02845bd81cd02d24bc40be8252809700b402582730016494c016804b04e602bc005404b812e01b403f808b00960d7c8dc8c9d265a02ec029404b809602bc050407f80fe17fc057804a80ff012c2ba809700da46e464e932d00fe124431581cb0b3e0bcc88a404b812e01b40258099011618b464e83888133026402580970152494c2b291b9265a02ee54985690efe26ca054c099012e02a48dc8c9d265a1244216877f0b3d02a692985fe8133012c04b805300fe17fc18386fb175e234c124407f993a55dc31c4053889e31ec2b2404b86be494c050402d805a012c0578097005a0a2c025d253005b014c04b80a1237200b467f84e6805b025c05091b900da18ac029839d137e016c0168107154a10c421988eb1582012c435402d812e00141ce8053137e016c04a806d0c560bcc37980a1005a18e425d8d09065633dc19e8ab0805b025c002839d00a626fc02d809500da18ac17981c701421dfc308832d1a122ac49968ca5005a449426682bb0a2621aca6e405380da022c03f8a5d00a6002c10d8adf1352298c3bf8a0480a701fc52e858d01420264029407f8b1a01b404580972372028452b86f5038a528422b89a91dea15d403f80e122ba127c07f40998866020c52c409780da02a405e809915be12ec19f80bb04e209cc36085510712309c21c809718860d0a04bc0a9017609c405e809915be01b4139838909761b0419f85510cfe0d5430c8097023a172c04184b08177026425d80bd15be02a4191806d256a0f2405d82770cca1b04174883e817702f404c8adf067e4ad41e484bb00da142428585931246118204cc0bd01520c8c03680bb04ee09cc04c821b03de0d0450d866503122aaa04cc0a9017609cc13b806d0132) (ReplayFast.packedGroup 6 0x2a63008aed07fa1a0a053c047049a09446338463015e0ff44b88ede808f0054126803304a2319c05980a703c2041c023846301e201941078165051e1dac0a7822702ea0c7a023c10718ce094412680b3014e011c01980a902ca02b406386d7041e053c06a40a9802a319c1e091b901520dcc1b886cd0d9606640cd831f0212042c1e383c501c5042e00a805d1e1605c4a278c0b0595042600a84a718ce0fe41fd83b315ea1d14a2740a998ce00cc59c822f01c60fe41fd88ef0152180460581470b65038e63380e307fa1f8461f4107802a319c128824d014e011c01986b92a1a00741fe80c7078246e463d8b39045e0fec071c05d168a05c2063c0ad04d6088c0f98adb006102b622182231e7d029e0598c6700ce01b4126802d04a2110c11c83152372470452380051c662d140598c6700ce01b4126802d04a2110c11c8315000a47045238e331e7e0c0c0fe91b90066029c1fd8021189e129c10e846f0276370a033c0150fde057a02cc0150015012e00a83c0808f02cc00a8251009646e40238463049a319c02c80d7027249640434059802a094402591b9008e0784218824d0066319c083808700ce02b41d68058815b038c023406789f20fd45cc83a1018e21fc03380ad0a81041e128804b008e07840198c670d721d44abb838f1ebe1bfc1fe83171672088c17a853511960ef40d1404b802a09446338107003a0f0400a8251097609346339259027e012a083c04704a2319c05980f100ca083c162876b006103c600a865d00c9011e059801518ce09441268109005a042c09f810704aa00cc0538047065243447e191c1015242cc1fa90f92179011e084860123820054016825900da011c13580f510be03c48d04047802a01b401684310dae468c06a8bef029e002c4358051008e0f4a09fc2511b91042e00a815f049a00b492c806d04a20bbc314866d0d9209dc059842d23da137434893b52a1a2134193856082130054016925900da46e4221823903aa1942057c0af002a042412886b918ce0fe405980e9029603ac032820f0ed60b147854109802a094435c81e10066319c21880af07e602cc252804b074210ac06584c9027602dc77540af84a2319c05780a88203118c31186ff1101038e00a824d00660944633843111de02a460580af08c64cc42538495014e0af4a278af5167250ea057c2510d720934633944917a9020e8e2862480f7106c1864043878a01e463380351672154c0218083118a092c924840f13ea223c2c5807b081200546779437269203c203dcc670812100c03d80ae810700d459c943700f2010c0ec404f8e4a040424740438aa6469c1e28c67006a102420194370106154c59c8079044e167405781a7009e27d43b4827b0086315c1258bf705662b6c5e040afa86e319ca1a91bc810700542a98b39077201e4205935f005a089c2c5859d01ae368c9a4807b15b616f405c86151d223e44085908a80f74cb41c79251135501860308df50da601846fa83c71dde319c73d9013005235cc7f88f8307a2001482082112702191c34d855704de446457e87b480c30054777807b0c8e038c0578557010613bc311806125f63fc463d8ce101e1020e77780af0aae038c03d86470106314c7f8813f0c4502be03d8eef18ce39ec05790450d363fc455b90370212120c8094109804a319c8e0852b077e044410583ad0af2055c6cd864a81c750dc7774083815e08447c18eef18ce39ec041904080f702bc820807b2026038c7f88cf50f4e1c5410f93a5203e3bbc6338e7b0e460ecc2bc40e380f6404c7778c671cf6009401a80af2082038c8229245155e082c9c08f8281c701ec8098eef156e120c81b407b815e410403d8ff1238213bc10590450a8e038a03dceef286e3bbc2c09037015e410410f855918ce39ec01280351fbe077407c8141077e0eb408980e90af2407c07e840d0e260424812807b08160fc47db8117284d050614e904481c73bbc6338e7b004a02bc82083bf0af20eb472a901e815f0f142ba8eef0772407c057820b249502be820803f202601e4822854f26f23bbc63384ac810700949009012802b113400a85e4810321fc26383f1099500562268081002a113442180ae802b165c07183050bfa067c2268597002a11340a0808301c656ac0c68cd5005a01e4447419f8b2e038c4f14195917a031400e953c828f1854290809a802b005425341419606494a058c55f0329023e76491aa806f10c40888afd011e150c0478afd02220d7492280450aaa00dca0d863d075a160413780fb01622144165800f0ca21884336833305c652ac3788b82823b15b4895411989760b3a073c0e50172039c8408fe5023a3ef4002822504663e2c83f855f0231047602e824d0da63f948408e8701be3e2c125906b000a08cc83f855f023a204c40887331df50466349811c81cf0f3405c40e5878e02e60728e0101720efc70340b981ce092c05c40e781ca38047078ddb0b52039c21880390ab200c46338d9f2382378c3c9820b119e1d642028dcb04aa231470692f927aa207470187331872014404e864302ae2e2412b40b9806210c407380b918ce101205cc09501ce382c0728e011c1e10c41f980b91b3d039e0188c671b3e03947008e0f075a0f141f88e031c1a1d5c70240e59c1e0e3408c80e70496039404a411998ce00c2072c54d071a)) (q (ReplayFast.packedGroup 6 0x37c202bc06101d201c42a2802701aa082c10891c107a635b40058e6f01a2023c7d7824b047a3fd4102832b065a015a06ac00b00c203a402c822302ba03a4030805904460eb40588d1f1022206c4098729192a15148b585bf0b821494293869503b630dc0c883f101aa115434b824b1f7106468138e73031e3dea0aecf77058639ba038c02701d237cc808800b0a5606441088f81075a1bac01e901d2ada2e1c1ed87271f6a408c398824b07e24974038815d2075017e29182a8804f009c0ca806101d246b43d4881b0f5e1cd42a6800b152e17042918695036e30dc8218df71a6a03fc02f925d0efe34c20dbc00b186e39f2013c029004e002c6ce4195832a3bb455b84832069065603082db235901ae25d81b6806f13fc0a7402f80f200bc1fa84eb0d521abc0ca841f0e3900be007822b07ea13ac1f686a30d5e00dc2ab802f24d61894129806b0bf6509c1da824704890a2e2db82ce806f0fc41b14015802a00da05bc015016d026600a8098813f005404f4183802a060a144c01505310a1600a82b084ff0054147427b802a195210cc015043109de00a85b484eb00541e74273802a0d62009c015002509c600a866084c30054346425f802a19b212ec015099d03ae00a80ea808b00540224259802a177a12bc0150ca1094600a8466849f0054624415f802a057a126c01516f5092600a8838847700548d84239802a468a119c0150a2d08be00a85e2844f00542e8421b802a172210ac01528b5083e00a944e841b00549064209802a167a102c0150ac1080e00a89d283ff005455d41fd802a26fa0f7c01513d507ae00a8ac083cf00544ff41e3802a2baa0ecc01513f1075e00a8ac28397005425041bb802a12420dcc015090106de00a842c835f005451c41a9802a2b620d3c0151639068e00a8b16833f00544e54197802a26920c6c015162505c600a8acc82d300541e1415b802a0eba0a7c0150751052e00a839c828f00545694141802a2ac209fc015158d04e600a8a20826f0054513412f802a2a92085c01513c1042600a8b0e820f00545004103802a2c7a080c015169103de00a8af081e3005456740ed802a2d62072c0151589038e00a82ad085a15841bc83ae81b300545a18b5715f62bac9c68b1681971c94069935f074204ba057c0af077e01841e380cb1bee3fcc10f83ad204200fc9ec80031026319c3948e7d01fe55b2065c3bf015e018486c83ad019650dc06c8fe7053a3f5a06cc3c700c20dfc2ae80d901ca378432485f10aee20344088465103637648b3824b0129036663383c701d2018406c8e6b2396023c67c8fab1fd2092c1f88fe3239a3fb206cc03f078e03a4030821f09b2203440988110e221ca440d8b7f171a03541f895871ce5035673b8d172ad9032e1df80af00c20eb41e390d901963ba401886531b663b8c3a7848b08f20b4a065c0e900c2116c3418db31dc60fc41fe86c51dca33e472440c79bee1a5c6f840bfa0421a5c80d40af877e03a41e38df3075a407401f8c29001639e45c38fb51dda50dc12581d88047018419180031c5200cc2a5869901ea39240118eb71dda031c1e38db3015e437416180e90196170c40e83eb0e6602fa065c5a707d63b92063c3231c52008c776803301ea3adc1088fa124023b82057c061006604dc6d980f51c923adc86e80231dda157c16180e90fde08441fb80a7a5823b82011c2312382008a04ec0a70046027411380ae815b02b476540af89ee2bb204ec0a7004638a49248011013a2bb425180ec813b005492480110aa6119c14a829702b60ce40cd81ab13c6040a011c003032e2ce401180a701ea05a41408c471dc236cc7248eb726f600f43d787a90e6a206c0568ecb049601943eb85a71dca02bc0f5809d026e200c60d40af9dca1cac36240ada6f61ea440d87af0e6a1e948a5854b090a4c849d993b118d20364a6840a7988e000c0198ee105a6092c0cb8db310de3b2a052c855199d021e7a58ec71e8251a476b4083802a2c02019c5eb1db5002e059825118ce0194005803304a2020c9cb8623181a118c1594083801600cc9cb801504a209340058083003a021c63380a701ae0294054c6ff0189029e00a82510016093404180ad2a4d021e128824d0016029c00e869500c2155c63386250bf6021c1fe8edb1d960fd476f83091dc22444772408798ce00cc0058557014e094400e86250bf217dc0549397049a020c25d80870202019400a8a2d148a3baa054c4eb0986074a053c087001609340198251014e02a405984f928060acc2fa93968153094418940a78152002c04380610aae00cc1288c67014e02cc1fc8065002a03a4775869d027619441d080cb099102a60058c6707e60fd4053c39703a5020e00e85570105021e005855704a2129424f80871abe2da2043c0870016319c0e9803b0c45021e00582512372319c25280471dba13c461b4047802a5132005c0b3008e0944633800b0d7254341fe8edf15da005400e83fb09d613c41fa80e91862129c24a8427028e1692005c08723820054633804715da094476f92b9010e001412680a9148e0acc8dc83fb168a128c1e980f70015021e00a8c6704a2093402380a903c2029c05792b91dbe2bb415991b909f20fec2538a2f08da03a47ff8086815f00540198c6707e60ff41fc868301d20eb410791b9010e129c224847111e1) (q (ReplayFast.packedGroup 6 0x2d4105844b094a000412a803b0a1a02ec31180a5087609f43bc87d2817702d4225800b094a023c99a90030212088c145408f8002010c22583d3001652043a9876922c1010e000849f094a002c22580b500ba01e41e2804307724d7c04784090212146c13982310b0602ea047c0d1026a0d6c6d481910805017e928808f0f25017605a844b00161294000803b00ba082416f81070c1e188c7ce405d816a112c00584a500020174168925100be100c20480ed07724d7c668931315b503b6168808f95b607cc11a405d80ba017e1c6844b094a00ec02f808f0c46001c109405f894a00ec311811100e1017605a844b0016129424f80010076042402e8231059d017602e802b01d2082c12a80ed00be09e43bb87ad26f6442c3918e3680bf00ac02e802900bd03b61e9839501d21024266802b00ba00a410580ed00bf036c71a805f024503b613a80ed0c660e14249837481db03b441283e6821313cc20440b58896002c25291c100761024279862302220462052c027015d02160b480a500b202d400e83230976268c084825f010a033c0dc818d26a2067c3a34109816a12ec0d780b5034e12ec08480a51346134c28887f7232602940b4801d0976268c1919350821305a405a800f0df222cc0c640b58212069c0b481b90206063458a80b50ff21f74251820d2969042608480590372016c0854109821206bc0b4806d034e040c00084ed09b637c2091c0011c6d04260528123034e05a408184a3291204243fc873d294e042a0d3c0a5034505a605281a7034605a402c81b9035236120b4c0a500b206e40d181a702d206bc34581a98ff2067e39e838b021505a60d380a5034606e40e384bb020652243fc882909b6097c02c82e90d8e23cc0b482330352042459a839f1886305a052c4a50076127c0dc8103034e09dc30780590372278c08581030212016c7b740558796191c37c8041003a003c0ac8497111604441a086350c6e232c125805502be07841f680a48317437c97494611b4905fe21e89aa82f3084c12b41759d060a7475a41499cb60eb42ed414585a2178404b89a102b103362ee80cd19461d7a09bc1750b722ffa096c03b19ad033e275843d265e04da026cbb318de02cc0a481cf025a06cc274817f028a4f145ca8cdd019d01160e08107008a072c0e4851310021e843d1810a808b191c28684a7038205e425481cb0c2a191c311800302221bcc022845f0b6e309c318864d284a14cc413818b0f0a14a415b40458222073457e812d008a143c87487f90a661f7442c848708b6358c984839f00990116322850d008a0e7c01a8c0682f3072c2868615038e144c3fc87dd1052121c0db845b033e05e402294cd03a905e630a81cb038e144c3fc8829036e067c0e087dd090e116c32386230006044428681d302f2075420980011f390756323850d094d074e8848413094d072e0e084db020d07060de84bb032d06f6379850d0c2a191c0ab81bd09ba044400187db071a07040e58045094e000403c8f3c8397188c0ab811103aa3d447aa8001005e36fc2d88f44838313740de868b0fee464ca7386150ff220a40db819f087a080c323861502ae0444001862309ba06f42868079038219047b082d109d6129c1d98c1683831a2c3fa876d0c8e18540ab81110006188c26e946b0de608240f7810b26121c6c0fe802d00b2172c419821719f906de16c864c82d318bca034161800208d20a3c14701a5012602481d2829b118c036414783be090a09bc3df1a7622cc27593e3029a06249f44131868e007208cc03b094a01c2073c41d2aa1034e0058252813f3ce46de8f2b17763afa020c00f02c100ee225803b09e2010204cc1690412072c7b681b881230114171825e811b02340a3813701ee515c0f1408d85ae065c08381d928ae080a037c20905ae056a02ac2d300050106005840880033e1c005805900de35cc1dd83cd078e0f4402a81b70002039c11281e1011a011c107932d24a2044404f8cc501a644b2000c1b7078e0f34201840900b201bc6b983bb07a20894048822500023a3473c8e9d1cc601cc02381c1041d000604c80011cbe39747228073197a50649a4820e8003017c000854925d2157c4068811226e206c0f885c1055604640988e711f420104a1b8e6882331a54039820f0c2e188c748409980c23a3c0398047041e49448ea4091805202449008b9100be3e7a048c02903c2100c04c80611fde3b5454b8fb50b42092c048912d049e118c10740998812133403980df02d2082404c887b023242a46988623029e42ac34c84aa83834cb492882ab02221ee4205809e836f0f1c1e6840300b201bc6b983bb07a20174015802901d201cc11281e1036e442c84c8ed5152e083c7e485a1012244b20dbcd030551017e02f8a96832b14ec44b83e8832312dc9e5921d0a76240a0aecc67081105561e883cb008503562058bb68137088c0aa8eb6811f22b4957808f0976127c0768103020e3db4080408fa55e129425d808f01d603b406a80350f661764a0c86150f16026c0418283064a057431780f719ba04020aec7191a46070425440d58976188c25d87ef01d9023e25d810280e3000c0ea861501d9015e1088027046a0162013c0e900c2009c038854500ae379c005852b075a36741088bd9016237a444888110eae376440d8deb049617041f880950d3a) (ReplayFast.packedGroup 6 0x7f2031d2f10139017e02f8005005a032202fc04101a600b40ab80b3000a47046ce91871bce33040598d9d00ea01f46f5931911ca16649e2819280af071c0e1820880a30144020802d068a00140644051808246e409f40418082021402c814b027e0714028817118461e7c3fe94890d1603c425d813880a30214020813f0dee052c0e28059005a128c0fe81d700b60bb46b34041894a0c14042805920b60014020844b001600ec3c9820908c2147ca8c850a8083112c05991c1021100fe0038030806b0b84042402f8b3a01b44ed807900530f1404e401f983e27ca00dc22701d6086c130861f04e1005e00e86f90682232a004c0f1066607fa003c009000e0444957804300b9001e00b800702aa0056108816100b1001e00b9437002a319c004803505a22ce40888afd042212ec00d81e10052197c17c82fb0cf6017460e93350ed6092c0178c07007e0efc003825704be52ac06c4007871a001c00f8083064a040a01fc65f006a301c17d805d05f2191c57e811300e610c40208035192213b426682d1007e275c027c0a3276a2722020c19d02e6218c0ca8406807f017412a867b05a200d43538c9104ca133427684590cee00dc30b8f9725660544196943115e500de0418037064a4ed406c4037818652b456e402f875a0ecc99a87530a7d00a60048111286e005c00d81e1006a044c07d8ab71672005463384a7115e0d1465281cd04a61b34367903f0d4e301c5a8857314b6022200dc06d22620c0a00bc009006a005c0888223278a050c0368305060600b40d881cd057e034a00bc8c5002a319c0008009002e006c03681d1010a057c11486150172422c85580771d21006e00b88c5002a319c00080090416006c1df802901721e4c0dd803f005e0fc40fd8617006d00fe26e84db00bd00be84390a31d162c148524029803616041c883bf002e50dc00a8c67001200a4695802f02920f848c181ab19c204449968260805f0e3401a802f020a034c0868111265a0242017c113022222d49968091208d00a600d8391077e005c00a803507e2013c014811102e61a9a014c105286a034a00dc111118a50dc00a8c670002002401a93a1022603ec00d816d116a361c665817715c602545978a4302e9006e00088c5002e0f4c00a8c670036101c21e817b020a0bfa00dc03502264e8403d81f307da4cb41278d86802f319c01a83b3075a1024201811102f605cc3538421020a034a00ac07900020d749228235286e04546338035022603f407d8015286e00d41ae855704de044c00d90b701f603f400b80790002491411a817d04ce220c014862702a605cc08840298d5e00bc3c780d3019a08ea00ac0170036155c1378079022e34ac0148041027a08ac00a40299a56155c1378d1918ca0fa400ac149110500260048029006a319c028806b0d2a005402b83b3007e54f4089801b022210f40ca8d2a807f023c67480610002527406380bf0aba00fc031866f0301018e32482eb00c64052047c0610002082c922949d043e031a02bc01518ce0024204401580d61a540288c67006a00040048155077e02bc1c8943701d2015c09686232a7a09bc08980150cc6022c00d8017029242dc7be406b80a2319c01a8001005200240aa806b077e02bc1c8943700c203a402b9245025a09bc2a28113041600542e0801701f6052440c88830e2a156a035cc67001210241d9805118ce0004014806119d2170440e88190f5a1c540478fe51bce401c10f93f080a32adc1ae80090002055401383bf02d500a6000802900120efc028835d156e05aa028c1551fde00a41df901118ce37cc030854d011e1e94a1b8fdd00a20ecc80e4051807e0df40aa8c671cf200940aa8c671cf200d49d0829b206a05dc07c824b16523ed2014c1551be6002407480271fde319c73c815d075a02bca1b901d248a3f7401f820b170e0a6c7da824b02ed002600080090a320554013925118ce127c25280470f260262004c15500c2000463394370052009c074805700121514035838d011e0f4c3d387a900a21c5440d85c10b7e148c2bb857b0c1e082c922811d1bee03fc06a406b800201840358d9d1cde39ac1d683f1043e39c40d08e7280d70004030806b1bce0eb41f88de90eae37aa035c0610a8a13340128f4301ba02940358fd907e23f52052cfe507e23fa2035c1bb053609ec902815b03724594a9284a68013319c01480e90002055401380611be639e47f780250dd6002480883ad07e2407448590228013319c73c80011be6153428280090a0e0b9c9bc405f80d6053a014c3f718ce0004030815500be404473c854d011e00a41f6902280bf0fdc1d983ed13b233a4a1b8c670002018402f90091bce39bc8038fd50b4e009403e80a5102e45aa052c1dd007e1574388875507064ea42f6900d091647ca02fcc670002018404787a700be1c546f590170aba00fc052902706ba49147f4820b1db215f2052d4371fb250d414f8ff8811f4dec4118d9c80bf01842d3943718ce00043d287a90e22206c8a28695005236747348e7103ba15749d48755091617b42f885f32a7a47cc75640298f5e1cd4014820080bb060c113404380ba002c00080a5016a010c22584a500be023c111933480bb002c00080a500ba02d4021844b094a017c01380df01c236b46d58545041609541d6818b0a563662052c04300ba)))) (q (q (ReplayFast.packedGroup 6 0x1a544ef80010416030c07580c701da02541f48c8501ce021c04f85a70b86205c40e914b1b761eb43bd937b1c8d00ae33d81df03c2088c00582d100ba03bc0618179006e017c0c28127099a00ac4eb8064806f017406181790cf6002c191824b069a026474284cd09da013c015c213006d0096004866b0036002c7d0800100c200240018023094a009c1d98431007203d401580331dc21a5412580248073018400d800b004603fc7d080090c8e0844053402b8cf60b440f2822300b202141b392cd0f3a1d8430b812904410096a1685a91d95006e003838d0012006c00084a5077e002c33d80250056007403280b106c20a8408181a30492375a015c009003600942ac83ad077e1294000824b00561be403f800f07e20142015c03900da002c00a80b10056198c03581b5049e02f40fc8613198a02d2015c06d0006093c05e861701ad009600583ad077e129400080af01d2003c2aa8657282e0e4c0588091198a10a485b83f107be230404b825d1b51006e00491c1041600040058559007214ac251866b021612941df83ad0036034c00e805f02ae06141f880cb02f200ac7608dbf007a036c012864a803719ec338866b05f20c8c00d84bb067e018c06c86170492041c08188b10201006e33d852b0ab2002c00082f90036013408788b301c61b14022401b869a006c077405f84fe019202ec21301ad012e79b805e8013011c004401f80160b4405780031c523e8414e824b1b6639240568ee08013001c018809b06020c14a0a81e103be00241ae943715fa017400f808301a1002618281df03c25054180809b019a034c025808300fa007c00480cf094e358c1d383a500420a342a0404b816e02fc02581050c45033612580cd016e38ec025409b807e001c18281e1282a044401d809b26a622ba04dc00b060a043404d806082230c14005810d00c2188c04dd0d9013503fe005800102ee092c07f409b800236cc7768e491dc2026c9bd410d8002042e1df80268213188c03840ffa02239e46f986811f6902c63c9814f01fe06e2053c0b1014d0416962878e81ff52ac0dd404387da3ea200dc25500350026021800880bb095402e400584aa001205bc255016d00b612a802c817b02f400440fd9df2002207dc255051103e612a828481e7095410c404b84aa012a078c8610011004e12a801281df1dac00440ed82ca0022075c7690011039612a816281c3095412d40df84aa09c206ec25504c1035e12a80ea81ab095412c40d1983a0022067cc05001103362dd80088193336400440c78ea60022061d3350011030612a822e817f095406b40bb84aa089a05cc255043502d612a821481671fcc00440a5a9820022051c5ab0011027612a922e813309a4004409584d60022047c1f5001102260fb800881070904004407d847e002203dc263001101de0f9800880eb189400e8626808b01141fb8dbe80d7358400792e0808301e40204005805a0014013405f8422016202dd3090011015e5c9800880a3222c09b400d841604c43828339231608440cd819d04960144136856b0bae222c2ab9397001a06b4670820680a31c1491786750e1a5492022c4310d8a294200cc05900a200640ec81070dde015c022846323fe0ce40cb8b9b0405014600c8131008b076402281e680331c2c01d9277020e129409240098012016c99580188053185c18e86a10dc61a7c244867900bd002600481ff00a200a202fd37b0f4a0a9c0798286805300a402dc00903fd00a6014805908c601ac09f405186720062026c00f06c900260fe800901e200ec09f921700a20d2c09c4009829607141af802900b207f402d813900ea0024191833f028219fc17193670f3a1cf43c0861724660a945e392b303ae0a0409784d522ca039417c804c80131a5400481710c1e188c02f40098012185c031400983fa1a541af800905c600c402e8fe280eb07f409f82dd1616200202dc335023607f200cc1fd0282016c03a801900ee2b44565802900b24abc512925105ea0484554407780b601d400c81410052016401d8ac90e360d1c55184bb01a60a0c50f823726ae0cac9ba830a803300a402c84a500322b2a03ac05b00d600a402c801901e101ae035805100e9016e0a080770052016409f805b0dde0bec99688d5027101de0a084a502e21bb40148059255e494417a8c270a3a285c0df8b9a80eb016c568405180a205c403581fe80a3014425d8a23242e2702028c4bb00a201d437b93ff05e2200425d87a12a0a04e2028c14b00a205c403580cf03fe039425d8401027101ae02d80f1097601ac03ac1bd133d01ae01480590e3626e40a581c7025e1bcc08f8bcb01821824266851480b701ac230805b0a12015c2c387a280b7082402d80750efe147a03ac02900b2015c996820905ea147435e851280d705c403a806b03fa07fc1788a4d11fe11a40eb8051099a13440c480e480d701ac0fe802900b24cb417a84b3025d01d6035802900b201d499681fd05ea1844116812e80eb07fc113807501c21ba203ac1ff06664fe2035c13900d605c2031c66b00bf001c001405b89be134428f80ef0a6100a6105802880a310cc0f54041878a018a014c02900b2052c02d81fc8053010402c805100be0d1c1a2807500520b9c0fe40298082001402c802d01720bdc917821100f2492c014407582e203c409c806b8efe) (ReplayFast.packedGroup 5 0x2c63d92510166023c044801726e2128c0cc819b033a028c07e80530bf23d640108093059e006400d80730862023200dc3bf07e2020409d8d1700dd006600c804907a500661f8808102763baa00bc003001e12d4004400f800a082c001800918f6006400788e7042600c416b80f6801f0024001800d98f601c2002c003001231ec002800d11520dc41b98d1d03361b340d682cb24424e5a006c003001231ec02c800d0c450016001800f00b20014018400f8012000c63d8059001a01c2002c2c503d1000e0048003000a00b417d80bf001e088c0f080170152188a00bd1b9005a0bec00b86ff0d66216c2534017805a0bec038400f801e00b2002c0030012001417d80172372002c0f0801b25f6061c311822b00ea1bfc8d980f30bf2066c5a884a68037008c032401780120014007c2fb068e0422002c0030012003c8dc8059000a084407080e5013a03d417b80330c1643b2007c00300120d1c02c8211013a0bdc08440038012000c000800f01a646e40a6807d002e088c0f081df003a46cc02b819903360674ac2801b01e100760048003001e05340844017829a000402c8303042201a415d807b02121bfc06285210ba608746da400f800600241a3800f05f60422007c06d0211000e004800305ea0bec000822303c2077c075800f00760d1c8d980170332066c0ce807500373d64010812b094d003e001800905f6088c005800100c2188c0118e4900ca36cc7768eb7049630541ab8eca800701840048001001647047d0801b001e01641e982110cd603d400192b900663b8430b83ed285a092c7d4401b8012006c1a386ff00b20c0c069888104220aec160807b0f1e00ca00dc00b23823e8400080610c46000ca43821101ea00cc770824b2572185ca168043004d005e37f83471ebe56144658032801f0bec17b804a8013001c0048017001e007c036801d002a006c05b80bb01ae00c426680dd03f218ec25280b905ba02ac3fc87f701f61cf43c087dd2326208421a814706460cfc014816701bd006e004801f00da007400a80770049005e004801f00da007400a801b0002222c0f0800b005612ec099807f23ea056400b80550a76028401883d3034a04d40a2402b8012007c036801d000201740528025849e00c200fc01d0012007c007800b0aae3464a0b862710ee022c3318edd004a077c12780150036002405e90b707c60352012c03500b1007e030801d0002007c76e401d801219ac004802500da088c005800105f20b4400d84a50006007405b80bb01f2030405c8ec3099a30ec8be81ed031e52b200ec0090036009403682f90446128c252800b0056007412586711166)) (q (ReplayFast.packedGroup 2 0x32402d8297154e0c0a001c00125e200041188002800b01b40204003800201e403380408003001c0048003265a000400180150006002463d800f1016003c002800303c2002c0048c7b24a2006400b870526e206640ce801302de00c40bf86270bf2319400d8f748033000c002824b00120ce400781df03c2) (q (ReplayFast.packedGroup 1 0x1e40004003800e00140008003005e0032002c001005e011c01f80038002000c2ce80048007000c00082310aa6492411c827300820934128802d0022) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33903 : (runProg 6 (evenMask 217) (s33903,get4 s33903 0) p33903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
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
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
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
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h42 h56 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7519 u88 88),(R u1 Z3 1)⟩,⟨(R Z964 u81 81),(R (R Z5055 u56 56) u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1972 102),(R Z6121 u10 10),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2955 113),Z6819,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4132,(R Z7650 u118 118),(R u65 Z221 65)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u42 Z2142 42),(R Z6352 u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3140 63),Z6968,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4704,Z7807,(R u65 Z441 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5706 u56 56),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7106 u10 10),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,Z4877,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5998,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6692,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3566,(R Z7317 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3823,(R Z7538 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z991 u18 18),(R Z5099 u56 56),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2016,(R Z6155 u10 10),Z2016,Z2016⟩,⟨(R Z3013 u90 90),(R Z6837 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4244 u56 56),Z7677,(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1301 26),Z5432,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2274 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3203,Z7013,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4748 u56 56) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z5823,Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6571,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7124 u10 10),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R Z4910 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),Z6028,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2700,Z6720,Z2700,Z2700⟩,⟨Z3619,Z7380,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R (R Z7564 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),Z5179,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z2059 102),Z6250,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3061 127),Z6880,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4464,Z7715,(R u79 Z334 79)⟩,⟨Z1376,(R Z5485 u56 56),Z1376,Z1376⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z7061 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4771,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),Z5856,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6604,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3439,(R (R Z7143 u10 10) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z764 15),(R Z4964 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1856 100),Z6062,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6742 u10 10),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3665,Z7437,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4040 u56 56),(R Z7616 u118 118),(R Z164 u36 36)⟩,⟨Z1167,Z5220,Z1167,Z1167⟩,⟨(R u42 Z2087 42),Z6304,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3108,Z6925,Z3108,Z3108⟩⟩,⟨⟨Z372,Z4552,Z7751,Z372⟩,⟨(R u26 Z1405 26),Z5630,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u42 Z2367 42),(R Z6488 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),(R (R Z7085 u10 10) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4811,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1617,Z5955,Z1617,Z1617⟩,⟨(R u49 Z2610 49),Z6640,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R Z7167 u10 10),Z3510,Z3510⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5009 u56 56) u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1900 102),Z6091,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2906 u118 118),(R Z6793 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3716,(R Z7500 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z7523 u88 88),(R u1 Z8 1)⟩,⟨(R Z969 u81 81),Z5061,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6126 u10 10),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2965,Z6823,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4160,Z7657,(R u65 Z232 65)⟩,⟨Z1273,Z5299,Z1273,Z1273⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u44 44),(R Z6360 u88 88),(R (R u42 (R Z2162 u10 10) 42) u44 44),(R (R u42 (R Z2162 u10 10) 42) u44 44)⟩,⟨(R u127 Z3154 127),Z6975,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4716,Z7829,(R u65 Z452 65)⟩,⟨Z1452,Z5730,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7110 u10 10),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4891 u56 56),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6004,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,(R Z6702 u118 118),Z2682,Z2682⟩,⟨Z3575,Z7332,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z7546 u88 88),(R u1 Z42 1)⟩,⟨Z1004,Z5126,Z1004,Z1004⟩,⟨Z2025,(R Z6160 u10 10),Z2025,Z2025⟩,⟨(R (R Z3017 u90 90) u106 106),Z6844,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z287 86),Z4328,(R Z7685 u118 118),(R u86 Z287 86)⟩,⟨(R u26 (R (R Z1314 u10 10) u18 18) 26),Z5442,(R u26 (R (R Z1314 u10 10) u18 18) 26),(R u26 (R (R Z1314 u10 10) u18 18) 26)⟩,⟨Z2295,(R Z6399 u88 88),Z2295,Z2295⟩,⟨Z3215,(R Z7020 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z555 79),Z4753,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z5827,Z1504,Z1504⟩,⟨(R u49 Z2520 49),Z6587,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3357,(R Z7128 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R Z4922 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6038,Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6727,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7396,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7577,(R u65 Z118 65)⟩,⟨(R Z1075 u81 81),(R Z5187 u56 56),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2065,Z6260,Z2065,Z2065⟩,⟨Z3086,(R (R Z6887 u10 10) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4492,Z7727,(R u79 Z343 79)⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨Z2345,Z6447,Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z7067 u10 10),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4779,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,(R Z5861 u56 56),Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6618,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z7149 u10 10),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z768 15),(R Z4987 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z6067,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2823 63),(R Z6747 u10 10),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3684,Z7471,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4056 u76 76),(R Z7632 u118 118),(R u100 Z174 100)⟩,⟨(R Z1176 u88 88),(R Z5244 u56 56),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2102,Z6314,Z2102,Z2102⟩,⟨Z3112,(R Z6946 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R Z400 u88 88),(R Z4637 u56 56),Z7758,(R Z400 u88 88)⟩,⟨(R u26 Z1409 26),(R Z5644 u56 56),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2378,Z6504,Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R (R Z7089 u10 10) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z697 u10 10),Z4836,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1629,Z5966,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6646 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7171 u10 10),Z3524,Z3524⟩⟩,⟨⟨Z935,(R Z5032 u76 76),Z935,Z935⟩,⟨Z1923,(R Z6096 u118 118),Z1923,Z1923⟩,⟨(R Z2910 u88 88),(R Z6797 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3724,(R Z7504 u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R Z7528 u88 88),(R u65 Z21 65)⟩,⟨Z977,(R Z5070 u56 56),Z977,Z977⟩,⟨Z1989,(R Z6132 u10 10),Z1989,Z1989⟩,⟨(R u26 Z2978 26),Z6828,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4180 u56 56),Z7664,(R u65 Z239 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5305,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2212 u44 44),(R Z6368 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z6981,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4732,Z7837,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1471,Z5743,Z1471,Z1471⟩,⟨(R Z2476 u44 44),Z6560,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3318,(R Z7115 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z4898 u56 56),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6018,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2687 100),Z6708,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3591,Z7342,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7551 u88 88),(R u65 Z66 65)⟩,⟨(R u82 Z1011 82),Z5136,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2030,(R Z6166 u10 10),Z2030,Z2030⟩,⟨(R u63 Z3025 63),Z6856,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4368,Z7694,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1350,(R Z5451 u56 56),Z1350,Z1350⟩,⟨Z2317,Z6406,Z2317,Z2317⟩,⟨(R Z3224 u118 118),(R Z7034 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4760,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u26 Z1512 26),(R Z5832 u56 56),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2527 113),Z6592,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7133 u10 10),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z4933 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1848 100),(R Z6046 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),(R Z6733 u10 10),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7403 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,Z7587,(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5192,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u102 Z2070 102),Z6282,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3096 u44 44),(R Z6894 u10 10),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,Z4508,(R Z7732 u118 118),Z353⟩,⟨Z1394,Z5508,Z1394,Z1394⟩,⟨Z2351,Z6454,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7072 u10 10),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4783,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5866 u56 56),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6623 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R Z7154 u10 10),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z792 79),(R Z4998 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6072,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2840 127),Z6770,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3694,(R Z7489 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4092 u76 76),Z7639,(R u100 Z186 100)⟩,⟨Z1187,Z5254,Z1187,Z1187⟩,⟨Z2125,Z6336,Z2125,Z2125⟩,⟨(R u108 Z3116 108),(R Z6950 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z404 u88 88),Z4676,(R Z7768 u118 118),(R Z404 u88 88)⟩,⟨Z1413,(R Z5651 u56 56),Z1413,Z1413⟩,⟨(R u102 Z2388 102),Z6522,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3268 63),(R (R Z7094 u10 10) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,Z4847,Z709,Z709⟩,⟨(R Z1653 u88 88),Z5978,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6659,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3545,Z7300,Z3545,Z3545⟩⟩,⟨⟨Z941,(R Z5043 u76 76),Z941,Z941⟩,⟨(R u102 Z1955 102),(R Z6106 u10 10),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),(R Z6802 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3746,(R (R Z7510 u88 88) u118 118),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7532 u88 88),(R u65 Z27 65)⟩,⟨Z987,Z5090,Z987,Z987⟩,⟨Z2004,(R Z6140 u10 10),Z2004,Z2004⟩,⟨(R u42 (R u26 Z2985 26) 42),Z6832,(R u42 (R u26 Z2985 26) 42),(R u42 (R u26 Z2985 26) 42)⟩⟩,⟨⟨Z258,Z4212,Z7670,Z258⟩,⟨(R Z1287 u81 81),(R Z5310 u56 56),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2219 108),(R Z6375 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3195,Z6994,Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4738 u76 76),(R Z7852 u118 118),Z512⟩,⟨Z1494,Z5748,Z1494,Z1494⟩,⟨(R u108 Z2491 108),Z6566,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3324,(R Z7119 u10 10),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z4902 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z6023 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2691,Z6715,Z2691,Z2691⟩,⟨Z3614,Z7355,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3876,(R Z7556 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1046 u22 22),(R Z5145 u56 56),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6242,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3050 127),Z6868,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4448,Z7705,(R u15 Z309 15)⟩,⟨Z1366,Z5460,Z1366,Z1366⟩,⟨Z2327,Z6422,Z2327,Z2327⟩,⟨(R Z3228 u118 118),(R Z7056 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4765 u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u86 Z1528 86),(R Z5836 u56 56),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2532 113),Z6599,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R Z7137 u10 10),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z760 15),(R Z4953 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6054,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2750 u118 118),(R Z6737 u10 10),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3649,(R Z7410 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z4020,Z7604,Z152⟩,⟨Z1135,Z5214,Z1135,Z1135⟩,⟨(R u100 Z2075 100),Z6292,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3101,(R (R Z6899 u10 10) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z364,Z4536,Z7740,Z364⟩,⟨(R u26 Z1398 26),(R Z5605 u56 56),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R Z7081 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z679,Z4807,Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5872 u56 56),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6628,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3500,(R Z7159 u10 10),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z6080,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6779 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3707,(R Z7493 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4112 u56 56) u76 76),Z7645,(R u1 Z199 1)⟩,⟨(R Z1203 u22 22),Z5262,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2133 u106 106),(R Z6344 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6956 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4689,Z7781,(R u1 Z426 1)⟩,⟨Z1429,Z5662,Z1429,Z1429⟩,⟨(R Z2397 u106 106),Z6534,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3291 127),(R Z7100 u10 10),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,Z4855,Z715,Z715⟩,⟨(R Z1657 u88 88),Z5986,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2669 u56 56),(R Z6667 u118 118),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3551,(R Z7311 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z951,(R (R Z5051 u56 56) u76 76),Z951,Z951⟩,⟨(R u102 Z1963 102),(R (R Z6114 u10 10) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2946 113),Z6807,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3760,(R Z7514 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R (R Z7520 u88 88) u118 118),(R u1 Z4 1)⟩,⟨(R Z965 u81 81),(R Z5056 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6122 u10 10),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2956 113),Z6820,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4140,Z7651,(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),Z5267,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2144 42),(R Z6354 u88 88),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3151 127),(R Z6969 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4705,Z7814,(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5707,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6540,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7107 u10 10),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z721,Z4878,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6000,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R Z6695 u118 118),Z2678,Z2678⟩,⟨Z3569,(R (R Z7318 u88 88) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7543 u88 88),Z35⟩,⟨(R u82 Z998 82),Z5100,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2019,(R Z6156 u10 10),Z2019,Z2019⟩,⟨(R (R Z3014 u90 90) u106 106),Z6838,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z275,Z4245,Z7682,Z275⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5439,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6395 u88 88) u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3209,Z7016,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),(R Z4749 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z5824,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6574,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z7125 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R Z4917 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R Z6030 u10 10),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2701 49),Z6721,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3620,(R Z7381 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R Z7565 u88 88),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z5183,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z2060 102),Z6252,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3062 127),Z6882,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4468,(R Z7716 u118 118),(R u79 Z335 79)⟩,⟨Z1381,(R Z5496 u56 56),Z1381,Z1381⟩,⟨Z2342,(R Z6442 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7062 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4772,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R Z5857 u56 56),Z1536,Z1536⟩,⟨Z2541,Z6607,Z2541,Z2541⟩,⟨Z3451,(R Z7144 u10 10),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z765 15),(R Z4965 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1857 100),Z6063,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6744 u10 10),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,Z7443,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4044,Z7617,(R Z165 u36 36)⟩,⟨Z1168,Z5221,Z1168,Z1168⟩,⟨(R u42 Z2089 42),Z6308,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u108 Z3109 108),Z6929,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z373,Z4628,(R Z7752 u118 118),Z373⟩,⟨(R u26 Z1406 26),Z5639,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2372 u38 38),Z6490,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3260 127),(R (R Z7086 u10 10) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4812,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1620,Z5956,Z1620,Z1620⟩,⟨(R u113 Z2621 113),Z6642,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R (R Z7168 u10 10) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5010 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1901 102),Z6092,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6794 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3718,(R Z7501 u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7524 u88 88),(R u1 Z18 1)⟩,⟨Z970,Z5062,Z970,Z970⟩,⟨Z1977,(R Z6128 u10 10),Z1977,Z1977⟩,⟨(R u42 Z2968 42),Z6825,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4168,Z7659,(R u65 Z233 65)⟩,⟨Z1274,(R Z5300 u56 56),Z1274,Z1274⟩,⟨Z2189,(R Z6362 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6978,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,Z4720,(R Z7830 u118 118),Z455⟩,⟨Z1468,Z5738,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6556,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7111 u10 10),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4894,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6703 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3578,Z7333,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7548 u88 88),(R u65 Z62 65)⟩,⟨Z1005,Z5127,Z1005,Z1005⟩,⟨Z2027,(R (R Z6162 u10 10) u118 118),Z2027,Z2027⟩,⟨Z3018,Z6845,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z288 102),Z4352,Z7686,(R u102 Z288 102)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨Z2300,(R Z6400 u88 88),Z2300,Z2300⟩,⟨Z3216,Z7021,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z556 79),Z4755,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),Z5828,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7129 u10 10),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R Z4924 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1845 100),Z6040,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2712 49),Z6728,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3637,(R Z7399 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3970,Z7578,(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5189,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6262,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3089,(R Z6889 u10 10),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z344 79),Z4496,Z7729,(R u79 Z344 79)⟩,⟨Z1390,Z5505,Z1390,Z1390⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R (R Z7068 u10 10) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4780,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),(R Z5863 u56 56),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2546 49),Z6619,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7150 u10 10) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4988 u56 56) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6068,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3689,(R Z7472 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4072 u76 76),Z7633,(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),Z5245,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,Z6318,Z2109,Z2109⟩,⟨(R u108 Z3113 108),(R Z6947 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z401,(R Z4640 u56 56),Z7763,Z401⟩,⟨(R u26 Z1410 26),(R Z5647 u56 56),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2382 102),Z6506,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R (R Z7091 u10 10) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z703,Z4837,Z703,Z703⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨(R u113 Z2633 113),(R Z6647 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R (R Z7172 u10 10) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z938,(R (R Z5033 u56 56) u76 76),Z938,Z938⟩,⟨(R u102 Z1951 102),Z6098,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6798 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3733,(R Z7505 u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7529 u88 88) u118 118),(R u65 Z23 65)⟩,⟨Z978,Z5071,Z978,Z978⟩,⟨Z1990,(R Z6135 u10 10),Z1990,Z1990⟩,⟨(R u42 Z2979 42),Z6829,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z244,Z4184,Z7666,Z244⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5307 u56 56),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2214 u44 44),(R Z6370 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z6985,Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4733 u76 76),(R Z7840 u118 118),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1478,(R Z5744 u56 56),Z1478,Z1478⟩,⟨(R Z2477 u44 44),(R Z6562 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,(R (R Z7116 u10 10) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z734 15),Z4899,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6019,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2688,(R Z6711 u118 118),Z2688,Z2688⟩,⟨Z3593,Z7346,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3868,(R Z7553 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1012 82),Z5137,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2039,(R Z6168 u10 10),Z2039,Z2039⟩,⟨(R u63 Z3037 63),Z6865,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4424,Z7696,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1362,Z5452,Z1362,Z1362⟩,⟨Z2318,Z6408,Z2318,Z2318⟩,⟨(R Z3225 u118 118),Z7035,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4762,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u26 Z1513 26),Z5833,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2528 113),(R Z6594 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7134 u10 10),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4934 u56 56) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6048 u88 88),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2743 113),(R (R Z6734 u10 10) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7404 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z4000,Z7590,Z139⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5209,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u102 Z2071 102),(R Z6286 u118 118),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3097 u44 44),(R Z6895 u10 10),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z356,Z4512,Z7733,Z356⟩,⟨(R u26 Z1395 26),(R Z5595 u56 56),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2352,Z6458,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z7075 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4800,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5867 u56 56),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6624 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3465,(R Z7155 u10 10),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4999 u56 56) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1867 100),Z6074,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2841 127),Z6773,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3696,(R Z7490 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4100 u76 76),Z7640,(R Z188 u76 76)⟩,⟨Z1188,(R Z5255 u56 56),Z1188,Z1188⟩,⟨Z2128,Z6338,Z2128,Z2128⟩,⟨(R u108 Z3117 108),(R Z6951 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z405 u88 88),Z4680,Z7769,(R Z405 u88 88)⟩,⟨Z1414,Z5657,Z1414,Z1414⟩,⟨(R u102 Z2389 102),Z6524,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3270 63),(R Z7095 u10 10),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4848,Z710,Z710⟩,⟨(R Z1654 u88 88),Z5980,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2645,Z6660,Z2645,Z2645⟩,⟨Z3546,(R Z7308 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z948,(R Z5047 u76 76),Z948,Z948⟩,⟨(R u102 Z1957 102),(R Z6108 u10 10),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),(R Z6803 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3756,(R Z7511 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7535 u88 88),(R u65 Z28 65)⟩,⟨Z988,Z5091,Z988,Z988⟩,⟨Z2007,(R Z6143 u10 10),Z2007,Z2007⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4236,(R Z7671 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1289 26),(R Z5311 u56 56),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2231,(R Z6386 u88 88),Z2231,Z2231⟩,⟨Z3196,Z7002,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z513 15),(R Z4739 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1495,Z5749,Z1495,Z1495⟩,⟨(R u108 Z2492 108),Z6567,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3325,(R Z7120 u10 10),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),Z4903,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z6024 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2692 100),Z6716,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3615,Z7359,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7561 u88 88),Z88⟩,⟨(R Z1048 u22 22),Z5147,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6244,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3051 127),Z6870,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4452,Z7709,(R u15 Z320 15)⟩,⟨Z1369,(R Z5461 u56 56),Z1369,Z1369⟩,⟨Z2328,Z6423,Z2328,Z2328⟩,⟨(R Z3229 u118 118),(R Z7057 u10 10),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z618,Z4766,Z618,Z618⟩,⟨Z1529,Z5853,Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R Z7138 u10 10),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z761 15),(R Z4954 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6056,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6738 u10 10),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3651,Z7422,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z158,Z4028,Z7608,Z158⟩,⟨Z1136,Z5216,Z1136,Z1136⟩,⟨Z2083,(R Z6294 u88 88),Z2083,Z2083⟩,⟨(R u108 Z3105 108),(R Z6900 u10 10),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z365,Z4540,Z7741,Z365⟩,⟨Z1400,Z5606,Z1400,Z1400⟩,⟨(R u42 Z2360 42),Z6480,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3256 127),(R (R Z7082 u10 10) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z685,Z4808,Z685,Z685⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5878,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6631,Z2594,Z2594⟩,⟨Z3501,(R Z7160 u10 10),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5006 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z6087,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6781,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3708,(R Z7494 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4116 u76 76),Z7646,(R u1 Z200 1)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5263,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2134 u106 106),Z6347,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3126 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4692,Z7800,(R u65 Z434 65)⟩,⟨Z1438,(R Z5702 u56 56),Z1438,Z1438⟩,⟨Z2401,Z6535,Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z7101 u10 10),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z716,(R Z4856 u56 56),Z716,Z716⟩,⟨Z1659,Z5990,Z1659,Z1659⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6668 u118 118),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3553,(R Z7312 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z952,(R Z5052 u76 76),Z952,Z952⟩,⟨(R u102 Z1965 102),(R (R Z6116 u10 10) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2947 113),Z6811,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3761,(R Z7515 u88 88),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R Z7521 u88 88),(R u1 Z6 1)⟩,⟨(R Z966 u81 81),Z5058,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6123 u10 10),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2958 113),Z6821,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,Z7653,(R u65 Z226 65)⟩,⟨(R u26 Z1238 26),(R Z5289 u56 56),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u42 Z2153 42),(R Z6356 u88 88),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3152 127),Z6970,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4708,Z7822,(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5726,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6543,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7108 u10 10),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z722,(R Z4880 u56 56),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6002,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2679 100),(R Z6696 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3572,(R Z7319 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7544 u88 88) u118 118),(R u1 Z36 1)⟩,⟨(R u82 Z999 82),Z5101,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2022,(R Z6158 u10 10),Z2022,Z2022⟩,⟨(R (R Z3015 u90 90) u106 106),Z6841,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z281 86),Z4247,(R Z7683 u118 118),(R u86 Z281 86)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z5440 u56 56),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6396 u88 88) u118 118),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3210,Z7018,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),(R Z4750 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1501 26),(R Z5825 u56 56),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),Z6575,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R (R Z7126 u10 10) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4918 u56 56) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R Z6031 u10 10),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2705 49),Z6722,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3632,Z7382,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R (R Z7566 u88 88) u118 118),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z5184 u56 56),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u100 Z2062 100),Z6254,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3063 127),(R Z6885 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4472,Z7717,(R u79 Z340 79)⟩,⟨Z1387,(R Z5500 u56 56),Z1387,Z1387⟩,⟨Z2343,(R Z6444 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7065 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4773,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),Z5858,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2542 49),Z6608,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7145 u10 10),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),(R Z4980 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6064,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6745 u10 10),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3670,Z7444,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4048,Z7629,(R Z166 u36 36)⟩,⟨Z1171,Z5236,Z1171,Z1171⟩,⟨Z2095,Z6310,Z2095,Z2095⟩,⟨Z3110,Z6939,Z3110,Z3110⟩⟩,⟨⟨Z377,Z4632,Z7753,Z377⟩,⟨(R u26 Z1407 26),(R Z5640 u56 56),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2376 102),Z6492,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3261 127),(R (R Z7087 u10 10) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,Z4827,Z695,Z695⟩,⟨Z1621,(R Z5958 u10 10),Z1621,Z1621⟩,⟨(R u113 Z2622 113),Z6643,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,(R Z7169 u10 10),Z3519,Z3519⟩⟩,⟨⟨Z917,(R Z5011 u76 76),Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z6094 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6795 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3719,(R Z7502 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7525 u88 88),(R u65 Z19 65)⟩,⟨Z975,Z5067,Z975,Z975⟩,⟨Z1978,(R Z6130 u10 10),Z1978,Z1978⟩,⟨(R u42 (R u26 Z2975 26) 42),Z6826,(R u42 (R u26 Z2975 26) 42),(R u42 (R u26 Z2975 26) 42)⟩⟩,⟨⟨(R u65 Z237 65),Z4172,Z7661,(R u65 Z237 65)⟩,⟨Z1277,Z5302,Z1277,Z1277⟩,⟨Z2203,(R Z6363 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3163 127),Z6979,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4724 u56 56),Z7831,(R (R Z506 u76 76) u90 90)⟩,⟨Z1469,Z5739,Z1469,Z1469⟩,⟨Z2454,Z6558,Z2454,Z2454⟩,⟨Z3316,(R Z7112 u10 10),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z730 15),(R Z4895 u56 56),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z6015,Z1712,Z1712⟩,⟨Z2684,(R Z6704 u118 118),Z2684,Z2684⟩,⟨Z3579,Z7336,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7549 u88 88),(R u65 Z63 65)⟩,⟨Z1006,Z5134,Z1006,Z1006⟩,⟨Z2028,(R (R Z6163 u10 10) u118 118),Z2028,Z2028⟩,⟨(R u63 Z3023 63),Z6847,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4356,(R Z7687 u118 118),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1343,Z5449,Z1343,Z1343⟩,⟨Z2312,Z6402,Z2312,Z2312⟩,⟨Z3219,Z7026,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z557 79),Z4756,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R Z5829 u56 56),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z7130 u10 10),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),(R Z4925 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6042,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2719 49),(R Z6729 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R Z7400 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u76 76),Z7581,(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5190 u56 56),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6278,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R Z3094 u44 44),(R Z6890 u10 10),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4500,(R Z7730 u118 118),(R u79 Z346 79)⟩,⟨Z1392,(R Z5506 u56 56),Z1392,Z1392⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R Z7070 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4781 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1549 u90 90),Z5864,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),Z6620,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7151 u10 10),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),(R Z4989 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6070,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2834 127),Z6768,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3690,Z7473,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4076 u76 76),Z7636,(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),Z5246,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,Z6322,Z2121,Z2121⟩,⟨(R u108 Z3114 108),(R Z6948 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z402 u88 88),Z4644,(R Z7766 u118 118),(R Z402 u88 88)⟩,⟨Z1411,Z5648,Z1411,Z1411⟩,⟨(R u102 Z2383 102),Z6507,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R (R Z7092 u10 10) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z4838,Z704,Z704⟩,⟨Z1631,(R Z5974 u88 88),Z1631,Z1631⟩,⟨(R u113 Z2634 113),(R Z6648 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z7295,Z3536,Z3536⟩⟩,⟨⟨Z939,(R Z5034 u76 76),Z939,Z939⟩,⟨(R u102 Z1952 102),Z6099,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2912,(R Z6799 u88 88),Z2912,Z2912⟩,⟨Z3735,(R Z7508 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R Z7530 u88 88),(R u65 Z24 65)⟩,⟨Z979,Z5072,Z979,Z979⟩,⟨Z2001,(R Z6136 u10 10),Z2001,Z2001⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6830,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨Z247,Z4188,Z7667,Z247⟩,⟨(R (R Z1285 u81 81) u90 90),Z5308,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2217 108),(R Z6372 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3177,Z6989,Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4734 u76 76),Z7841,(R (R Z510 u90 90) u106 106)⟩,⟨Z1482,Z5746,Z1482,Z1482⟩,⟨Z2478,(R Z6563 u118 118),Z2478,Z2478⟩,⟨Z3320,(R Z7117 u10 10),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4900,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u100 Z2689 100),(R Z6712 u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3595,Z7350,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3874,(R Z7554 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1021 u88 88),Z5140,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6234,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3045 127),Z6866,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4428,Z7698,Z300⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨Z2319,Z6410,Z2319,Z2319⟩,⟨Z3226,(R Z7036 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4763,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1516,Z5834,Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6595 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7135 u10 10) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4935 u76 76),Z758,Z758⟩,⟨(R u100 Z1850 100),Z6050,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2744 113),(R Z6735 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,(R Z7408 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z7596,Z141⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨(R u102 Z2072 102),(R Z6288 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3099,(R Z6897 u10 10),Z3099,Z3099⟩⟩,⟨⟨Z359,Z4524,Z7734,Z359⟩,⟨(R u26 Z1396 26),Z5600,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u42 Z2354 42),Z6464,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3253 127),(R Z7079 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,Z4801,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5869 u56 56),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6626,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R (R Z7156 u10 10) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z794 79),(R Z5000 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z6075,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6777 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R Z7491 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,(R Z4104 u76 76),(R Z7641 u118 118),Z194⟩,⟨Z1190,Z5256,Z1190,Z1190⟩,⟨(R Z2130 u106 106),Z6340,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3119,(R Z6952 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z406,(R Z4684 u56 56),Z7779,Z406⟩,⟨Z1425,Z5659,Z1425,Z1425⟩,⟨Z2390,(R Z6528 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3271 63),(R Z7096 u10 10),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,Z4851,Z712,Z712⟩,⟨Z1655,Z5982,Z1655,Z1655⟩,⟨Z2647,Z6663,Z2647,Z2647⟩,⟨Z3547,(R Z7309 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z949,(R Z5049 u76 76),Z949,Z949⟩,⟨(R u102 Z1959 102),(R Z6110 u10 10),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2940 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3758,(R Z7512 u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7536 u88 88),(R u65 Z30 65)⟩,⟨Z989,Z5096,Z989,Z989⟩,⟨Z2009,(R Z6144 u10 10),Z2009,Z2009⟩,⟨Z3002,Z6835,Z3002,Z3002⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4241 u56 56),Z7672,(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),Z5312,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2241,(R Z6388 u88 88),Z2241,Z2241⟩,⟨Z3197,Z7006,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z517 15),(R Z4740 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1496,(R Z5750 u56 56),Z1496,Z1496⟩,⟨Z2504,Z6568,Z2504,Z2504⟩,⟨Z3326,(R Z7121 u10 10),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R Z4904 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z6026,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2693 100),(R Z6717 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3616,Z7363,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R (R Z7562 u88 88) u118 118),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),(R Z5169 u56 56),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6246,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3056 127),Z6871,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4456,Z7711,(R u79 Z328 79)⟩,⟨Z1371,Z5462,Z1371,Z1371⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7058 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,(R Z5854 u56 56),Z1530,Z1530⟩,⟨(R u113 Z2535 113),Z6602,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z7139 u10 10),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z762 15),(R Z4955 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1854 100),Z6059,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6740 u10 10),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3661,Z7424,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z162,Z4032,Z7611,Z162⟩,⟨Z1153,Z5218,Z1153,Z1153⟩,⟨(R u42 Z2084 42),Z6298,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3106,(R Z6918 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z366,(R Z4544 u56 56),Z7744,Z366⟩,⟨Z1401,Z5607,Z1401,Z1401⟩,⟨(R u42 Z2361 42),Z6484,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3257 127),(R (R Z7083 u10 10) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4809,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5883 u10 10),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6638,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R (R Z7161 u10 10) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z6088,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),Z6782,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,(R Z7498 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4120 u76 76),Z7648,(R u1 Z201 1)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5264,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2135,Z6348,Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z6958 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4696,Z7802,(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5704,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6536,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7104 u10 10),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z718,Z4857,Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5991,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u36 36),Z6672,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3563,(R Z7313 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z960,(R Z5053 u76 76),Z960,Z960⟩,⟨(R u102 Z1968 102),(R Z6118 u10 10),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),Z6817,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3762,(R Z7516 u88 88),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3769,(R Z7522 u88 88),(R u1 Z7 1)⟩,⟨(R Z967 u81 81),Z5060,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6124 u10 10),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2961,Z6822,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4148,Z7656,(R u65 Z227 65)⟩,⟨Z1261,Z5290,Z1261,Z1261⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u44 44),(R Z6358 u88 88),(R (R u42 (R Z2159 u10 10) 42) u44 44),(R (R u42 (R Z2159 u10 10) 42) u44 44)⟩,⟨(R u127 Z3153 127),Z6972,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4712 u56 56),(R Z7828 u118 118),(R u65 Z450 65)⟩,⟨Z1447,(R Z5729 u56 56),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6546,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7109 u10 10),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z723,Z4882,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6003,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2681 100),Z6700,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3574,Z7331,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R Z7545 u88 88),(R u1 Z39 1)⟩,⟨(R u82 Z1000 82),(R Z5124 u56 56),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2024,(R Z6159 u10 10),Z2024,Z2024⟩,⟨(R (R Z3016 u90 90) u106 106),Z6842,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4320,Z7684,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 (R (R Z1313 u10 10) u18 18) 26),Z5441,(R u26 (R (R Z1313 u10 10) u18 18) 26),(R u26 (R (R Z1313 u10 10) u18 18) 26)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z6398 u88 88),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3213,Z7019,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z551 79),Z4751,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z5826,Z1503,Z1503⟩,⟨(R u49 Z2519 49),Z6579,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3353,(R Z7127 u10 10),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z749 79),(R Z4919 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R Z6032 u10 10),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),Z6724,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,Z7385,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7571,(R u65 Z117 65)⟩,⟨Z1063,Z5186,Z1063,Z1063⟩,⟨Z2064,Z6256,Z2064,Z2064⟩,⟨Z3071,(R Z6886 u10 10),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4484,Z7720,(R u79 Z341 79)⟩,⟨Z1388,(R Z5503 u56 56),Z1388,Z1388⟩,⟨Z2344,Z6445,Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R (R Z7066 u10 10) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4778,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),Z5859,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2543 49),Z6615,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z7146 u10 10),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z767 15),(R Z4983 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6066,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2806,(R (R Z6746 u10 10) u118 118),Z2806,Z2806⟩,⟨Z3680,Z7446,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4052 u76 76),Z7631,(R Z167 u36 36)⟩,⟨Z1174,Z5243,Z1174,Z1174⟩,⟨Z2096,Z6312,Z2096,Z2096⟩,⟨(R u108 Z3111 108),Z6943,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z378,Z4636,Z7756,Z378⟩,⟨(R u26 Z1408 26),Z5643,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2377,Z6494,Z2377,Z2377⟩,⟨(R u127 Z3262 127),(R (R Z7088 u10 10) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4835 u56 56),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1627,(R Z5960 u10 10),Z1627,Z1627⟩,⟨(R u113 Z2624 113),Z6644,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R (R Z7170 u10 10) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z922,(R Z5030 u76 76),Z922,Z922⟩,⟨(R u102 Z1906 102),(R Z6095 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6796 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3722,(R Z7503 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7527 u88 88),(R u65 Z20 65)⟩,⟨Z976,Z5069,Z976,Z976⟩,⟨Z1980,(R Z6131 u10 10),Z1980,Z1980⟩,⟨(R u42 Z2977 42),(R Z6827 u118 118),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z238 65),Z4176,Z7663,(R u65 Z238 65)⟩,⟨Z1280,(R Z5304 u56 56),Z1280,Z1280⟩,⟨Z2204,(R Z6366 u88 88),Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z6980 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4728 u56 56),(R Z7832 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1470,(R Z5740 u56 56),Z1470,Z1470⟩,⟨(R Z2475 u44 44),Z6559,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,(R Z7114 u10 10),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4897,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6016,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),Z6707,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3589,(R Z7341 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3864,(R (R Z7550 u88 88) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1010 82),(R Z5135 u56 56),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2029,(R (R Z6164 u10 10) u118 118),Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6849,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4360 u56 56),Z7690,(R u86 Z290 86)⟩,⟨Z1349,Z5450,Z1349,Z1349⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,⟨Z3222,Z7031,Z3222,Z3222⟩⟩,⟨⟨(R Z586 u10 10),Z4757,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1510,Z5831,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,(R Z7131 u10 10),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),(R Z4926 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1847 100),Z6044,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2738 113),(R Z6732 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7401 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,Z7585,(R u65 Z128 65)⟩,⟨(R u86 Z1110 86),(R Z5191 u56 56),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6280,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z3095 u44 44),(R Z6891 u10 10),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z349,(R Z4504 u56 56),Z7731,Z349⟩,⟨Z1393,(R Z5507 u56 56),Z1393,Z1393⟩,⟨(R u42 Z2349 42),Z6452,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3250 127),(R Z7071 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4782,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5865,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6622 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,(R Z7152 u10 10),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z788 79),(R Z4991 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1863 100),Z6071,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2837 127),Z6769,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3691,Z7485,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4080 u76 76),Z7637,(R u100 Z183 100)⟩,⟨(R Z1180 u88 88),Z5247,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z6328,Z2122,Z2122⟩,⟨Z3115,(R Z6949 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z403 u88 88),Z4648,Z7767,(R Z403 u88 88)⟩,⟨Z1412,(R Z5650 u56 56),Z1412,Z1412⟩,⟨Z2384,Z6520,Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R (R (R Z7093 u10 10) u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,(R Z4846 u56 56),Z706,Z706⟩,⟨Z1644,(R Z5976 u88 88),Z1644,Z1644⟩,⟨(R u113 Z2635 113),Z6651,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7297,Z3542,Z3542⟩⟩,⟨⟨Z940,(R Z5042 u76 76),Z940,Z940⟩,⟨(R u102 Z1954 102),Z6100,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2920 49),(R Z6800 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R Z7509 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R Z7531 u88 88),(R u65 Z25 65)⟩,⟨Z980,Z5089,Z980,Z980⟩,⟨Z2002,(R Z6139 u10 10),Z2002,Z2002⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6831,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨Z249,Z4204,Z7669,Z249⟩,⟨(R (R Z1286 u81 81) u90 90),Z5309,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 Z2218 108),(R Z6374 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3194,Z6991,Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4736 u76 76),Z7850,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1490,(R Z5747 u56 56),Z1490,Z1490⟩,⟨(R Z2479 u44 44),(R Z6564 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3321,(R Z7118 u10 10),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z741 15),(R Z4901 u56 56),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R Z6022 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2690 100),(R Z6713 u10 10),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3613,Z7352,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R (R Z7555 u88 88) u118 118),(R u65 Z70 65)⟩,⟨Z1023,Z5144,Z1023,Z1023⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6238 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),(R Z6867 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4440,Z7704,(R u15 Z308 15)⟩,⟨Z1364,Z5458,Z1364,Z1364⟩,⟨Z2326,Z6412,Z2326,Z2326⟩,⟨(R Z3227 u118 118),(R (R Z7054 u10 10) u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z590 u44 44),Z4764,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1519 26),(R Z5835 u56 56),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),(R Z6596 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7136 u10 10),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),(R Z4936 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1851 100),Z6052,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2745 113),(R Z6736 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,(R (R Z7409 u88 88) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z4008,Z7601,Z146⟩,⟨Z1130,Z5211,Z1130,Z1130⟩,⟨(R u100 Z2073 100),Z6290,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u108 Z3100 108),(R Z6898 u10 10),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z363,Z4532,(R Z7739 u118 118),Z363⟩,⟨(R u26 Z1397 26),Z5604,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u42 Z2355 42),Z6467,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3254 127),(R (R Z7080 u10 10) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,Z4802,Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5870 u56 56),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6627,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3498,(R Z7157 u10 10),Z3498,Z3498⟩⟩,⟨⟨(R Z810 u76 76),(R Z5001 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1892 u38 38),Z6079,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R Z7492 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4108 u76 76),Z7642,(R u1 Z195 1)⟩,⟨Z1199,Z5257,Z1199,Z1199⟩,⟨(R Z2131 u106 106),(R Z6342 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3124,(R Z6955 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z424 1),Z4688,(R Z7780 u118 118),(R u1 Z424 1)⟩,⟨Z1427,(R Z5660 u56 56),Z1427,Z1427⟩,⟨(R u102 Z2394 102),Z6532,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3274 63),(R Z7097 u10 10),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z714,Z4853,Z714,Z714⟩,⟨(R Z1656 u88 88),Z5984,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6664,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3550,(R Z7310 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z950,(R Z5050 u76 76),Z950,Z950⟩,⟨(R u102 Z1961 102),(R Z6112 u10 10),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2943 113),(R Z6805 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3759,(R Z7513 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R (R Z7537 u88 88) u118 118),(R u65 Z32 65)⟩,⟨Z990,Z5098,Z990,Z990⟩,⟨Z2015,(R Z6148 u10 10),Z2015,Z2015⟩,⟨(R Z3012 u106 106),Z6836,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4243 u56 56),Z7674,(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1295 26),Z5431,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6390 u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3200,Z7009,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R Z4747 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5751 u56 56),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6570,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7122 u10 10),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),(R Z4906 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),Z6027,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2695,Z6719,Z2695,Z2695⟩,⟨Z3618,(R Z7368 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7563 u88 88),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),Z5178,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2058 102),Z6248,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4460 u56 56),Z7714,(R u79 Z331 79)⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨Z2330,Z6438,Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R Z7060 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4769,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),Z5855,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),Z6603,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z7142 u10 10),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4963 u56 56) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6060,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6741 u10 10),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3663,Z7431,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4036,Z7615,(R Z163 u36 36)⟩,⟨Z1154,(R Z5219 u56 56),Z1154,Z1154⟩,⟨(R u42 Z2086 42),Z6302,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u108 Z3107 108),Z6920,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z369,Z4548,Z7747,Z369⟩,⟨Z1404,Z5628,Z1404,Z1404⟩,⟨Z2364,(R Z6486 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R (R Z7084 u10 10) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4810 u56 56),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6639,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7162 u10 10),Z3506,Z3506⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5008 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1899 102),Z6090,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6786,Z2855,Z2855⟩,⟨Z3715,(R (R Z7499 u88 88) u118 118),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4124,Z7649,(R u1 Z213 1)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5265 u56 56),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R u42 Z2141 42),(R Z6350 u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3128 63),Z6964,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4700 u56 56),Z7804,(R u65 Z440 65)⟩,⟨(R Z1442 u90 90),(R Z5705 u56 56),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6538,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z7105 u10 10) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,Z4858,Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6691,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3564,(R Z7314 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z961,(R (R Z5054 u56 56) u76 76),Z961,Z961⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6120 u10 10),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2953 113),Z6818,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3763,(R Z7518 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33903 ok33903)
