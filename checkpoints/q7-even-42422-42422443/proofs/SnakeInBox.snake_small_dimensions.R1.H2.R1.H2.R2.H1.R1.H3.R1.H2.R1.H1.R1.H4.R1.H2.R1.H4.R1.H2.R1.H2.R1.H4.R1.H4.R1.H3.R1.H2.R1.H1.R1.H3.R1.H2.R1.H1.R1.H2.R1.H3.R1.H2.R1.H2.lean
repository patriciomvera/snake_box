import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s24210 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135030264486920288) (lf 155653) (lf 155653)) (node (lf 11068532859376786292748) (lf 1004413777510744084) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 138003542139035) (lf 111057922768944) (lf 138003542139035) (lf 138003542139035)) (lf 1056863)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (node (lf 16845856923) (lf 945870277333106768) (lf 16845856923) (lf 16845856923)) (node (lf 1925349) (lf 9003056054142271029322) (lf 1925349) (lf 1925349)) (lf 3522871)) (node (node (lf 1261025489527685140) (lf 136350985551916) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 6241738821) (lf 1098959680723877908) (lf 6241738821) (lf 6241738821)) (lf 7181262891) (lf 3408249)) (node (node (lf 24741763391493) (lf 119860995244116) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410819158163) (lf 1098968476817391652) (lf 120410819158163) (lf 120410819158163)) (lf 139104933028069) (lf 878304193596047406))) (node (node (node (lf 1597587) (lf 9297942723055982067736) (lf 1597587) (lf 1597587)) (node (lf 96218677297294) (lf 1044957720237375526) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725718605909) (lf 936857579513495620) (lf 68725718605909) (lf 68725718605909)) (lf 8657969249)) (node (node (lf 1204243) (lf 9150359772062875484200) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 738667307924226060) (lf 1597507) (lf 1597507)) (lf 7315726437) (lf 3490125)) (node (node (lf 14698373275) (lf 8855392013067104190508) (lf 14698373275) (lf 14698373275)) (node (lf 12249124504285802479628) (lf 8117513229723985657876) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 7584211023) (lf 3441023)) (node (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327672045637) (lf 891803992932794406) (lf 64327672045637) (lf 64327672045637)) (lf 9150697582724241866934) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 8265069170114444247064) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 114355585286212) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890977949) (lf 990907372917112900) (lf 123709890977949) (lf 123709890977949)) (lf 3490073)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 909804095509397516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7047274535) (lf 3473751)) (node (node (lf 10537312397) (lf 113261375242286) (lf 10537312397) (lf 10537312397)) (node (lf 131405532684431) (lf 7305676355290286866468) (lf 131405532684431) (lf 131405532684431)) (lf 62129722499121) (lf 13087506460)) (node (node (lf 3288670247) (lf 9298167932724164952142) (lf 3288670247) (lf 3288670247)) (node (lf 14430134471) (lf 909820588183814186) (lf 14430134471) (lf 14430134471)) (lf 8389615731) (lf 963877534855512118))) (node (node (node (lf 13624254603) (lf 92369446043676) (lf 13624254603) (lf 13624254603)) (node (lf 2039991) (lf 1004418178912763974) (lf 2039991) (lf 2039991)) (node (lf 778327) (lf 9002947965552190685254) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 1237015) (lf 9298239969427482083368) (lf 1237015) (lf 1237015)) (node (lf 1477237857751449668) (lf 1044912086612508684) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 8121098345) (lf 3162467)) (node (node (lf 1826971) (lf 136351656640566) (lf 1826971) (lf 1826971)) (node (lf 132506252353743) (lf 990882084149559332) (lf 132506252353743) (lf 132506252353743)) (lf 16577896691) (lf 963877533915988008)) (node (node (lf 6862972516324592599178) (lf 76972189843468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16711950489) (lf 97863783039024) (lf 16711950489) (lf 16711950489)) (lf 2072701) (lf 1008922877850550356)))) (node (node (node (node (lf 1138821) (lf 9297861658262689251352) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 122605479493652) (lf 11611234445) (lf 11611234445)) (node (lf 138003407790235) (lf 114356457701424) (lf 138003407790235) (lf 138003407790235)) (lf 974943)) (node (node (lf 1433743) (lf 8043708243428550230044) (lf 1433743) (lf 1433743)) (node (lf 1532077) (lf 1098992666073096272) (lf 1532077) (lf 1532077)) (node (lf 1925351) (lf 9003056057440805912656) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1269787) (lf 7896026213243641315372) (lf 1269787) (lf 1269787)) (node (lf 6241738765) (lf 945837291111743508) (lf 6241738765) (lf 6241738765)) (lf 16846250155) (lf 3187075)) (node (node (lf 10773348921001831055364) (lf 138552693194836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206034056162730178) (lf 936839987327270950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1135043461982863588) (lf 1080971124630487086))) (node (node (node (lf 172037) (lf 116558433779736) (lf 172037) (lf 172037)) (node (lf 26941189365801) (lf 93465736896554) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057749) (lf 108858899480644) (lf 68725987057749) (lf 68725987057749)) (lf 3260675)) (node (node (lf 3422773267) (lf 8264925063722461151272) (lf 3422773267) (lf 3422773267)) (node (lf 680003) (lf 8560027917512914272268) (lf 680003) (lf 680003)) (lf 7852630117) (lf 3457359)) (node (node (lf 51129237020685) (lf 8855401020266358947884) (lf 51129237020685) (lf 51129237020685)) (node (lf 43435743043599) (lf 9003001981259928535060) (lf 43435743043599) (lf 43435743043599)) (lf 16175194343) (lf 878297595049787416)) (node (node (lf 100616656707719) (lf 8265069186607118663734) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832804051) (lf 9002947947960004640806) (lf 14832804051) (lf 14832804051)) (lf 1693419988264583272) (lf 16107044899))) (node (node (node (lf 13355901063) (lf 8855401009271242670104) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 122610311200836) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103322218709) (lf 120953527566404) (lf 139103322218709) (lf 139103322218709)) (lf 3440925)) (node (node (lf 10182981044251920580612) (lf 9297978760649094119464) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 963883583311200390) (lf 76973062258700) (lf 963883583311200390) (lf 963883583311200390)) (lf 15638257863) (lf 3391835)) (node (node (lf 990878240020267148) (lf 123156980039726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8781650092566125265038) (lf 765702103854563364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 111225344864161882050265136) (lf 963877533110681628)) (node (node (lf 7046832169) (lf 8855419056655101018196) (lf 7046832169) (lf 7046832169)) (node (lf 14430036119) (lf 93465736675370) (lf 14430036119) (lf 14430036119)) (lf 8255332411) (lf 927848738104918074))) (node (node (node (lf 13624369291) (lf 6420241642551826022428) (lf 13624369291) (lf 13624369291)) (node (lf 2039961) (lf 122608834936902) (lf 2039961) (lf 2039961)) (node (lf 1827031) (lf 9003056051943247773766) (lf 1827031) (lf 1827031)) (lf 3391789)) (node (node (lf 10268893331) (lf 8264925065921484406828) (lf 10268893331) (lf 10268893331)) (node (lf 99740291233317385788735498) (lf 8560027921910960783380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132506789404841) (lf 3244397)) (node (node (lf 2214830105) (lf 119859250413626) (lf 2214830105) (lf 2214830105)) (node (lf 131956429430990) (lf 7453376408669798318116) (lf 131956429430990) (lf 131956429430990)) (lf 16577880275) (lf 11543273516)) (node (node (lf 8633913991695749628042) (lf 909804096918732812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136353804877976) (lf 115454224400432) (lf 136353804877976) (lf 136353804877976)) (lf 14020102025499227619436) (lf 1008923977362178134)))) (node (node (node (node (lf 1138823) (lf 9297915701458217795608) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 1004411579561197604) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029609626) (lf 1044956066809086000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 13892706439) (lf 6420241649148895789096) (lf 13892706439) (lf 13892706439)) (node (lf 16980074653) (lf 122610311331932) (lf 16980074653) (lf 16980074653)) (node (lf 1990891) (lf 1044956067077619804) (lf 1990891) (lf 1990891)) (lf 3375433)) (node (node (lf 6107144219) (lf 9297978762848117375020) (lf 6107144219) (lf 6107144219)) (node (lf 5436383245) (lf 1098959680724041748) (lf 5436383245) (lf 5436383245)) (lf 8389533805) (lf 3416479)) (node (node (lf 125905424130181) (lf 136353804124246) (lf 125905424130181) (lf 125905424130181)) (node (lf 8929206034056095482002) (lf 909818389160558630) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023543) (lf 13087752250))) (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227842879528) (lf 7248273456) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725987057693) (lf 990902974870536260) (lf 68725987057693) (lf 68725987057693)) (lf 3293449)) (node (node (lf 12013707411) (lf 102265856147496) (lf 12013707411) (lf 12013707411)) (node (lf 696389) (lf 765688905688498188) (lf 696389) (lf 696389)) (lf 7852564517) (lf 3195219)) (node (node (lf 10478164982626875817996) (lf 9298140892434703007788) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 114912858300615) (lf 747687701318516772) (lf 114912858300615) (lf 114912858300615)) (lf 16040943791) (lf 981891931351760920)) (node (node (lf 6715398561535624495238) (lf 8265096221399022469198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16443482325) (lf 9003056034351061729318) (lf 16443482325) (lf 16443482325)) (lf 16712130793) (lf 16643981347))) (node (node (node (lf 204805) (lf 9298140881439586730008) (lf 204805) (lf 204805)) (node (lf 12282388647) (lf 14966161476) (lf 12282388647) (lf 12282388647)) (node (lf 1135030266232520916) (lf 134148204101700) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3359007)) (node (node (lf 86321931657349) (lf 8855392010868080934952) (lf 86321931657349) (lf 86321931657349)) (node (lf 5436399685) (lf 7674755338759085572108) (lf 5436399685) (lf 5436399685)) (lf 16577781959) (lf 3318163)) (node (node (lf 778273) (lf 9298167915131978907694) (lf 778273) (lf 778273)) (node (lf 6510223439) (lf 936838887815643172) (lf 6510223439) (lf 6510223439)) (lf 132507192074449) (lf 11274616867)) (node (node (lf 15637749925) (lf 8265123247394833252438) (lf 15637749925) (lf 15637749925)) (node (lf 16711868629) (lf 8117477213021594533930) (lf 16711868629) (lf 16711868629)) (lf 16980599019) (lf 1135014320964337722))) (node (node (node (lf 3020136461) (lf 95667980976156) (lf 3020136461) (lf 3020136461)) (node (lf 11584834533905444192282) (lf 945866978798223434) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12986944728738600452128) (lf 9002947967751213940810) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178801)) (node (node (lf 14429642899) (lf 100067101294636) (lf 14429642899) (lf 14429642899)) (node (lf 981897982089117834) (lf 7748380189865518874644) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905372803241) (lf 3441009)) (node (node (lf 319523) (lf 116562057658446) (lf 319523) (lf 319523)) (node (lf 102157552558725185994768402) (lf 8117477209723059650596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16309182643) (lf 1008900885470511148)) (node (node (lf 59926672416811) (lf 1044957718492545036) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133398278219) (lf 134148203774000) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245789) (lf 1008926176385433690)))) (node (node (node (node (lf 1204363) (lf 9150359763266782461976) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 90167202013220) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510321755) (lf 134148204101680) (lf 6510321755) (lf 6510321755)) (lf 8658067569)) (node (node (lf 13959807116) (lf 7822194198753371848744) (lf 13959807116) (lf 13959807116)) (node (lf 138550948757660) (lf 134148204101727) (lf 138550948757660) (lf 138550948757660)) (lf 1990819) (lf 3162443)) (node (node (lf 12550643867) (lf 8043708252224643252268) (lf 12550643867) (lf 12550643867)) (node (lf 6241689613) (lf 8560199058696801173524) (lf 6241689613) (lf 6241689613)) (lf 68726792429613) (lf 3539325)) (node (node (lf 1026913085091496068) (lf 138553095848026) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132995624981) (lf 1044926379994939430) (lf 51132995624981) (lf 51132995624981)) (lf 16712130775) (lf 14227767363))) (node (node (node (lf 11074117765) (lf 9297978751853001097240) (lf 11074117765) (lf 11074117765)) (node (lf 11289920815357025861650) (lf 108858027065412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369885) (lf 990906273405468740) (lf 8389369885) (lf 8389369885)) (lf 3326229)) (node (node (lf 12013756563) (lf 119858042454056) (lf 12013756563) (lf 12013756563)) (node (lf 5839118407) (lf 990868890009862156) (lf 5839118407) (lf 5839118407)) (lf 16443547813) (lf 3342675)) (node (node (lf 10537361557) (lf 9150666019036560490540) (lf 10537361557) (lf 10537361557)) (node (lf 114912858267791) (lf 8560036937906308562980) (lf 114912858267791) (lf 114912858267791)) (lf 8855513644349823500462) (lf 878297595318222876)) (node (node (lf 8486322024707295297670) (lf 9298122896727891165262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 990885382684278826) (lf 1761367) (lf 1761367)) (lf 16712114409) (lf 16912769148))) (node (node (node (lf 5033517067) (lf 9298239960631389061144) (lf 5033517067) (lf 5033517067)) (node (lf 16577388711) (lf 1004413780866187334) (lf 16577388711) (lf 16577388711)) (node (lf 1135030266232471708) (lf 909835983628353606) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3195173)) (node (node (lf 954848893111279762) (lf 9298122875837170237480) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 860231) (lf 909804097791148044) (lf 860231) (lf 860231)) (lf 7584161895) (lf 3473761)) (node (node (lf 778263) (lf 117659958689846) (lf 778263) (lf 778263)) (node (lf 794705) (lf 1098968476816900132) (lf 794705) (lf 794705)) (lf 1990771) (lf 819747502097350696)) (node (node (lf 90068884478223274941366282) (lf 8855446081551400173658) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711868569) (lf 9002947950159027896362) (lf 16711868569) (lf 16711868569)) (lf 16846250203) (lf 1008919579315667022))) (node (node (node (lf 10537246853) (lf 113260167282716) (lf 10537246853) (lf 10537246853)) (node (lf 12550824091) (lf 1044957722653294666) (lf 12550824091) (lf 12550824091)) (node (lf 15101305041) (lf 8560280153176907939914) (lf 15101305041) (lf 15101305041)) (lf 3326259)) (node (node (lf 7896026202252887867526) (lf 117659287601196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5436432453) (lf 945837291111579668) (lf 5436432453) (lf 5436432453)) (lf 1117024664621465768) (lf 3178869)) (node (node (lf 1368227) (lf 131955220676686) (lf 1368227) (lf 1368227)) (node (lf 120410953392339) (lf 936838889694953508) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867093) (lf 11678277678)) (node (node (lf 26941055082509) (lf 122605479165972) (lf 26941055082509) (lf 26941055082509)) (node (lf 138003542139091) (lf 108858899480624) (lf 138003542139091) (lf 138003542139091)) (lf 139105000128732) (lf 1080987066810892384))))) (node (node (node (node (node (lf 155655) (lf 1117024662070427760) (lf 155655) (lf 155655)) (node (lf 11068532857727317475340) (lf 936830092729516052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 138003407855819) (lf 1098989367538040880) (lf 138003407855819) (lf 138003407855819)) (lf 1007735)) (node (node (lf 5301985295) (lf 136349911810076) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 990906273606893648) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1098989367538319434) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 10268893333) (lf 138550008840236) (lf 10268893333) (lf 10268893333)) (node (lf 7315480645) (lf 891794094777991188) (lf 7315480645) (lf 7315480645)) (lf 16040943819) (lf 3424633)) (node (node (lf 55528357437477) (lf 123159530176596) (lf 55528357437477) (lf 55528357437477)) (node (lf 133605361377491) (lf 765703199339659302) (lf 133605361377491) (lf 133605361377491)) (lf 136905641205973) (lf 927848737299611694))) (node (node (node (lf 7158066364012550996100) (lf 100065759117336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130853629149350) (lf 93464864260138) (lf 130853629149350) (lf 130853629149350)) (node (lf 8389369947) (lf 945864778902454340) (lf 8389369947) (lf 8389369947)) (lf 3162371)) (node (node (lf 1812111379) (lf 9297933724652820332584) (lf 1812111379) (lf 1812111379)) (node (lf 565315) (lf 738667309266403340) (lf 565315) (lf 565315)) (lf 7852597349) (lf 3359055)) (node (node (lf 8043618171440365453450) (lf 9150539918246993887276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12249124504285802430476) (lf 9002956945263654748180) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 7584210991) (lf 3473791)) (node (node (lf 88859811084653856798556166) (lf 138554572243056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 7674755353052736733222) (lf 51132995510293) (lf 51132995510293)) (lf 2039929) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 8855364980474223640600) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376418857106) (lf 115455096930372) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053766869) (lf 1044950569250865220) (lf 139103053766869) (lf 139103053766869)) (lf 3522841)) (node (node (lf 15944596496403) (lf 6863008542915004121128) (lf 15944596496403) (lf 15944596496403)) (node (lf 127008023109831) (lf 936825693676273676) (lf 127008023109831) (lf 127008023109831)) (lf 6912794663) (lf 3490135)) (node (node (lf 121506572181645) (lf 116559910174766) (lf 121506572181645) (lf 121506572181645)) (node (lf 8781650092566125297862) (lf 7674611236765148987428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129454063665) (lf 878301993364799516)) (node (node (lf 7046766631) (lf 8265105231896812109908) (lf 7046766631) (lf 7046766631)) (node (lf 16577650899) (lf 936842186350690346) (lf 16577650899) (lf 16577650899)) (lf 8389615723) (lf 981891933365026870))) (node (node (node (lf 11476787339) (lf 6715371533333206204444) (lf 11476787339) (lf 11476787339)) (node (lf 12282306713) (lf 990900776048754758) (lf 12282306713) (lf 12282306713)) (node (lf 778319) (lf 990900776921169990) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 3691192343) (lf 95669054717996) (lf 3691192343) (lf 3691192343)) (node (lf 1663051) (lf 1098955282677858316) (lf 1663051) (lf 1663051)) (lf 7584161833) (lf 3260771)) (node (node (lf 1237135) (lf 138550679928886) (lf 1237135) (lf 1237135)) (node (lf 15101206735) (lf 1044925280483311652) (lf 15101206735) (lf 15101206735)) (lf 16846332147) (lf 1080956280485314600)) (node (node (lf 8633913991695816810658) (lf 122604942295052) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 136354475983060) (lf 108856349327408) (lf 136354475983060) (lf 136354475983060)) (lf 70926889558109) (lf 1080980471888609364)))) (node (node (node (node (lf 1204357) (lf 6346436649659320827928) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 90166329376804) (lf 11611185293) (lf 11611185293)) (node (lf 9224371956933029675210) (lf 990907372917112880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138689183988937637950)) (node (node (lf 1695887) (lf 9298113862040845713436) (lf 1695887) (lf 1695887)) (node (lf 1532061) (lf 115455969452114) (lf 1532061) (lf 1532061)) (node (lf 1990887) (lf 1098992666073202768) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 1946378259) (lf 8264961094718503436332) (lf 1946378259) (lf 1946378259)) (node (lf 7315480589) (lf 990873288056537108) (lf 7315480589) (lf 7315480589)) (lf 15772246187) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 119861129461846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043744303020015894674) (lf 990883183661023270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1135043461982863572) (lf 12215148598))) (node (node (node (lf 303109) (lf 117657945423896) (lf 303109) (lf 303109)) (node (lf 62125695688749) (lf 6375899184) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332555767837) (lf 1098987168514752580) (lf 53332555767837) (lf 53332555767837)) (lf 3285391)) (node (node (lf 5570453523) (lf 9150368779262130241576) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 738667311950757900) (lf 1630403) (lf 1630403)) (lf 7315693637) (lf 3490127)) (node (node (lf 10477894764999764770828) (lf 9150548925446248644652) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 100949364644900102929465414) (lf 1044916484659019796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175194319) (lf 10939990040)) (node (node (lf 127004935774343) (lf 8265105215404137693238) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443416787) (lf 9002956955159259398182) (lf 16443416787) (lf 16443416787)) (lf 1693423836756623464) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 8265123213309972791320) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503578662) (lf 127550328922180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709890928797) (lf 1098999263142838340) (lf 123709890928797) (lf 123709890928797)) (lf 3473693)) (node (node (lf 10182981046450943836164) (lf 8265069178910537269288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1035941177349128326) (lf 1098955282677530636) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15638257831) (lf 3473755)) (node (node (lf 270363) (lf 131953073193006) (lf 270363) (lf 270363)) (node (lf 8781650092016033906830) (lf 9002776810074652622884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111225898279995991998988336) (lf 981891931620196380)) (node (node (lf 11342766245) (lf 8855446078252865290324) (lf 11342766245) (lf 11342766245)) (node (lf 16577650839) (lf 7453376411968333201450) (lf 16577650839) (lf 16577650839)) (lf 8255266875) (lf 963877535123947578))) (node (node (node (lf 13624500363) (lf 94568469331996) (lf 13624500363) (lf 13624500363)) (node (lf 136351657033880) (lf 1098987168514957382) (lf 136351657033880) (lf 136351657033880)) (node (lf 1827023) (lf 7748569370736682729546) (lf 1827023) (lf 1827023)) (lf 3457325)) (node (node (lf 10268893319) (lf 8855220876281263800364) (lf 10268893319) (lf 10268893319)) (node (lf 129207314800843) (lf 738671709997269012) (lf 129207314800843) (lf 129207314800843)) (lf 136905372803301) (lf 3285391)) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 7674737337554715590692) (lf 1728595) (lf 1728595)) (lf 16577880243) (lf 13087637548)) (node (node (lf 1417261) (lf 936825694683004940) (lf 1417261) (lf 1417261)) (node (lf 136354475983000) (lf 120952453627952) (lf 136354475983000) (lf 136354475983000)) (lf 14020102025499227619420) (lf 1080981571400237142)))) (node (node (node (node (lf 1204359) (lf 94568200896536) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 909817291058266148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956382669815962) (lf 120953527566384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958111)) (node (node (lf 13892968591) (lf 94569274638376) (lf 13892968591) (lf 13892968591)) (node (lf 1417373) (lf 1098999263142862940) (lf 1417373) (lf 1417373)) (node (lf 1925315) (lf 9003056064037875679324) (lf 1925315) (lf 1925315)) (lf 3408201)) (node (node (lf 6107389979) (lf 8264979109117012951084) (lf 6107389979) (lf 6107389979)) (node (lf 7315628113) (lf 8560181044298291658772) (lf 7315628113) (lf 7315628113)) (lf 68727060930605) (lf 3441021)) (node (node (lf 774711505958748292) (lf 123159932829786) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1744981) (lf 936839987327434790) (lf 1744981) (lf 1744981)) (lf 8121147479) (lf 13825761358))) (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862660497448) (lf 7248535600) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8389369941) (lf 1044946171204288580) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 14161191059) (lf 113260972589096) (lf 14161191059) (lf 14161191059)) (node (lf 6778691653) (lf 765688909715030028) (lf 6778691653) (lf 6778691653)) (lf 6778560549) (lf 3227987)) (node (node (lf 10478164980977407000588) (lf 8855446056262632734764) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 131405666967755) (lf 747687702660694052) (lf 131405666967755) (lf 131405666967755)) (lf 16040911055) (lf 1080971123154092056)) (node (node (lf 8486322024707362447522) (lf 8043744299713359953998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832803989) (lf 93463052156970) (lf 14832803989) (lf 14832803989)) (lf 16712130793) (lf 16644333688))) (node (node (node (lf 335897) (lf 8855446045267516456984) (lf 335897) (lf 335897)) (node (lf 12282388631) (lf 134148203995204) (lf 12282388631) (lf 12282388631)) (node (lf 1008927827197329564) (lf 7674755370644922777670) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490079)) (node (node (lf 117108525670533) (lf 9150539916047970631720) (lf 117108525670533) (lf 117108525670533)) (node (lf 7047012421) (lf 7748542315054057996300) (lf 7047012421) (lf 7047012421)) (lf 16577781927) (lf 3375457)) (node (node (lf 221207) (lf 102266795671606) (lf 221207) (lf 221207)) (node (lf 7583965263) (lf 990882084149395492) (lf 7583965263) (lf 7583965263)) (lf 16175186152) (lf 11275624488)) (node (node (lf 127554691580068) (lf 8855419057754612645974) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430150809) (lf 909820590465564714) (lf 14430150809) (lf 14430150809)) (lf 16980599003) (lf 954876383787122766))) (node (node (node (lf 9887652997285959254020) (lf 8264925057125391384604) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104751532957909018) (lf 990902975072010314) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695200) (lf 8117513259410799607882) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211569)) (node (node (lf 12282159239) (lf 102266124582956) (lf 12282159239) (lf 12282159239)) (node (lf 1053955576127045770) (lf 9002758786880050085908) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1117024664621465828) (lf 3457393)) (node (node (lf 352291) (lf 117661569302606) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 8560199067492894195748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9224480056519836713138) (lf 1008913530458210348)) (node (node (lf 24741897609229) (lf 76973062479884) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961242) (lf 936857579513495600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599029) (lf 1080983770423492698)))) (node (node (node (node (lf 1335435) (lf 9297933715856727310360) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 122606553235492) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057755) (lf 1044932977064706098) (lf 68725987057755) (lf 68725987057755)) (lf 8658067553)) (node (node (lf 13959807116) (lf 7895981175048344272936) (lf 13959807116) (lf 13959807116)) (node (lf 516155) (lf 666609715228344332) (lf 516155) (lf 516155)) (lf 1597603) (lf 3244363)) (node (node (lf 14698127515) (lf 8265069181109560524844) (lf 14698127515) (lf 14698127515)) (node (lf 7315431437) (lf 909808495837659156) (lf 7315431437) (lf 7315431437)) (lf 8389500973) (lf 3359103)) (node (node (lf 1026915284114751620) (lf 131956428636256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 64327135158341) (lf 91266713419814) (lf 64327135158341) (lf 64327135158341)) (lf 16577880279) (lf 14228676692))) (node (node (node (lf 11074183301) (lf 8264979098121896673304) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 122608834625604) (lf 133603213631667) (lf 133603213631667)) (node (lf 105181121531399715726983196) (lf 1044949469739221060) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3375385)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (node (lf 6912860231) (lf 1044912086343614476) (lf 6912860231) (lf 6912860231)) (lf 134155989721252) (lf 3359063)) (node (node (lf 121506572230805) (lf 9298276000423524368428) (lf 121506572230805) (lf 121506572230805)) (node (lf 131405532717255) (lf 747687705345048612) (lf 131405532717255) (lf 131405532717255)) (lf 1974385) (lf 10469269532)) (node (node (lf 1384489) (lf 8265123242996786741326) (lf 1384489) (lf 1384489)) (node (lf 12617996332616565440534) (lf 1044928579018031146) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2040053) (lf 16913031292))) (node (node (node (lf 9597722763) (lf 9298275989428408090648) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 936857580520210502) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 8117504250012521594950) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 954846693886673028) (lf 8855419032465845207080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 663621) (lf 9002920912068589207564) (lf 663621) (lf 663621)) (lf 8121032807) (lf 3490145)) (node (node (lf 86441664369572614215221262) (lf 119858981978166) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 925777) (lf 891802890871013412) (lf 925777) (lf 925777)) (lf 7852679251) (lf 927833893154439208)) (node (node (lf 90068884532266470469812234) (lf 9298240000213807661152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711950549) (lf 9003001993354556440618) (lf 16711950549) (lf 16711950549)) (lf 16846250171) (lf 1080977173353726030))) (node (node (node (lf 11610988677) (lf 116558702215196) (lf 11610988677) (lf 11610988677)) (node (lf 16845856947) (lf 111057922941002) (lf 16845856947) (lf 16845856947)) (node (lf 123709958095056) (lf 990902975944425546) (lf 123709958095056) (lf 123709958095056)) (lf 3359031)) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 6241787979) (lf 990873288056373268) (lf 6241787979) (lf 6241787979)) (lf 1117024664621449384) (lf 3277173)) (node (node (lf 1400995) (lf 136353267253326) (lf 1400995) (lf 1400995)) (node (lf 133605092925651) (lf 9002947946860493013028) (lf 133605092925651) (lf 133605092925651)) (lf 13724918087124272316500) (lf 11677491246)) (node (node (lf 59926672416805) (lf 891794096455729172) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510733439131) (lf 936859778536783920) (lf 121510733439131) (lf 121510733439131)) (lf 1056891) (lf 1080987068958376032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85772107743256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786243596) (lf 1004417076045676564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410684874907) (lf 990906273405468720) (lf 120410684874907) (lf 120410684874907)) (lf 1007727)) (node (node (lf 1171595) (lf 138548935098396) (lf 1171595) (lf 1171595)) (node (lf 138001260044443) (lf 1044949469739343952) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 8560235120479169036368) (lf 1876163) (lf 1876163)) (lf 3391803)) (node (node (lf 1253527) (lf 7600878308063751618604) (lf 1253527) (lf 1253527)) (node (lf 5033730061) (lf 909808493555908628) (lf 5033730061) (lf 5033730061)) (lf 16040943787) (lf 3449251)) (node (node (lf 10773348923201055662114) (lf 131955623329876) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410953375891) (lf 765703200681836582) (lf 120410953375891) (lf 120410953375891)) (lf 139104664461525) (lf 963877534318641198))) (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (node (lf 130853629149326) (lf 122606955561002) (lf 130853629149326) (lf 130853629149326)) (node (lf 6241869853) (lf 990900775847247940) (lf 6241869853) (lf 6241869853)) (lf 3187075)) (node (node (lf 3422724115) (lf 95668786282536) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 7453223273088327909388) (lf 581699) (lf 581699)) (lf 7047258181) (lf 3408207)) (node (node (lf 1286173) (lf 9298113870836938735660) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 8560280123490093989908) (lf 1695823) (lf 1695823)) (lf 7449731119) (lf 3506559)) (node (node (lf 96218610196615) (lf 138555109113976) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045589) (lf 909818391442309158) (lf 64327672045589) (lf 64327672045589)) (lf 13872528070710259515496) (lf 15033172035))) (node (node (node (lf 13355835527) (lf 9150512885654113337368) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 122609640030276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733455517) (lf 1098993765584617540) (lf 121510733455517) (lf 121510733455517)) (lf 3375389)) (node (node (lf 46731190542357) (lf 7896026211044618059816) (lf 46731190542357) (lf 46731190542357)) (node (lf 118211393151111) (lf 990868890010025996) (lf 118211393151111) (lf 118211393151111)) (lf 16040927463) (lf 3539287)) (node (node (lf 14832345237) (lf 117659421818926) (lf 14832345237) (lf 14832345237)) (node (lf 8191291231262545068174) (lf 8117333094534983532580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111225898279995991999184976) (lf 878304192388087836)) (node (node (lf 3288670245) (lf 8855401042256591503444) (lf 3288670245) (lf 3288670245)) (node (lf 14430134423) (lf 990885382684442666) (lf 14430134423) (lf 14430134423)) (lf 8389615707) (lf 1008913531129298998))) (node (node (node (lf 13624270987) (lf 7822176177757792567324) (lf 13624270987) (lf 13624270987)) (node (lf 1384601) (lf 1044943972181205062) (lf 1384601) (lf 1384601)) (node (lf 1843423) (lf 9003002008747719229510) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 5838675991) (lf 6862972516317008347180) (lf 5838675991) (lf 5838675991)) (node (lf 6107553867) (lf 6272631656766815633428) (lf 6107553867) (lf 6107553867)) (lf 8121032745) (lf 3309923)) (node (node (lf 1826959) (lf 113262180548666) (lf 1826959) (lf 1826959)) (node (lf 16174948559) (lf 90167201792036) (lf 16174948559) (lf 16174948559)) (lf 16443662547) (lf 11543085091)) (node (node (lf 8633859947400709554314) (lf 891789698409218060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159665344664) (lf 111055641018416) (lf 123159665344664) (lf 123159665344664)) (lf 68727329366109) (lf 1135023667417153620)))) (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 122606552907812) (lf 95119165653132) (lf 95119165653132)) (node (lf 8191345281055680184474) (lf 1044950569250865200) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439)) (node (node (lf 11745222795) (lf 8855401011470265925660) (lf 11745222795) (lf 11745222795)) (node (lf 2072763) (lf 1044956066809110620) (lf 2072763) (lf 2072763)) (node (lf 1892547) (lf 990907373990936658) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 1946378251) (lf 8855256905078282829868) (lf 1946378251) (lf 1946378251)) (node (lf 6241787973) (lf 1044916484390289428) (lf 6241787973) (lf 6241787973)) (lf 1126030764498567338) (lf 3375485)) (node (node (lf 95119098552453) (lf 123159664394326) (lf 95119098552453) (lf 95119098552453)) (node (lf 8929188018558074372242) (lf 1044926379994775590) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1117027414004498644) (lf 13087719478))) (node (node (node (lf 565253) (lf 119856968712216) (lf 565253) (lf 565253)) (node (lf 62125695688745) (lf 14965833776) (lf 62125695688745) (lf 62125695688745)) (node (lf 8389402717) (lf 936859778536783940) (lf 8389402717) (lf 8389402717)) (lf 3293443)) (node (node (lf 10134659219) (lf 9297942731852075089960) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 9002749775282748817420) (lf 1663171) (lf 1663171)) (lf 7315693605) (lf 3539279)) (node (node (lf 85837127537679366701088780) (lf 9298122878036193493036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 100949364644900102929465358) (lf 9003056024455457079316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194287) (lf 13087473688)) (node (node (lf 100617059360903) (lf 7896161339924160348238) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916693) (lf 9003001991155533185062) (lf 14295916693) (lf 14295916693)) (lf 1693423836756607080) (lf 16107044931))) (node (node (node (lf 891803995751956615) (lf 8855419023669752184856) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11437512784544503578646) (lf 127558314950724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139103322218653) (lf 127550597431364) (lf 139103322218653) (lf 139103322218653)) (lf 3490077)) (node (node (lf 86321931657363) (lf 8855364989270316662824) (lf 86321931657363) (lf 86321931657363)) (node (lf 1035945575395639430) (lf 8560181039900245147660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047) (lf 3490139)) (node (node (lf 270359) (lf 136351119769646) (lf 270359) (lf 270359)) (node (lf 1712209) (lf 90164517273636) (lf 1712209) (lf 1712209)) (lf 111225898279995991730552880) (lf 1135014318951071772)) (node (node (lf 128104447402149) (lf 9298167936022699835476) (lf 128104447402149) (lf 128104447402149)) (node (lf 9076798001593970114710) (lf 8560181056392919564330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255135803) (lf 981891933633462330))) (node (node (node (lf 1155085) (lf 6715389547731715719196) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1099000917913403462) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8560226109981379395658) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 14429659287) (lf 9150368781461153497132) (lf 14429659287) (lf 14429659287)) (node (lf 120410416439435) (lf 747678905225494548) (lf 120410416439435) (lf 120410416439435)) (lf 132506789388457) (lf 3375473)) (node (node (lf 6509830169) (lf 131953878499386) (lf 6509830169) (lf 6509830169)) (node (lf 50033618231379) (lf 8560181053094384680996) (lf 50033618231379) (lf 50033618231379)) (lf 16846315731) (lf 878304193461829676)) (node (node (lf 26941055131685) (lf 990868890211549196) (lf 26941055131685) (lf 26941055131685)) (node (lf 136354475966616) (lf 127550328700976) (lf 136354475966616) (lf 136354475966616)) (lf 14020102025499227553884) (lf 1135024766928781398)))) (node (node (node (node (lf 1335431) (lf 6715389545532692463640) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 936838888822538276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810525) (lf 1098999263142838320) (lf 1810525) (lf 1810525)) (lf 137455464202462)) (node (node (lf 14026924173) (lf 6715389554328785485864) (lf 14026924173) (lf 14026924173)) (node (lf 2072749) (lf 127550597431391) (lf 2072749) (lf 2072749)) (node (lf 1925283) (lf 1098999263142969436) (lf 1925283) (lf 1925283)) (lf 3424585)) (node (node (lf 10537361555) (lf 9150422824656682041388) (lf 10537361555) (lf 10537361555)) (node (lf 7315529741) (lf 7748542319452104507412) (lf 7315529741) (lf 7315529741)) (lf 7584194605) (lf 3473789)) (node (node (lf 1026915284316102818) (lf 131956025983066) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 51132995625029) (lf 945847186716393510) (lf 51132995625029) (lf 51132995625029)) (lf 8121147447) (lf 13826023502))) (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (node (lf 1369155862660481064) (lf 97862910771250) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 6241820701) (lf 111057922768964) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (node (lf 5704818693) (lf 76970377740300) (lf 5704818693) (lf 5704818693)) (lf 16443580645) (lf 3277139)) (node (node (lf 10478164982626875768844) (lf 9150593961442522431532) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 114912858300559) (lf 7305658340891777351716) (lf 114912858300559) (lf 114912858300559)) (lf 16040911023) (lf 1116999920173121560)) (node (node (lf 8486285992611741450374) (lf 8265105228598277226574) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443416725) (lf 891806189405732906) (lf 16443416725) (lf 16443416725)) (lf 2040055) (lf 16643981379))) (node (node (node (lf 1188972293469028356) (lf 9150593950447406153752) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 16577388723) (lf 134155384815684) (lf 16577388723) (lf 16577388723)) (node (lf 1135030266232520860) (lf 8117477228414757322822) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522847)) (node (node (lf 702645114753925252) (lf 8265105207707556298792) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 581701) (lf 8117477196528920117260) (lf 581701) (lf 581701)) (lf 15503777959) (lf 3408225)) (node (node (lf 221199) (lf 113261912113206) (lf 221199) (lf 221199)) (node (lf 6510223439) (lf 1044925280483147812) (lf 6510223439) (lf 6510223439)) (lf 16175186128) (lf 11274838056)) (node (node (lf 1400875) (lf 8855446079352376918102) (lf 1400875) (lf 1400875)) (node (lf 16711950551) (lf 8560226092389193351210) (lf 16711950551) (lf 16711950551)) (lf 16846315739) (lf 963883583041880142))) (node (node (node (lf 10537246859) (lf 100066027552796) (lf 10537246859) (lf 10537246859)) (node (lf 11585104751532957843482) (lf 1004423676739420234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471084095471648) (lf 8560235117180634153034) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3244337)) (node (node (lf 14429642887) (lf 113261241024556) (lf 14429642887) (lf 14429642887)) (node (lf 1053962173196812426) (lf 765693307761541140) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9150666052579048063144) (lf 3482023)) (node (node (lf 417827) (lf 119860592590926) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 909817291930681380) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2007157) (lf 1080958479508570156)) (node (node (lf 59926403964965) (lf 122604942622732) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357895706) (lf 990900775847247920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599005) (lf 1135026965952036954)))) (node (node (node (node (lf 1597579) (lf 95667712540696) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 91265841004582) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332555816989) (lf 9003001997752602951730) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801)) (node (node (lf 1704078) (lf 8264916056523206393896) (lf 1704078) (lf 1704078)) (node (lf 516151) (lf 8559955859918876213260) (lf 516151) (lf 516151)) (lf 8929278100447367282850) (lf 3391821)) (node (node (lf 14698111123) (lf 9150512896649229615148) (lf 14698111123) (lf 14698111123)) (node (lf 7315628045) (lf 9002920916466635718676) (lf 7315628045) (lf 7315628045)) (lf 110016824881924623630630956) (lf 3383707)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 1098969576328691750) (lf 46734814781461) (lf 46734814781461)) (lf 16577781943) (lf 14362894422))) (node (node (node (lf 319495) (lf 7896134288639582126104) (lf 319495) (lf 319495)) (node (lf 837769598262853778) (lf 111057050353732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709890978005) (lf 114356457701444) (lf 123709890978005) (lf 123709890978005)) (lf 3408153)) (node (node (lf 14161436819) (lf 131952670539816) (lf 14161436819) (lf 14161436819)) (node (lf 5302181895) (lf 76973062094860) (lf 5302181895) (lf 5302181895)) (lf 1892455) (lf 3408215)) (node (node (lf 10537361549) (lf 100067235512366) (lf 10537361549) (lf 10537361549)) (node (lf 113813078204559) (lf 765702099828031524) (lf 113813078204559) (lf 113813078204559)) (lf 62129722695729) (lf 10940022812)) (node (node (lf 26940786663461) (lf 9150566958536455831630) (lf 26940786663461) (lf 26940786663461)) (node (lf 12618104422856248672278) (lf 93465736511530) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2040041) (lf 878304194132918326))) (node (node (node (lf 10403029131) (lf 6346436651858344083484) (lf 10403029131) (lf 10403029131)) (node (lf 1499305) (lf 1004417079401119814) (lf 1499305) (lf 1499305)) (node (lf 794719) (lf 8560226107782356140102) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 954848892909928580) (lf 9298140890235679752232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 860229) (lf 936825695555420172) (lf 860229) (lf 860229)) (lf 66528037642341) (lf 3514795)) (node (node (lf 1269911) (lf 123157516910646) (lf 1269911) (lf 1269911)) (node (lf 7584096337) (lf 909817289648930852) (lf 7584096337) (lf 7584096337)) (lf 7852679219) (lf 927848736896958504)) (node (node (lf 102816082665643) (lf 9298276037806919712880) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101239449) (lf 1044928579286925354) (lf 15101239449) (lf 15101239449)) (lf 16846119099) (lf 1135020368882270286))) (node (node (node (lf 11611119757) (lf 119857237147676) (lf 11611119757) (lf 11611119757)) (node (lf 12550758555) (lf 122609103372362) (lf 12550758555) (lf 12550758555)) (node (lf 106994141370981130044981282) (lf 9003002010946742485066) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 1677910037) (lf 123156845821996) (lf 1677910037) (lf 1677910037)) (node (lf 7315529803) (lf 1044916484390125588) (lf 7315529803) (lf 7315529803)) (lf 7315742795) (lf 3252619)) (node (node (lf 1466531) (lf 138552290541646) (lf 1466531) (lf 1466531)) (node (lf 118211795902611) (lf 990882085223497764) (lf 118211795902611) (lf 118211795902611)) (lf 13724936101522781798484) (lf 13087653934)) (node (node (lf 59926672416781) (lf 1004411578487455764) (lf 59926672416781) (lf 59926672416781)) (node (lf 138003542139083) (lf 990902974870536240) (lf 138003542139083) (lf 138003542139083)) (lf 1056887) (lf 1117015865977405536))))) (node (node (node (node (node (lf 1106053) (lf 9150287705672744402968) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 81371108990996) (lf 95119232770189) (lf 95119232770189)) (node (lf 138003407855771) (lf 1044949469739221040) (lf 138003407855771) (lf 138003407855771)) (lf 974959)) (node (node (lf 1171591) (lf 7896134290838605381660) (lf 1171591) (lf 1171591)) (node (lf 1126002723126591642) (lf 114356457824336) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 1044949470007853136) (lf 1876131) (lf 1876131)) (lf 3506491)) (node (node (lf 1253525) (lf 7822239236948668891180) (lf 1253525) (lf 1253525)) (node (lf 7315628107) (lf 936830091722784788) (lf 7315628107) (lf 7315628107)) (lf 16846250187) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 136353669906516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605092909203) (lf 91264028901414) (lf 133605092909203) (lf 133605092909203)) (lf 9298276040563618513108) (lf 1008913530592428078))) (node (node (node (lf 106501) (lf 113259898847256) (lf 106501) (lf 106501)) (node (lf 130853629116558) (lf 990885382885965866) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510321749) (lf 1044943972181000260) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 5570207763) (lf 6715398561528040243240) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 7674584201973245181964) (lf 614467) (lf 614467)) (lf 7047258149) (lf 3440975)) (node (node (lf 51129237069845) (lf 8265105209906579554348) (lf 51129237069845) (lf 51129237069845)) (node (lf 44535523139655) (lf 990873289130475540) (lf 44535523139655) (lf 44535523139655)) (lf 16175194347) (lf 3539327)) (node (node (lf 127005338443943) (lf 7600896327959819272246) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135043605) (lf 936839989206581286) (lf 64327135043605) (lf 64327135043605)) (lf 1693423836756623476) (lf 15033983072))) (node (node (node (lf 11208417415) (lf 9298086838244058185752) (lf 11208417415) (lf 11208417415)) (node (lf 30239992635415) (lf 120952655151172) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 1044956066809086020) (lf 139103053766813) (lf 139103053766813)) (lf 3391773)) (node (node (lf 10182728842672787832836) (lf 8264961092519480180776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1035945575865442498) (lf 1044912086343778316) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16577798375) (lf 3359067)) (node (node (lf 14832345229) (lf 119858445107246) (lf 14832345229) (lf 14832345229)) (node (lf 8781650092566125297806) (lf 8560054952304818077732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 111225898279995991999184944) (lf 927848736091652124)) (node (node (lf 7046766629) (lf 8265123246295321624660) (lf 7046766629) (lf 7046766629)) (node (lf 16577650887) (lf 1044928579018194986) (lf 16577650887) (lf 16577650887)) (lf 8389615675) (lf 1135014320695902262))) (node (node (node (lf 11476885643) (lf 8855193845887406506012) (lf 11476885643) (lf 11476885643)) (node (lf 2039977) (lf 108858899685446) (lf 2039977) (lf 2039977)) (node (lf 1827035) (lf 1044943972449714246) (lf 1827035) (lf 1827035)) (lf 3326251)) (node (node (lf 5838921751) (lf 7822203208151649861676) (lf 5838921751) (lf 5838921751)) (node (lf 58829979607051) (lf 738671705970737172) (lf 58829979607051) (lf 58829979607051)) (lf 136905372803303) (lf 3342691)) (node (node (lf 122056126677134) (lf 116560715481146) (lf 122056126677134) (lf 122056126677134)) (node (lf 16175079633) (lf 1098968476817063972) (lf 16175079633) (lf 16175079633)) (lf 16443662515) (lf 11544059948)) (node (node (lf 8633913990596238000266) (lf 1004411577950584844) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1117015867253227672) (lf 114354578554928) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792889672658419804) (lf 981902379597906006)))) (node (node (node (node (lf 1597573) (lf 8264898033328603856920) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 891802892548751396) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1098993765584617520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 11745222791) (lf 9298140883638609985564) (lf 11745222791) (lf 11745222791)) (node (lf 16980074669) (lf 120953527591004) (lf 16980074669) (lf 16980074669)) (node (lf 1892515) (lf 9003002015344788996178) (lf 1892515) (lf 1892515)) (lf 3211591)) (node (node (lf 3959660571) (lf 9150404810258172526636) (lf 3959660571) (lf 3959660571)) (node (lf 7315529797) (lf 81371108769812) (lf 7315529797) (lf 7315529797)) (lf 8389501035) (lf 3391869)) (node (node (lf 125905692598437) (lf 131955757547606) (lf 125905692598437) (lf 125905692598437)) (node (lf 8929206032956583854226) (lf 891803990382641190) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1135043461982748884) (lf 12483584058))) (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (node (lf 62125695672361) (lf 122608834625584) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510321693) (lf 945866977925742660) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 8560036924712169029644) (lf 1728707) (lf 1728707)) (lf 7852564549) (lf 3162451)) (node (node (lf 10478164982626875818004) (lf 8265123224305089069100) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 100949364644900102929432590) (lf 6272640672762163413028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943823) (lf 927848735823216664)) (node (node (lf 127005875364007) (lf 8043735292514105196622) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785941) (lf 1044926380263669798) (lf 121510330785941) (lf 121510330785941)) (lf 16712130805) (lf 16107724912))) (node (node (node (lf 335879) (lf 9150566928849641881624) (lf 335879) (lf 335879)) (node (lf 11437512784544503480342) (lf 7248535620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 139103053717661) (lf 1099005860212703300) (lf 139103053717661) (lf 139103053717661)) (lf 3522845)) (node (node (lf 117108525670547) (lf 9298086847040151207976) (lf 117108525670547) (lf 117108525670547)) (node (lf 8486466157489704943750) (lf 891789699281633292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911015) (lf 3244381)) (node (node (lf 270351) (lf 138550143057966) (lf 270351) (lf 270351)) (node (lf 663631) (lf 891802890870849572) (lf 663631) (lf 663631)) (lf 111225898279994892218925104) (lf 774711505823563816)) (node (node (lf 15637749927) (lf 9150666041026793046100) (lf 15637749927) (lf 15637749927)) (node (lf 15101255893) (lf 891806191956049962) (lf 15101255893) (lf 15101255893)) (lf 16980599027) (lf 1008913531397734458))) (node (node (node (lf 3020005387) (lf 9150359765465805717532) (lf 3020005387) (lf 3020005387)) (node (lf 67623924949035) (lf 936859779543466058) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695248) (lf 936859780415881290) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3506479)) (node (node (lf 12282159251) (lf 9297942734051098345516) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173398212802) (lf 747678906567671828) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 136904835899561) (lf 3408241)) (node (node (lf 303139) (lf 136351925076026) (lf 303139) (lf 303139)) (node (lf 102158438020456222141603906) (lf 891802893421166628) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315699) (lf 981891932693938220)) (node (node (lf 26941055131661) (lf 1004423672578670604) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 7248314416) (lf 1794139) (lf 1794139)) (lf 14020102025498824900700) (lf 1008926169741606947)))) (node (node (node (node (lf 1597575) (lf 8264916047727113371672) (lf 1597575) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 1004423674189283364) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555817045) (lf 127550597431344) (lf 53332555817045) (lf 53332555817045)) (lf 8658067577)) (node (node (lf 1163404) (lf 7600833269868454576168) (lf 1163404) (lf 1163404)) (node (lf 2072733) (lf 127558314983528) (lf 2072733) (lf 2072733)) (node (lf 1990851) (lf 1099005860212736104) (lf 1990851) (lf 1990851)) (lf 3490121)) (node (node (lf 10537361547) (lf 7822347323339725979692) (lf 10537361547) (lf 10537361547)) (node (lf 7315628101) (lf 8117477200926966628372) (lf 7315628101) (lf 7315628101)) (lf 8389501029) (lf 3506557)) (node (node (lf 8412490009117514285188) (lf 136354072559706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327672045651) (lf 990883183661187110) (lf 64327672045651) (lf 64327672045651)) (lf 7986667575) (lf 14227767331))) (node (node (node (lf 10000375941) (lf 8264961083723387158552) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 122607492431922) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 1098989367538040900) (lf 68725718556701) (lf 68725718556701)) (lf 3293461)) (node (node (lf 14161207443) (lf 117659019165736) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 909804095509233676) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3293523)) (node (node (lf 86322065875085) (lf 9298167914032467279916) (lf 86322065875085) (lf 86322065875085)) (node (lf 131405666967751) (lf 8117315080136474017828) (lf 131405666967751) (lf 131405666967751)) (lf 16040714415) (lf 1135014318682636312)) (node (node (lf 8486322021408760414342) (lf 9150548944137946316878) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1098999269653364884) (lf 936842186350526506) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114409) (lf 16644595832))) (node (node (node (lf 2885787659) (lf 9298167903037351002136) (lf 2885787659) (lf 2885787659)) (node (lf 12282290327) (lf 909835982755938374) (lf 12282290327) (lf 12282290327)) (node (lf 1135028616763703452) (lf 8560199086184591867974) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178789)) (node (node (lf 7822122132367603810436) (lf 8855401018067335692328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 663623) (lf 8560199054298754662412) (lf 663623) (lf 663623)) (lf 1908841) (lf 3440993)) (node (node (lf 188431) (lf 116560447045686) (lf 188431) (lf 188431)) (node (lf 7583965263) (lf 90167201628196) (lf 7583965263) (lf 7583965263)) (lf 16175136976) (lf 13087604776)) (node (node (lf 32438747504683) (lf 9298167937122211463254) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101255833) (lf 936842188229836842) (lf 15101255833) (lf 15101255833)) (lf 16846315707) (lf 981897981551394894))) (node (node (node (lf 11610988683) (lf 102265050841116) (lf 11610988683) (lf 11610988683)) (node (lf 12550824107) (lf 1044946171204460618) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450596896) (lf 9002956974950468698186) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162419)) (node (node (lf 14429905047) (lf 116559775957036) (lf 14429905047) (lf 14429905047)) (node (lf 8634058124478159274122) (lf 81368424251412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1117020816129425576) (lf 3506545)) (node (node (lf 1351843) (lf 123159127523406) (lf 1351843) (lf 1351843)) (node (lf 102158438020456222074355730) (lf 8560226089090658467876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727597867109) (lf 11677319203)) (node (node (lf 59926403964941) (lf 81370236354580) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 1044943972181000240) (lf 121510733439179) (lf 121510733439179)) (lf 16980549853) (lf 1080987063388209187)))) (node (node (node (node (lf 1335443) (lf 8264925054926368129048) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 122606687125542) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869909) (lf 909835981346619460) (lf 6241869909) (lf 6241869909)) (lf 8658034785)) (node (node (lf 1704076) (lf 8855211866882985787432) (lf 1704076) (lf 1704076)) (node (lf 516143) (lf 6272631652368769122316) (lf 516143) (lf 516143)) (lf 1876069) (lf 3457357)) (node (node (lf 14698111115) (lf 9298086849239174463532) (lf 14698111115) (lf 14698111115)) (node (lf 12249124504285802479684) (lf 8560226080294565445652) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 1957999) (lf 3408255)) (node (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158293) (lf 7453376409769309945894) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871) (lf 14631329882))) (node (node (node (lf 581639) (lf 8043708241229526974488) (lf 581639) (lf 581639)) (node (lf 1089973376620322978) (lf 122609103093828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103322218715) (lf 1098992666072973380) (lf 139103322218715) (lf 139103322218715)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 136350717116456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630151012359) (lf 891789696731480076) (lf 56630151012359) (lf 56630151012359)) (lf 7047274567) (lf 3424599)) (node (node (lf 121506572230797) (lf 102266258800686) (lf 121506572230797) (lf 121506572230797)) (node (lf 131405532717199) (lf 765702101170208804) (lf 131405532717199) (lf 131405532717199)) (lf 70926084186161) (lf 10469531676)) (node (node (lf 2751782949) (lf 8855446074954330406990) (lf 2751782949) (lf 2751782949)) (node (lf 12618104422856248573974) (lf 891806189405896746) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056315) (lf 927848737836482614))) (node (node (node (lf 11476770955) (lf 6420223628153316507676) (lf 11476770955) (lf 11476770955)) (node (lf 1499289) (lf 945864779774967878) (lf 1499289) (lf 1499289)) (node (lf 778331) (lf 936857581392625734) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 954848893111279748) (lf 8855446054063609479208) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 860241) (lf 990868891083964428) (lf 860241) (lf 860241)) (lf 8121032805) (lf 3539297)) (node (node (lf 1269903) (lf 131953610063926) (lf 1269903) (lf 1269903)) (node (lf 7584096337) (lf 936838887815807012) (lf 7584096337) (lf 7584096337)) (lf 7718199347) (lf 963862690173468712)) (node (node (lf 129204361732267) (lf 1004384090159480844) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711852185) (lf 1044932977064558640) (lf 16711852185) (lf 16711852185)) (lf 9298289549712696230074) (lf 981901280086278228))) (node (node (node (lf 774704907278172292) (lf 123155772080156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16845856939) (lf 1098989367538212938) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 1044946171472969802) (lf 1892581) (lf 1892581)) (lf 3506487)) (node (node (lf 2214797333) (lf 131952938975276) (lf 2214797333) (lf 2214797333)) (node (lf 5436432397) (lf 81371108605972) (lf 5436432397) (lf 5436432397)) (lf 7315742763) (lf 3375481)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 133605361361107) (lf 1044925280752042020) (lf 133605361361107) (lf 133605361361107)) (lf 139104664576213) (lf 878301994572759086)) (node (node (lf 59926403915789) (lf 909808494965243924) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 1044946171204288560) (lf 121510733373595) (lf 121510733373595)) (lf 1056879) (lf 1135030262339436640))))))
set_option maxRecDepth 524288 in
private def p24210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4433446e38e3a1b8a316c71d0c591b1e38e86c68d771c7435d46a38e3a1a8a341c71d0d0519ee38e867a8dd71bac37d46cf8dfa1b3a34dc6fd0d3519d637e86748ce71c2c33946e18e121b82311c7090c451abe38486ae8c171c8c305471f8e4e182a38dc71f0c151b9e392860a8dcb1c8430546e38e36182a23ec6e308f91b86370847c8cab1b9c23e46538dca11f20adc65302b5194632a815a8c5b19440ad40058c5a0012314c6290009188e311800484e30a6c1384273853609ca13ac29b04e90ef623083bc877711841dd43bf88c20efa195c46306550cbe231832e86eb0aa41ba4d4d88ba11ca237c45d08dd11c622e84709a3305dc68c4d1b82ee346a67bc2ad19ed33e61568cf899fb15c467e4ce7855a339a668c4ad19a1037e0bb80de98df0ab46374ce588ce33925acc44716b106660bb8198832705dc0c9419582ee06521a5c46b069507860bd81e083cb05ec0f241e382f6078a205c46708150bde15682f685e30ab417842ef855a0bba1a2c46b06890d0e2358342869311ac1a44389855e0e220dbc179036d06ce0bc81b2837305e40dc41e782f6079a11ec17d047909060be824087230abc1c8438b855e0e2a0d8c17903610b3615582cc879b11a41e6424582fa091211fc17d047d090e0be824283d305ec0f442cf85560b3a165c2ab05950b1e15582c685930aac16442f3855a0bca17ac2ad05e90e3e157838e8827119c209440f88ce103a206c46708191046233841088f7119423d4d3185563532694c17b1a51126e24d8d3099bf05f466f4cb982f232e26b1c28912dd358604e80430369191e22e84730daa1c44323829b021e332c09880811abf01b404b4d5d929a02240b34d5b82021b5c31fc7050c7d35660d881b7099e08926abc52d0449355624585888d871b74361467d8e0a19f26a9c04302cd3546296855295e706c40d9800708fe0662578caf115e5353e1d980d8843f185410f81669a9b012c26a82ce9a97123400b81b495e3352c57883a71729352e1cf839b15dd35260448cc09a8f0e7c6204d45874e0e7c6214d43823e02140b34d418c3e11841f9836d0d8e1b2438e87110da61af4239814d077910ae30f842b1a7205ac36f812f0c9f1a2c32743f3822617341b683f288ef117423b4d3f899613da69ec5290a4e127269dc6d70e071c143814d3988ba05ac21584729a6f0c0c18d8ada9a6b2ca4625839d191d2eae30685f895e72bcc5d5839d173934ce5f88b01073a303a698c48d002e06da333c6890ccd34be234846507cd34b626984cf0c290e36157838c8c631b443184d2b855613241654327985630dc1938c3e8d3305e426581b28cdb1a643364d298a1601ac0f3419b82ee12e40cd4d278446349629a85310939076e0b9805703b52b7e4d089970846269256acad51a4a2b141818ade9a4b2b546928301159134961838ad595b22b5418b8ac09a4700ec06a4aaf839207045574b87970e070c5f6430986120c146244d2182ee082c68c4d1f8972162268ec0a700620e7c6668cc7019118de36886369a3700e40c94d198072066a68bc5f71a2b0ec42c546398d1218e2689c4890916177a59ec4d516790d1e232836301160d1a211c6190b8a144421185ed0a96344638787110ddd343e044809a9a1b148c289854a9a1712dc5b24d0980b2076233bc7090ced341e28a8511126d341604580989a07340c25884ad18a1340e5b284a916cd2cce0e281c1166534065a681bf170d33fe67f8c3d095e322a67fc4a9095630fa67ec0bd0721093614e824c99f70aac0228093059d065e01c819699f301841784cf78236045c1784cf588d2328c011811502cd2bb638e866c95cf2b9c0df8aec825b117423a812d19e71b54678c7110c8d173e2e885cf093933b6044809c97132d440df8b88832f05dc0cb41b582f206d2637c06105e52cf60bc8b3c95bb30241818bfa95a32b4461e8ced18592b46568830506062b72568cc6f06362b42677c1bf16f133b61858303158533ae291822d0a9933a6291819f0429339e03082f499cb17541bf840e8db71b7436d45db8bb6338e293861499c3119c2ee861499bf15c405e824099bb022404b4cdb894e0622317c6590e1618ba66cc52d0aa9335e0b78657031133560a3807e99a7071c0c34cd182de00bc0ff818a999f09f40b346e98dfa1ba2666c4b10315332e0b5815b08e6194438e86d29993032c663c65d0c6b1bac31a4cc58c821b743834cc38a561552660c52d044d32fe14e80e30b2a093c65ec5ab197719ec38e86fe81bf12dc0ca40d981be002c06c45b18b62185265bc2ad196d32e626581cf04ae011c0db4cb78a1601ac1794cb5815e02b40b34cb388d614dc1a54cb18092008a657cca302cd32b623583468d6b12dc25c8c4e8d331c74376468d8e121a62312c6250d191a7e37a869e8ccb1c24332468f81da059a315c62b0d69189e313868e995712dc62646638e12198a654c1770335329e05983ad01b9329603c8148994703c407a8022994303cc0778022977b119c045808700460e04207840d0a0e0bca074c0eb01d2008a5acc5d30236103a59ec04b036d163e341871d0e19162e2c784830b152ac65598ab103fe2ef2559c1fb03f207b45594aa195422d5c0fb8b3c955b2e045ac81fd1559327e0bc8017091a06e20c3c16f030d32760218c9b808e059a64cc03701b9) (q (ReplayFast.packedGroup 6 0xafc1974723934a1c8c6704d7b8c3610b428d8d1d9a3a093a670c34d1aea267430d854f06ca25ec2168ce111060a4c145890112de146c2e385ed0e2e1c3436d8683049e052c6acc27503aa075c6ac4ce19aea2674216821502fe186c45f87b50f6205ac12786d30daa2cd43518cf10cd21a7437d8901030601c428d8131040217b419183210bde055428086050b820ac4197857b05763332391c34d042a35d44ce89a50c3610b43918293051624044b781ed03f6171c2f687170e1a1b6c341824f029609d2391cd75133a269421688bf0a9e08540de817f0c36220c0b5824f0dae1b5459a867d19e21bec480829900e21c8c11481fb026225342f68153022214b4301899719c2092c12c89609af3167c30a4d77899606d26bacd751ada08546bb817f117e014c0e38ced171220cc603825f0d3135de10a81c5117d35d61b3854e9ae726441e789869ae3113423d4d6f917e08a466c894c9adb153c6aec34d069e330c4bd4d4382361042665c4d505991a5e34b8716942f332c2a542138b8e1bf429181d70dda2bb43418a1704251a8609085dd08211a46062812e8a9f1a842a785ff852e220a2a7c295120201c414a8901051a25bc45f89a11aba1454271835b0a921bbc334820103ae25340ea86ed15da1a44112853509f2305a2a4c54f0bfe1522350c8bf1342138c1ad89a50c3214446b7854f0dee1bbc36d86a10df635c44418d43133a10b42f685c7051625ba6a1c8bf13420d6c27189a51ade144430c854f0dee1b6c35086ef0df635c44418d430bda18146b68ade9a8710cc4c383dd1a8535c64d089a50a2218641ad84390bda16fc30285c715be25bc0908289120201c4191832105620b8c4c38411087a26740b5824e9adf144430c822f045a24044a6808905260a24441896f0872043c2e385ed0e1a1c5434186f304ea15140ea851f044935b62208c128d230204044894d0a46075c1094215842a0a5c3484d6b811208926b4ccf3026135664a68d578112355a348c8830d2226742178691133a220c6ac82149acf12d427b4d65821e04c26acc16b1ab20d642384d5982d61b546788295051a24044b7810f1a2301c40984ce980c201fa34ac13119e6093a348c8831ab21a441ee8d648d27174c2084691842a22fc674847b07ba0f5c1a6836706c6261c4c889a112f60ac42718d5d0a420ae417086910d261a543518cf10de20cbc1958549029e0554185813099d322fc10a8ce90892261c158843f1a22358c55a8bef013e025c1858363010a0bc45f24ce99aba26841b38cd9129a08a46744d65886a261a6aec22f19d30a54480463d99e218f2665c27308ed085610a89a5199608544d28d5907ba33a2629c34f05ca0ae46294b8388f2329250bc15504e908566ac821504be0a2c1498b830526240445f87b70f6604f403c814700ea03a468d8a1716a608a46ae4b8392c225bc48088bf19ba025c4a68087010a08a40eb819f036207845c1466d828e027a139c6db0ded092629b8224842b220c4d28d59042a10c421b899d07ba261a10acd5904be258444189a5117e19b44ce861b02d635946b182491a9a1b4c5768cdd012e2534040808b033e25ec29282148493358c0b589a50c36117412f8961053a22fc6a68cdd012e1b4c4a6808b0d0608a44bd89010a4a0a244b7810f0b8e191c13982490dc53596441866d133a05ac4d2861b1ab2097c4b088bf1a9a1b5c36a8b350d7e19a44808d6516a611641e98991169a165c07382d5077d3596114822f129a26840448cdd0a5a089403681d50a36080a675c4c909ed2cd636a8cf10da61a0c144896f0deb043c2e3827502620754036820c8cdb356412f8961134a22fc59a8d63013e0d3414e836719ba025c4d0894d010218642718ceb0cda1bd26b1c20b1a352cd659a8b531a230f5c23c8b51013a0b5c045808705922d3a59ac25f134a22fc0e08d1119da02741eb808b010e26444bd82c903620ae459a4d59917e350e02988329a230d9c4d0822f1a2224042e38d629a230d341b38363134225ec30c84e30a2214842a28d110bd9350637d871a9a3b17b4686c6fb0da9070e0e18b549a1312dc0cc4d018dc61b4a674c433130d338e002865299b714ac1a44ccd8dd611f2665c42d13392ef630d84311a992cce1cd8af68e4f2aec60b81f717751c96379854a8e4708a4117894d1a922682390c0bd0ae2090a323c16b0c8d1c760428bbc8e23072c0da470f88ba332a385c1791ab11c262c98d40825b05ac096470596663402239c61f08e51bf630c8d0c8deb08b467446dd88ce350a1f9c45f07e50c2618583088ba3174467146d182de3472366c5011a111a2e0188ccc88eb05bc66d4213853e084a0ecc17303b10ba615382e8849f117423a424b853a093a0d1c1710345085614f821484730a741254217853e085a0c4c16f031106160b78184831705bc0c5417582ea08e21b9c2a906e50b0615282c086df0aa41b7437785520dda1b8c2a906e10fd622f83f4865b118c19646518d161942340c68b0d01190e345864282b71b740ad464d8dba1932350c6dd0d411aae36e86aa8d2f1b7436646898dba1a5a320c6dd0c81198634486608cf31a2433c40058da2001235bc6d10d6d1bce37a86f28d531bd4354466b8dea19aa35fc7050d7d1a5638286948df71c4438746c98e221b2234ec7110d391a1638886848cd3) (ReplayFast.packedGroup 6 0x35a66b48d4c9aff038c2ca824a95532aa40ff81fd16a92aa655d81fb15512b865bf8c1703f22b826bec0f7079926462e289909aeb164c2d3490981c603944844d7395aa0c24618831b18f502de05d80b702cd35be1bc83ea911f10b42178419111d2026216842f101135761e283b6911710b4217842711153476003801100fd046608c81669a1f110423d46ad81ce1ab2302c1e500c6017c04d454b8872144430c816b06ba060c302899089f71b8c2a544f989f211fc27d4d0d811e06b411349a5934a047411e497b8a6e25ea4d2ccdf134a08fa67ac50903cd2b7e2e285ec8bff17fc09a49a58ade103a4d0c6a90db12676214816d1a9a34342f5499787220eda4c8c61b1a39261e15782ad081925ee04982268d5b165c126463d80260352095c63d02550ca619486a68ca31944356496f823a059a4b0c15f1959253615f81308a9f043c2e3854f02611c9608380d88c0b1b64302872492030afc2f5488382be1042124c093049120ce6868d4c8f6f057c04e47b380920f2426882cc8f632b745f34717890212442c646ed8d921b52362c6d308ed1b0625b84f68d7b01e467a4155821e055208bc07d19b9045608a811700451a7e36486a48a971bb42a5468f860a2fba322c2e50ad7149419642158ad61852102c03b1951060e218861b049d05562e38274821b04340aa834d0306051c102835902a9081623d899c82ab08140868155052e0a4c1458265134a24044b788330b8e19140a3847b042a2672322c205013d0eee234868e840b08141b3899d02aa043414b8293051609944d2890112de20cc2e3821582da35ea102c9a106b60854086820513420a4c480822b129a0eec26cc47b028e343a1ddc9a1042a04341498901045625340448155040a0994419825d12c2038c14b89a5051625bc2e3829b0c3211943db87b306c625ec231852119ba04f403a807902ce328c4c882b90b2e1b94194c6bf077d0c860a38cdc842b043410289a102aa0a5c14589a512de097430c8511181228c451985c712c20d8c4bd852115be152c22086ed18261b8c21985971ae508164d0810d133a0d7c14b89a5133a2684288842d0c420434145896f0b8e17b438b86db08dd043610a810d1ade267410289a106ce11ec224843f0aaa261c4cb85270a560ac404f8c6f0f6225ea102c4d9120204346b7899d0a2a081423d8449130e0ac461e42059ade26741b1897b0a42043426c89010a2a220c0388155051a09944b7883304ba05a44b080e3040a08ac4a680890d7a0c8421a8425130e265c1e785d313220ae42cb83bf0d821b1435486810656092c171819d08220884113811f1ab90c860b486bd021e0a6c23181310c921914325863f0d7e1b1c316869f0202193c19080c5132e0b8c19489870ba6102c1e7836b0776264235ec10f082a10fc09889970c8a1b1c327420582aa04346b7899d04ca20cc12e896101c6220c0b4828d12de043c1b1897b09b2240428a80711aea10d44c383cf13220ae42cb83bf0d7a1b0436286690de61a041028549049605fc26b8d79833a074a6bac1310c961a7c379832305ba15226b7c359021a220c0b584d912020a344b7810f085e01c46ac4695885e01c434a4d6d8442089c6aec53103cd35660988cf10daa11c23dac4691af11ec61728c2c8c9f173417283f48c9b020c19744d9852a04364d288830c9a26743278901053213644d08d5d120210c430d816b0f6a1ec412786d519e21a7437d80710a360c8c09a85ef006612bc0864ce18bba104a26cc35f0862144c30d816b049e1b5c36a86d90c7e1bec37985ed0bde18142e185c50b82152c2a289970456119c090894d0112059c07084a302d605543da87b109b21b8437c857b04ca20cc06281008c9f2694326899d0c9e220a59ac07b00ee008a45fc41308220de422c47238416027a327c15504ca20cc12e896101c60a244b784310c36191a326c21502aa193432789a51202146c1b385550aae33646048527039e25345d3809d042202140f28bd68c9f193444189a50872193a38cc0870139193e0aa8265106609744b080e302d20a244b7810f05360d9c04f806d0262155466c86450a5625344bd8463010618b20eec08903ba0892326c9a51342144410a81550c9a240414c825d0c9e30241158ced1299193e441836312f61a5c4cb85dd024211e4208840f196e337c143464d934a220c32785110c3210e40aa828904ca25bc419810f0b8e05a42f687170c9a04c4036809e8c9f269432788828d2f144430c84390222171417285ed0d2e0fd2327c5110c3210e40aa828904ca09744b7883312c20a6c08785c702d2038c2f687170c9a04c4036836312f6118c0ad8081012d17fe324863f0201153e2f682bf8c9e1c6210ac34d069e06044bd4183869a026c045834f12f50606045809c82ab05542ff8d75133a10bc0b58d6d0a9e055414a828d120225bc038810f0262191467886830daa093c2fd8d5882ab26943918d6d02aa153c1498d75133a0604480842d1ade30120c0c28b052622fc0a3896f1202343c04d894d010a08a40eb81e1176d05563d887b51aea26744d28d6d110605ac30d8431049e08540bf8b35120222fc0c18181021b186c0b58431049e1b5437d869d19e21b4c35180710a3635ec1918131026a0c842f786050b8617142e08155021604341d3857b0df21a34370862305d2))) (q (ReplayFast.packedGroup 6 0x277c04e8211066e39d65e382d5179939ce240847f1c97392c29c4e719c8a12e4240847f121e038c4378e4d0a7121be307808b013a0d8c288893b0bf20a5c146841510dd39be28889029cdb051406c4e6b82d634ba734c05f0441399e288881a9ccb356c23b4e6385720efa712cd1b112608b466e88e29c433894655ce21096e395c0e58cab090211fc7228e53090211fc309809505aa319c19b82cb0a7239860088e5f8092397671a8ccf1ad9396e30981411cb332d406a4e579a3639167228e5582c6025a710ce2111fd394e6768e51813a022c29c4e4f85b20b746144935889217e248ac5cd1a0121be49a886f0c8e2452710ce2104ce391a726c4811c9738d4724cd8100be0a2c03f4e4789c204322ffc1690bfd0e4605b839098f70b9463d4d2f9a5e11da722c48108fe38ac04b8df3011214e2721c3b107d93906720847696e316542d54b6196e22d841838b5c96e30c0c18b8b709c831b5c2ca8dea9c7f34ec23b4e3d85aa2dba71dc61d0b2a38e62a285ab1c6f1c0c3784e3581120882719c6d90de61512718c5bd09f138be44f84e1114138b610d8538954b2a945ae830b15452a9618d8303154938ae0af809695c73144641830515c538a616e8b649c4f146c4704e258a7a23fa711c33318dd38860e488929c3b120423f8e1c9c3f1bfc2d34e1d843606d400881e49c37086c0f1471d82be1c72317c02b0c5d33260178cc8834f34940d34e198c1e15526fdc50305e911ce30b84729323106c4c84ae195522b826c6c16b1b19267630d899c9be302e46fd4d7d82d637c264cc41d1931336e018818882b70a7c0ad464581061912327c1130c9d2bce0bb8af28dfb08ac37e405783ee015a669c59f1af91b360158cd2830705ac0c1417382e61b32345c16f0d152d660458cda9443119c5ac4a1f943e288270bc79306aa1e8a0ecc00d001e34f202bc05709fe076270acd6d03c103760a280dc9c27131426386149c1711147054e118b2a0932707c05f00b60892706c24f13420cba705c3791c13046c2074e078c22183c2b98d3c9c0b123424284f2870f004c07883869c07140c17b4e01899a0b2a6ffc04502cd31760438166964b0e841d38b249843308462e82d91bfd308662e8dff18ba0b7c6104dff9bfe30ea62ec2db05ba0b5462e4dff85be0b5c613462f837e18bc02a4dfd9a5a06dc0758d529bf705846fbc215048537ce235808b02cd35f61d58d7c9be310746a64de78a5e12726f1c06907fe0bd26c0c05f03cd34c630785f892df119c4b74c998222326266bc16b025d32660b5813094d3187c6ba4a5d8e06169a526c5670b1128ee30f8d80943f28141698a1e941300246544a0585ba11a42358a3a940312fc25e84d7140a0b7c5004a0588d211ac1634a019be62972000c16f0cf21b840008cd693bf017c0f2472582823262319ca09004e277c233846b0c660bf46f98a048c6733e450044c18286119423383b308a5076e1d981450e4901ce1208286804f29a4013831b13f1009e4f88a691a62378c52684a11be21194233831b144a1304522817300ae07dc1d982a903b618cc2298125004e01ca534c9f11a62379c16c8a6883b713fc33286e103b6157c2ad826d146e37dc52a4de386360c745244d319bc634c453e4de38616378a6fcc0b101a9378e18d8a3e9a630c145284cd3894e334a526c3af1bc51c7e0838a4c8c87190c08046518ca20cb2321c6430e3d1306234846b098212fc51dca1f1a6228ea6fbc5670162090a6fac46708d633e26f9c61308ca11ac2a983689bdf05b430f8d4d1a5f34ec2d54a978afa04946f64a798aba15f2526c3b31a5d27c64f88a79152e0c0c5264de9841637a24f8c46708d637bc67c89f09be3119c235806b0a160bda6f7ca97063629326f6c5e108a937ae38185aa9bd312e468c4cfd88d2119c67e4de788d2119c23582c70592122400882f69bcb34ec237427384e615326f1c46908ce02cc1c54cfd855e33f2665c04b199511ce22e84290af211cc69d85a6999333246684de18ba6102a6efc4890369377628582f49bb711e41b44dd99ba218526ebc10502cd3756228811b08b1374e08d84129ba30fb42cc83e488eb071c23a41db89fe07dc0ed4dcf86c60b2a6e6c16f0d721abc33086f90d16146c2be4dcb8b3e35f26e4c01105e5371e00c807e9b8b1bfc2d54dc38b76345a6e0c4b50aca16dc2c64dbf82b61b9a33cc1750cf219526dec3b30e4936ee2b2838c9b73029c0644db78aaa13ca6dac5b709e5331666281009b6708fc11e848b002606e223ac02b08e936c636183be8c5f18bc0c3415b88c6020c0ad4daf89aa012c0dc4dad8bc211626d5c3f719cd36a61b2809c9b4f12d42c64da580be07826d1c0310192331c0c44da18782132416643738abe02ac1b94d9f8166036a6cec6eb0cb915ee2ae857a99b70d9466d456f8536171c371438789160b2c1c383cc842b15bc10a4d9b8b8e17b26ccc36708f5077e2bf85851a49069e112822703be069c24e456b810615aa6cbc6110aa532c60b380b71961365609085dd081d364e0428087004516762ce825a9b23165c073824a9b1f0a2c6b64d8d886204c26c5c0e50b260ef26c4c1690872153a5fbcbf705aa2fb26c3cc17038a2dfa36fc6d70db21c0c37985ab0c0e1512340c4771afe1a0436f4d8587560f326c1c05f00fd36060b58111083a) (q (ReplayFast.packedGroup 6 0x2e445cb8b8500b20fb431183a907662e540538aee82e72efc5c78173183d2e7e01581870cb619d416a8231173e08441818bca973f0c0c5cf462f974200ac01e81870c5e195c07d86650c4a0fac1dc8e4f1ca3130c1604e4f979e31640b9c21102e538760a5820f0376038424f802b030e39dc32d4b9797220c1c5cb4c2998520b5462c84790602318a613c1bb02fe120423f81d31c3a083c29c8e7f030239cc7118c670a7a3a1424f802b030e197c318817f06060c1c25d8c27188e00fc02a80fb18f6390a633ce4f18cd38760bf81d30376120423f8e1d1ce6388c72e89df1ca214f424f8e749cbb1204711847f1ce6127c10d8e5d0a7a39d601581870cae199473a81731d0b315c740c2d5186539762408e231ca3127c01581870cae199472881731cf5394663f82d918b13876240847f1ca205fc0e981bb0902127c29b81a50436380470e8e5c9cf30a5c2c54e6d876639b2567c33705aa2b3a730c61d197d0af601a818883470af415d81a29cbb321c16c8c5e9ca7394c5e4c2db1791150e0e9821b17ae150c5ee4c67989a0b546334e1d8a7a2f5401581870cae19940b98c6f18d932f610d8e60987b30f416a8c5e91b732f46c8414b82963912466c67b0495219e23c8ad5061231fc619831718f1087e05c8190829703840e280e1043e07b40fd848108fe183c72e814b1cfe14e46378e4d1c3a360413e828d1cf2219c46d88cc9cf3120463788b310c2230434b8e791171387670e8e349cbb397445e413580ea04f409a4e5d81c2087c0f681fb090211fc1158e850a72277c454835d1ca72f5c19b8e5c98f716f472948db88f2104463d88da929b04444a68ade98f7109463d4ba197422e6a73dcbcf05b22f7273cc47908212e8616a8ba09c3b11fc70e8e619ce639765e482d5179d087e07081c51125052e240847f00ea04f40a3813508f60d8c29c41358112087c6c741338266052c09a4e578062061a724c153025d087e30786130c22397410f4e278cfa3842614cc29007e130c0d14d0b8596023c1104cfb9cd2012c29b8e0099a70ee41f54cab87da0fac1d483cc9693011c0db4a9f953e2d225bac51b13212d0642482b910852cfe390825a95572d94555830516e92a8e115822f09c222aa2a0c1fd154514fe1f58cd304d5038629f848108fe03842a08cab0a72022c04e83371a1607c472289df167e0b545a04b69954a2da44ef82d5167d32ae070854119da38c40e78e350a6e0da465b8caa8a83038429f854103a6120423f8b6f08fe074c67d8e730436392a67dc48108fe33ec7284b6f8a7209745b78e44995711e45b04b7d82420a1a5b0cb6116ea2d941808b7c8a83038429f848108fe39147268e610a7e0384722847f0a6e15047138e1d059e32ac24084bb1b8631bc5b04e27839239245bf45418a7e03842a08e4d1c8a120423f8e571c6a0b3c6c08cab051a389a734c04b036939760238e7a8a8303842a0853f090211fc7228e5d1cc314e44ef83371c953976070853f1cba11fc16785151955397672b854095d32ba429e8aea9caf11fc70e8e731c9732ac0f88b4705b22d025a4cb4903de2aaa724c1f1168d2a9e5bc8b4303fa36045534e25811a39a254fc1fd03e22a7a5a1cb7903e22d0a5b5cb6b16bd33ee29b81d3034a086c7008cab03e22d1c16f8b42926b183c49a40e1890211fc0708e4d1cfe391429c80391ac602540e58e490441205e0af8e25044112e6090811b053109e602483c90599064613c824281c3392c25c84850906120430786131cae0644726826504ba099c7228095102e3a0c4ef8e7102ce0a1c4cd80e10c1e33ec14c85f9082a0434440896d0c3e191a67dc07519460faa167ce5d0a6e184c1678cfb1cc1392e29f8e570322072c240847f1cf2099412e8e451d0239fc7254e819c9a0d341158e85021a24f440e8e8112913a167268e838a6e0da272ec5370c260f247008011011e3972740c59502da18842708d2e9cff0d8c7264e7984ce395a596cb0d164a2cb2733c0890a6e397e1b4809c9c7b32e40b3453f8a7e23fa6fec61f1a0f05b423b4b6f8372001c0238e711be5206630786131bfa39f40db4815912608b4471453f9cf212d426b8815090211fc718826504ba099c0e78e4d069a2dbc29c8363066e0fb41f58d0b0a7e206471e8d071ccd38f63078611052e0a342fc841507520f3407088fd10d6191c4794d079a0e05b4697886f8b2a23c240cc819121e038c4374d0b9c7a342a5b7ce451c9a14dc5b7848106d211e47118b6096df342c16a8b6f0c2614dc6958011011e397a73ec0071ce12db65b682d516c539e640a85411c5214f47228e7916c539ee12b81b69cf30254240847f0c260b545b683371ce60b1c29c8e350792333c6c04e538b7612ea714ce2916fd150673c85411ca539e65bf854316f139de33a82309ce70cdc02582ca9ce3017409e807e995732ac5bf4e538a7a2dda5b4cb5b06062da25b5c2d516d53936240847f1ca5389613e80671ad9388613e81e699570b645b74815902a23fa40dc61f1a5d20566558e211029205e3098241047e09e405a8166902b389412e826504ce06440e5853f0a8212e47388819102a165440c8e45090211fc72685ab0a721c1c04586db013a0d8c40b846f0a221054698881a9ce3389412e82670322072c29f84b71ce223c47228481197e39cc29b808b11c6) (ReplayFast.packedGroup 6 0x14c45246a58c2e2e5c2d6468181c20004334c3670aad182e1a789708c070d3c459432f869e250215ec57911690aee2bc8942837b14b4452400181c2000475481bc854b14b440e41bd81c21d4400080e11d4a03840008e8f037a0a941148ea911750a962968948837b03840008e8f037a3aa4216851b045205b430d852b093e147c459808306a238346bd824f054a17042e186d50d3a0aec15e8557096e2de215ec16f03f21b84191865705790c7e4198d9a837b03840008e8f0a5614b429d849f12820d440de81bb0ea906f6216861b02da14b4295894106a2093c36b87031af6180c28d847f1ac2155c26b84b70b562e9c5bc81bd1155080e0f18aa703da07ec5eb40a3955a07c44ef8b4a8003000441780010146097413380e1069a3a3c295852d0a3e117430d851b085a043440e88271046020c2ca846f0dae1b4c36a87030d4615bc34e8b71065e2094169828b064601c4402400181c2028c12e826703760d3474785e10a5614b424f860f0a3e0c7c28d810d0f4a25244bb895d0c2e0a7c23180e30b2a0fac1f686810d4e1a94354867d0cd2182c6bf8e110b8a171c2e182110342170400089930406382c038887e8d0315ac32282e31326136e25c837908250c7e24f80e10a5a14ac747834d0146099c12e81bb0bc214ec307861b02da11dc1f583ed0dae1b4c36a867d0e061a8c34e86fb0eaa146c2168d7b1322366c30185c10b8604342d584db0ef6038c340824d1cca0b740b880a5063e0a9c33c477b92aa256c2b584b90eef0de417184128eab05b430d84770dae1c0c11986711af6180c2e085c3021a1ddc3bd85ab09b61b82051c0a301c21d46747852d0a7f2034114881c81473a3c29f805301c214b445280a311750ca615c85970651028e14f80e104c20d34295849f0a3e117430d816d08ee1b5c36986d50cfa1a8c37d851b085a35ec6cd86030b82170c3aa8751116622bc041832f01c618b415d8e65049a028c33c453f8a7e043259cc3eb16720fb229fc0e10a5a3a3c2a8852b00a609ac2f0848308fe18441f583ed01ee35bc6e58cab0a7e0eb41bc8d1b1c56052445c88610c5e22ea6b7c6130c2239a4165825b002601146b74ea989da155a753c2b116be06f45c9465182d21942752c4eb0aad3a3e7478e8904ce0432751c9df1d43079403180969d3f038c4784e9d9ce2025a29fc4bb18f614fc2c54e9b8b863a660d086789d2b39cc0e94e8f81c23a242768e8f06ce3a5274bc34f11e93a562ab80e09d1f03842958e8f1d273a3447e4e8f81c23a2412e852b0a5a147c7474e918c2239cc0dc804707993a3e30b88fd11c6204c47a88f102da10b404185951c1a0b646974e4180a6204a5d4c57911ed2dee0b58e4089df30fc5bd8ba9006a06f42774e8d86aa23d2745c355112d3a26409805311252ce61bc8dca956707240e081c51671189630b85790c492a7e5598a9e978b08445e24e878b0a24d24cec16d08e615e4301899c972f2e5c2f74e85998a169a73fc2d916e139de2ca856e94bb29743894e758c3e11da70fc56f1c3d39866ad84709cbb2f5416e8bc29cb703dc12d4e5388260ea422c4bd997b208445d44e4f9aca208a726c3571ac935b67128d6c9c8b220406289849c7721ac06288f6918b038c07288c499e733cc6a64e3990ea03144ab4cfb902a08bc11588a4859f33ec1674e33931e0f3c4c24e1d917a08a44a54d6f8322059a6b2c4e11c75333647c83cf11ed1906320870716e1317e2c9895886530ca41974c2985620f3c44c4c2781820eda562c2b1086a2b125cfc0e5173d2f760e28b62979f038c7084bcb846e38425e4c16b1ac92e8630f8680973f0ae42c983be972f1bec380468182da1a025cac62108ed04ae0b4812b02012e4630e8e3896b70ac421a80c516152b3e666857c82af055c197466589c23982317c0711475150e16e82d916b505ce5af82dd16ed052e15c8c5e81c3150c24380e102e607b40fd817f029618bc044826719da337433281d304362b3a332c4811c460d34132825d041e06ec24f847f09ae073c1678e251062208c332810d1b1e1654417861d1cd62012577c81702cd150e24380e1029606ec2a1862f041e08cc339865915dd2dbe7128d8f00fd2bbe0dd849f00560622567c47f17ba0b645e48bcf1ce62f5a317c48108fe14e424380e102e607e40f681fb0902394c4ef809f159e2b222a1c4870296099c31781730456121c07081ed03f6052c5b7854315dd2e1665a80f88a8705fc23f81d30a86086c7398e7a95df121c070817f15de052a5b7c25d0376120424f847f09ae073c7228e4d1c462dbc1678b84971f00dc72d4b85869a147c086861d0a8a1bc43818b710cca25725b7c48108fe14e473f89488ccb2e8401581890cae198c614462f890e03840b9814b0c5e2dbc29b846d0cc92dbe243814b01c218bc0bf8aef83a6120423f8b6e8ccb07b40fd817f06d2150a317c16d090e03840b981fb0a3e135c726834d0c4238cc23b4625886617ba311c0b902cd05ce0b988fe89df061c32d8675046905ce2438e1d02e50c966b783ec82e7121c070849f029606ec726817f090211fc29c83251cfe0cdc199862303a613bc0b989df1c8905ce0b9862e8c47121c070814b1c9a0d340e78c271c8905ce0b7802b030e195c32f86650c4a18c45cf8173054a00fc02a80fb0c46130c66982c08c47)))) (q (q (ReplayFast.packedGroup 6 0x250c1978557056212dc15d427184ca12040f1847f117622944588d9906ce075c301843f07ae155c5eb82ef058e12dc0fd8b68848f0004134810d08ba00040de828d052e052c12f80e104ca14ac28f861f057a0a7c11488b3115e2184458808302d6043c0eb835508ee1b4c57686830c5a085c1238270857b187c00081bd052e097c070852b0a5a0af44a0893d10e216540b584e506aa34ba15ec265114906f60008269021a06f40a5800104be0384295852d057a08a44a0893d129e25242ca861709ca0f5c5b8862f12890af60de80e10a5a11fc000826504be06cc134852b090222ec45288c11b320d9c1ee8d150c0a0af43018bd88c5f1c1c15c80e71b6106f60008269021a11740a5800104be0384295852d0a3e187c0de8229128224f44a784e506aa16545b88d2f0dfe05ac2b78871051624fa101c56f0e1906f630f845d0002097c07082650a56147c0de88b3118222bc04183550b2a080c430828b116215bc3698585885a11ba101c3550c3e147c218816b08e6383445a82b907a622da0a5c0e10a5a14ac101814b000211fc132825f0366120427588fd11c623d44788d9906ce067c21f8e9705de23ec1728ba289d70994449414b800209a408680010406052c1ee88fc82970384296800104ca09a412f82030b16052c47e890311262ea4070852d08fe0004132825f036614ac29d8481093e1394275819f176212dc2a88b9d05b613ba275c90506ce0d3c3028bd8829711fc0d9889111ce23bc0a584e505621ad4382420381c20004132825f04d214ac1018297021a11b4749861f112623c443584e516f5080e0008269021a0384295846d1d26000412f82650c3e240c44988f109ca10b46f28b7080030004275860f0b0a17e422184151d0e0384101852b0a5a147c146862f1082207c425883b01060b941a7864f0d3e0cb2317c0010c1e13ac2c285f9089e110c20a865104060d642c1c82d100a05ac31744eb80020384295852d090611fc34083670aae13ac2c1468181c21944101852d103a08a440684db84ce0fb2000c0e10ca2080c000852b0a5a183c41088470452204427682670aae216c1a6836710ae187c1f683eb0d0211bc36986a30ad6191417184db10a11a0640484191c162142328c203102518be23886d500e233c464c42a580c60792101c0e1054a0d9c75280e1054a0d9c6cc852b0a5a120c23f82030892155c2c1c3e909da3584317420381c214b4295800104060a946cc8367090211fc2ab84ed096e35842c183cf087a0b1c17786510452233c46c8c5311b9194602988a28b071a0448f88a3124a0d3c7534329869e25f2152c0e1054a3a9415280e10a5614b4241847f0652155c2768d610c5e0faa194c00101c214ac1948359069e2702194c001133e0384295800104060fb43bb8862854b080c07080010a56183c28f834d054a21a413382610b060f441948297051a17e422186510c1e147c19485f9082a1dec4564329865208a446c88cf0eaa2322194c91f121224444968083065121a643b820308fe120c070852d0a560d341528869052e0a3430785850bf2110c28f886d0ca30a7c4bb895d12d6264c43f84630106038c08782e50ca121de10180e10a560d341528869052e0a3430785850bf2110c0b6841508e21b5467886d30d8e230c086893110ee21e4327887c926301c45e48a3b12d1230e20a88c31236244c49788e98c9e1a7c32248c3882a22b60b684710da61a8c456486d87d60ea443648ad91ea191447d486d84ba03dc6b78dca90d3080c070852b00020d341528863133e1dde1f5860f02da1ddc7058999083211c436986a30c8a25f23bbc16d110a10bc03884710da61b543518cf1193204c44be899902121ddc2b548638c1e147c308893b126e247c30f816d08ee1b5c36986bf0d462e7c322864d0ad624b449882b705c60de42c0c41302ba0f32152c34d04060a7c3078869052e0a341f6826704c216042fc8415054a08a463d8d1b012e020445d845d02da11c436986d519e2218c071862d1162043c43048639186218c0388bc8854b38ec47e816d1cc211c40a980e30daa0a944364869840600041f6826712061a0611488c08c5f1844146826b01ee35bc59f83cc84070384295852d065e1204070852d0c5e12dc2a88681051a080c471475183f61d42340c0e10a5a00044a7462f81c2155c070852d00021a041a6836711c6183c31782670b0621a414b85f9082a110c4a4816d08e21b5467888ad00e232644a348ad80a6217a434c053115918be070852d00021a041b388e30c1e253c14b85850bf2110c086894910e218bc4a3468181c2155c070836707da099c070852d00020d341b3868107da250c158894f052e036463d8d1b10d22396062887090d32c3c0fe8a9a8d0323a447788e702da0a5c146842708e221a471d88e50daa043c152ccf119ad00060708e8f00020a94114868109da2032370c0e70dc120ce413882b10460d3c352c083057f039c19442a580020a9407040a381461a9215dcb5f03da07e415d8bc2825f0afc09740a383f6028a15dc9df1585052e15d810c8003038400083671d4a052a3bdc2291166180c45788b70eab020c07183288dc30d3c194414b81c200046cc83671d1e14ac296847f0d02135c276810d082a1b8428d82290d4a0af44598603079e0b1c0a588b68ea32f5c0f68b788dc3) (q (ReplayFast.packedGroup 6 0x39c11786510a6214d429b825d059e1ddc3b285fd0c0622d427086ba8bfb187429b832b0bfa1d843bd875c8eef00040ca8535059e0af4296884b0c3a039c11785370c221d5c45988c109c234941ab862f0a2622dc6438b7f0eee20460f68cbc8ef71384317477186ae144c6b24769818a22d23b2c0e7045e22ea3aac44306fe26942b946c3833a19fe3b88cdc8b5b16b41e6466d81c62f2a328cced08da14b4741444598de104a0d1c1fb03da2bd20a9c65102a6068a215c445103d068e062842a81cf039c13381a28b2f0d3c3b2426f9c021c141e642398b7a155a0d1c00101ce06540d187550a5208e40d985bd1566224a11cc26101cd080e2668e7282670d5415c847308ed039e13781330472080c49c83d3125614ac48e81a311da099412f88a1121e067c2cb80e71b2219fc3618e6288e726843264429802a0b2a15bc08306aa0afa137c23902660f740d1813304ca097c1378529036614ac00081950472147c1e984f7056e10a4559889d1122225c74586a488532acc44d42b795662252137c2031266187c0d1820311d604cc132889f04be24340cf823907a624a42d48d9119762dc211cc23902661d54294800104ca236211cc10d026608e414b876905161d5447b825f0a56068c28f826f120610a43bd426f9236242c49b891308c6165430b8e1e847304cc3aa88f704ca068c295851f10d6097c47e88e311ea224c478845d0c3e34e40b5829f0106067c2ca86d70da611cc33e8aed0dc6204411c821704de23ca099c813021a0adc09987551b320d9c336477b8c2e238c47a88f311e20a7c23185c70b2a35042f546c98b1a192624584910a7118fe231864f0b9a1b22099c2b704060004099863f11fe149c29489350afe1dea31fc133040623fc15b852b07260d9c2ab84d711ea240c66686170c5d042e2ca80e3053e185c0b4867b0c5a1b8c6bf8e1102163a6a099c86b056e23bc12e8e3b0eaa05a46cc8367082a027c03681330c9218fc74f810091df0adc3aa88dd8a52000446cc36709ee155a467c0e30b2a3a1243bc23b1a790ade40982b7021921b60b1809c856f0adc47e468181ee0dec12d8e691b950ade10188ff056e14ac74942b7856e080c47f852b034605b473a86d30d461b5c381861f0a3e238c47a88f11cfe193215bc203056e23fc2958e8c856f097430f816d0346000428f8e750da61a8c3aa85270a5614a447a889311c61dec340864d11f20adc2d68dca8eab080c47f436b86d61d52408c28d1205080e0d1820319f609944094765818a0ac45ad8479160d190e04586428d13124c29c424d82121c3a101c2030346099c67d424b8c26025c03c813d00ea32ba101c10d0346080c245853b092214e4045824b049a0d8c23d8147013509360d1824b19f609743b2424b8346080c245853b092214e4045864304960a3443b88f111fa038c30e886b049a23ca125c1a30406122c29d84910a72022c125864386c60272125c51f034621b412588fc8c83031474244dd8c82040214ec4e10b55080e08684dd10ee000428f829d052e0a2c2c482030896204423d42038c3a147c478890311e639bc47b8595175210cc6cd8a9904050a7630e84dd0d120a741c9844908f60d8c7238ccd0c5e23d214ec00109ba1a24146861d10ee147c2c68e3b1a6210fc478886b11e623ec14e80e30b2a05a422f85cd0c851a2643b851f06b61a22464c35b1ac91da65d4890289bb21dc26e810d0ecb23f430e828b052e147c22e816d06ba11dc36988f1120639dc47944dd821a21dc26e88fc8c8f00dc06a44dd8c3a068c28f886b04960a3447888f301c609362178646849721ac14c826d120605b422e861d086223c447187650ed23534434829d01c6165436b86d3018619f438186e3049609342d585c10b86068426e8678918714144ef48ad9a76091a43bc1a310db097467d486982d2353436b86d50c7e33c472481008d931b2438d44f5898a13d2431cd9302cd21461658dca9097131427948478a66379a41dc6170af2169a0d1c52d034623fa3bbc0f70eee372a410c00f003a01fa2c2c613196a035a0d1c58504ce068a40fc37f1c112066224832b08f60ab4007801d00fe219a35dc2b1189a30ec23c8c47063a0c1c5638c6f1865068e0d1810c8cc710f467241a38d760af42c2825d0346147c3b5835b0d120cae0ef8934834716141328813041e16140dd82310ce2198c35d825d04ca14b429a800109e6147c0d1832b052e1364408c34d0d1323c47378d648657036471d82e189c20ac458641a38c3a14dc107851f120e245c270866506ae2dc40d18d650e0e1a2435582e106060caa317c62f173d09c638182710aea35d23bdc76b0ece12723bbc57104b51dce1bf85728ee334640e947558aea15ca3a8cd19013d1c160be82af0ae2127235dc52d1ccd1ad611e85728d5b1dc43b9849c84e3165c073860f0c221afc33e82708d3f07242d546818b2605b423b86d7039237aa328c16d018a356c69c45858b0a3a22317c5930d7637122fecdcb055e0dec69245ad86f60fb22d4c4e109ca227a2c2c25f011214d43098cdd077b206440b8dd6857b05ec0bc8e34857738ec4094271877a1ab41b582370ae504d609a8cdc848f16b42fe85a8837b1d445a1414b98ae0b7460f40e18c361612000c00101c214ac296814b037a091c146848104e208a44a483dd06ce) (ReplayFast.packedGroup 6 0xa3414b85e104520a7c307851f0c2211740b6861f11021eb445e87af0f561ea44b6815304ba075c087898512be1654071810b12f2211c2bf81270eaa2652093c45d122a35f2085c595053e020c0ad866f0e0e1b9c10b8b710b4e17242e581a109462b3a061c57f0ee502a60618175015214ac14f80e70002183c28f823b02160a2c3d18977133e1e9c4b5895d08c6185c69e81d70b8e165438d86e50d0a1c0c13a883b0226260c215899282170a644cf826d0a56147c30b887f0f4625dc3d287a10f4e25740b48463010634f42ca80e30ab2093446785a70e0e1bfc380815b02161bec09385190bdd093616789830f461e9c69e85590a5625dc04184630f421e9430b851f0aea15dc08586ff16e20b7c16c82bf0c9a2634353837b0cfa19b4703423b81ce08a412e88ba818702a4138899a8153030c30f816d02ea09c428f823b0a5602a414c824d05c6258c4be832b8b2a0d54697847705b211ca171c5290a56149c30f816d08ba0a7c07380010c1e147c4ce832b05c60dac3c5878f1c2e16542e38d0108ed0b8e30f845d0f1a1e54171879086d7187c22e849d085610b46a686d30daa1bec1b589691cee256a1b5c61f0a362b7a195c61f08ba255c4b3897105c716541aa856f0d8909361388175018608ec05480e704520974460825d0a5605b445888b30b8e0d446bd40a984e208ec293852b0a52039c11480010c1e147c145824d110a09b430f816d08ba0a7c4ce887b10f221d439e873f0e761d04041859501c612742ac82e31a9a1b5c369867d0e061b8c3168d7f179e2dc42d385c301520684251867885c7105420d887d02420dfc207424d85160974430423b81ce08a414f8881051622f412e89a30c3e05b422e851f12da257c2e385950dc61b4c2168d4c8187049430f80e702ea08a414f8271026a0004307829902a6030c293852b04760934171898912fa258c04180e306562664090837f082631bc65b82f314122a7a195c41d02221c3a171c61f024a0a64073816d0862353436b86d30daa19f43518cf10df60cac17181091b1a01b471542e38c1e3a8c143823705c62f3c4aa42e3846e337c5e7895b08260b8c1a8856a865710c430f8a3b03fa2b7a126c60f0a560934293832b1a79093614f817b02fa1e2c3dc824d0f250cae14f801d00421eec3c6879503ca0904126c43101c6020c1268286847714a430f816d0c1e184412e875711821d4c45a84311a7a353411d86d70d021afc38188b714d20dac6c540c3824a0a64136861f02da117414f851f0f5a1ea44d188bd086209746a6886912be1b5c36980c30b2a038c33e87030dc6169c6bf8e110b82170c2bb8e9882eb04d44a48175052e04d4438813504e205d430f816d01ce0a344a5852b128224fc08783510d2908ce57281f115d505d609a8949026a09c40ba894b01ce00041f6894f02da14a429585270c1e1de43be894110e21274215894706a22dd20bac271026a252c195812504e204d4000829904d606ec11986710cee252413681690c3e253c3bc877d127a10c469e80e31a9a21a42ac86d7018605d4713432b84ba0cac4a444d99ac2096a195c94f02d2054c4a1861f0a5204940008611086222943bc877d1a9a0cac69e86d70e061a044a285930d3d0cae3be88770531054e30f815284e3043409a80e706560974115851f0a2a09c2195c13519f509c6464893c83bf14140f141358ca214b429885350a6e039c000860f03be0cac14b82bd0b2e04d4399884310a6216469283cf0896207c1638b41109a0bbc28d8270826b0434073832b03be194428f882f09b20d3428a813504ba393a2cbc52d03be198c418432b83be14b441882bd03be194429680010b2e198c4178449109611ec19582ad0e6a208433fc4e110cd198e08680010a5a19440ef882f0a6214dc425882909c20d6c35d459781ce08bc15e81df0ca214dc00085970cfe1b0c39a8845100e216c69286970cc6213a361c0e703be08bc28f880d04ba1b0c28988c910451b0e28f883909c20d6c2ca877a8cc712e4331467f8a6e147c42a8841101e215c12e85131c9a20da2cbc10d01ce077c000852d0b1608bc29b851f101a09744258765106909c61728c5883bf0434328852d0a6e000428f81df0b2e0a5c145867f0f561ebc4bc89a312da349423186170536171c09a825d12be16542b786e50dfe09c441d8e328b2f077c29685350a6e039c36182bd0f5e25e44408597079e0b1c4c7832b0572268c21c851b19da11e463145978a5a220429b897901b2165c4c246c383be194433fc52d133517f64af888113462614167c6170eb9077e29685310a6a039c000884b03be0a2c09a8ced19ba19fc68c8d811ce6392c0fd8810826b14d409a41df857a0004296884b0ca20b3c13585fd09c21b0c40c81de8d871384000852d1096039c28f80d906b61dc471c85151ac9077e270828d057a18740ef86c30cc9077e3e281df0a6e183c30889a90f8a18bc69289ab0d6b0e1c1bd86b48ef714545c8477181ce000459581fb03fa2ba468c8a9c8bfb0b3c000852d109614dc073851f0bfa1dc41ad851509c218746b283cf0eef255431789588ee3138430e858b0eca258c442898901c62dc40b480c519891d962708513192e15e44ab8e4d12e11d760b480c50af2233a2fec2cf0ca214dc073851f12ba25dc3b8899e859f0af4000852d1096))) (q (ReplayFast.packedGroup 6 0x196443682871b32353c2ab84d70a5609341bf8153069e1e520a9c3e90a56147c0a98237083604341a7897d0c2e25cc23085930b561bfc33d856f179e269a20dc51f01850dfe11a86730cb233fc2778b6b0d16061c0168b06850f14ac30883eb07da0a1c1bf8e17077f33fc1dec18516d50cae29483670aa2074c74a8179026a327c023832a86ff18441e685ad055e34f21b5c0730652027c2a8836704ca0dac04b432b87da0fac30885ad050e0caa1b5c3ed07d614a4295861102c601142d68287079a0abc195cd3d031e12ea194c17b02ee0832137c539059e0daa041c94b12f2020c137432388f2311a167c60f0c26384c42582bf890214e215cc34f0fb109d62468688826b183c309813484e3140c179426f92f2263c15f895e849b1844167422f80ba016c0b341ef8c26086c10e8aee83b3184c0ef82a5199d011602282ca82af164c15c8157077d02a6000819480e701cc0ec80a90c2607bc29a808904de025a0f7c0730152039c000822f032e093427a83d703de12242668ea302e9093605488dc845f039c0008097010a065412641d9800202a40ec853b032a399c00080a90a7613d4073822f045601cc28f8aa3115622a41af825f114e35940f881fb1552230c5a3426f84be0ef2126ca9f049714140f2423b83822cec0f88b2e83b3076473380e7015238720f7c0e703de14bc0458ea3013a0cdc0ba41ef8a720b1c282817483b30004054852909ee065429385290a5a14ac0008ea303b20b1c294852b05560b2c0038011002a021c74e827483b305d407341a180ce059a0bace4b03da07ec73d41359a5a06e2054c26500e5028e09b807e80e7028c0738073026a207411588308147039c03981350a7e01cc0ba882f000201cc12e80a3051a07bc09a835903be0a5c073860f0c2202a42a881a11952002c0ec823d0afe15cc698837f082a160a0f7c3ed02eb04d4051828d03be0004295807301ce0d9c3a881bd069e209a051c10d04ba01cc0518175051620d428f882f06b2117430b80e10da6208c73b882482eb028c09a825d00e6039c41a852b0a3e20bc28d83591012185c07088050daa209c40e882302d601c434e80830b2a34bc70682d30645028e051813504ba14ac039851f079e030e419881c81470fb400081350a4e039c1b3860507d208ec12640738146039c0ba822904e201cc45e40a98ea206f2039c0a9052e01ca054c0c3015201cc05181350002183c224884b0bf20eac000860f01ce097414681df034232a468c80091c56103c6fd8ad503de07f41848bd28343039c307861303a634b413740a98152030e05181a1021902a609a8073051a077c12e8001014609c4073860f01520d8c23c86c90bf102a6722875108f62a7c20a806d12be038c2ff888080e7028c0738175045209c445e80a3026a0974039828b03be092c054813501ce000430786130186112c4258329153e074c04a813d1a5a326c0dc432999523464195424b849602a6054810c849704d4039828b03be000405180e71096030c1948493092a039c00083e908f2092c54f8ca9065708147158ca48497025412543298002039c06183630a72133c0e98ca91a3208147158b8281871d44194847a80e7043414c825d0002028c09a80e70c1e030c195884b08361224248850504de072c039441b84ba0004307861308360d8c29c848b099e01cc0f2827d002200640318167079e03e2039c1d3195234640058e2b00e5106e00087510c8614e41b5c4cf03a50cae05182710bf90ca60a38a9e850f36141f5426f953e074c68e81b88147028c086424d86ce0a6404e85270a5214ac307861102be058c043826f050d028e051829704990b8e00c80d6859f0f341578274849b030c05181330002039c09a828d03be0d9c3a881bd01b214ac04e80871c02093430580c505ae0b6c58142758a56184c3088d3d19460e1c431415387620ea470340a38146054c293852b026a039c00080c306ce3664302844b0ea206f4126c34f10f1028e0a9852701ce04d400080c306ce181411d80a3110908ee6cc8367028e1d4454f40a39b32370c20a852706ce039c00087510476155c26b80a2847715e443d41538a4e14a4295813501ce000405483671b32181420a815311b210f41e7855709ae074454f81bd00da0ca40b4852b01ce185c11d851b129908ee4ba862f1315085e45a825d12ad05d613881351296043406183670a4e00042ab81350c0a14a429580e711b2074419781bc82a7049406183670a4e00046cc81350c0a14a429580e70c1e115c14c84b90ea20a1c54f8705088904ce2248d988217163c6cd410180220b2a061c0e70a3e05d414f82290152178414b81a10a560a34061887f12ee1e943d088bb12d605a4231808304ba075c087895d01c6056c31686870c7609d408085fb018a042a061c0a9051a0684295829701ce05d411480010a3e05b430f823b04ba030c43a832b10f1030e28f852b049a075c30f816d08ba178414f860f0c22054c08782170266165409382cf0f261e544ba8d3d0886269406142cf81c6187c0b6845d053e020c0ad862d0e0e1b4c5b882df1ce904ce295860f0a3e18444aa878d0f1604cc69e89590afe1ad210bc9570f2e1e6410b8970849b187c0b689650656254a11dc61f02da22c44308071085e33cc5e4421781c6042a0d0c0a901ce05d413880011336) (q (ReplayFast.packedGroup 6 0x29c1b84793861e2a623b9c06b1bb9012e02587728f1f32740dc477b977e0b645e345438a862db23b9c4d505951dc613f8cf48ecb122424084f68ea31eec3a8879a8ebb38f46604755964e2c3c1808b1a811b004404681b719811d462bc810c8e7f304c5fe830b157115a62b685690c291cd639a8bef17d60c1c5f247358e6a1cf616a8bf48e6b0c5c39a473b82820c2239ac73506020b5462c473585aa318a399c1d101bd1bde26581b68ac716f467545618ac6158430a46f186ce336235fc2091aad04ae163812b09a3134430a46ab9c2613ca2a6cccb044e14dc095415789c222f2063c5210c3a13842a686f10dee1afc0ab40318062062466380c682af1aac0ab4429891e10a2391c48b00891a7634e8beb182a0e9c57d471b91a61384468470f981a2fb41ce8afc85df141c17747098c1e154a139c61d06be09ca2e7c4e909da173a382c4b3073a1c060538da28dcb13146da454989c61522109c22b04251b2620b870883e72a7c0f946918a0a1a42252c4b309490b860a182e08d8b141470d43878b360e1a361c4d51cd11aee2818e228d6b0aac65846a7866e3802342cad105ff0bfc187831505fa2b0217dc30d05f62f920f9caa10d0a2ac40f98abc8d3f1fac3f9836d0fc50bfe34f82ff062230d234fcac905f22b62336c35b06b20d3c4df45678cda159c699469d8d3a2c041d08af68d3b0e941d18bf08b0b0ecc2c246978aa2027a34ac4cf0365070e55981c2846f08dc04f4691899e38b2344c0970d0f02247514685954207d4558468199de2e9a29cc4cd066e14e233fc16d1cc119ee16e82d518d119e627284e3139d18be270861d0c5d129625584a516fd19de25384ad09663132338c2f9174919be26781b482e312c42598bf0808301040b8805919c50ebe0fa86d085c300dc1d782e0838719bc0e18b308cdf071c0df8b8c8cdb34cc1cf83a717d1198e0058dc68ca3156c2be45c98b9219445f345c98b92194616b82db17c5193660481f5176d18fe217863b82d63562316cdcb07d5188e3118c0705ba2f9a311c2df05b62fb2302c86d0f6e02746f980448bff2fdc16c82dd17c517f61f683e301da0f322fdc35906b61fe22fcc44908f517be2dd83ec8a8f397416f85468ae3086c125441d8ae210722f6c4ad0311172e2558d028b930b545f945c382d615da2e0cbef05aa2fe22d6cb55177607d460b4597953e039a2c7c2fd061e2f922c1cbb303ea2d322c0cb4f03ea2ed22bbc6210aed0e2e05b838a8aff003400d807e8aef0d7428a8a1684e72e5427082728ad72c841cd8b0a8acf2ccc57c455985aa2b322a3c2db178d14fe71b854686fb0fb41be83ea825f171c087812f0bd9093608e824c8a63187c71f8a688a5f004c09141538c2614140f4815300c6059a28cc4430bf10c2656a8d7306120c7418c8c3489eb0f1407c44ef886e1a420aac5111b35042e0858154894711046a14495883e18fa23bcd79197d11ce61f8479189511166458479192910ae37d85e68353184c0d48d530371107605e838e883730fc16a8c60882301141e643bf80823942162c61f06aa39aa026c2c500990ae61ac82b88703183c30885808323184c308825b02ce0de40c8437f876e0fb218fc431063d0de630980b50c450cae04583630135054e033815284eb0aac13a42e18166035a15fc511192909361268412850f159c1204275855a09d4137c08b06890936208838108b1085e043804c8353011c09a41538a0a07a2095c4cd058d03c604380f30099030e23f82be8107054c039808310da1edc04e8df3010e0b3c12e8723026a074a041c24d02a609940dd80730c260d341b18275059e03c4143826f03a61254282819d041a025405b8b35008e06a40b3810900fa01b4167851f171e0a54086812b079e020c061861d09c219943bb412b8a3e0cac1bc812b0cca21d2095c37f0256038c170821686ff199471c4379904620d41b5c5111ac90cae2fe8830850f01cc0c78d21049a01cc0c7818d02ee03c40a98363059e09d41a682650a3e184404b8163010a364c13880bd0166072c12d828706560432143c479079e04341b186490b1a34c404b81630c22096c71581490c1e02141388411059e0a1c33f85fc850f20d44138831105a1a5c40240f1850e054c12683630c9211e4132807301e209bc24484810a0a083403d8077012a2e3c1bf83e9076e0a542c440f1850e054c126836304ea0994039861102ee0dac1f483cd02c603c407a8b35012d0dae126807302a60d8c16784790c1e147c1e7820b1c56025c12e840f010a380c086834d065719fc041428782a609341b182cf099a011429c8e95012e1204690424d84ca01cc30883eb07da093403b832b0a5e022c1b5828710da0d141e6837905e90dfe6e5837e850f09341b5832b0a660a1c039807700f601f413283ed07d6054c12e828906fe0f141be8379024637ca1bfc611079a3a440e9884b1c0a121c651436b8656022c19b809c86570a1c039824d00f609941f683eb02a6184413a82cf04de0da40e9849510da0cac1e6837d1b260272195c04b1c010a1e039824d031e3482126c09f02a608de1b4808b012d054e039836b0a5601dc03d807d0a5214ec13281bb03d6097414a82350512082c33986590656155c04e886d09da073c0af8045050e366468b8153077e0d3c3c9415380e607ac29d82350ce6) (ReplayFast.packedGroup 6 0xf56032833505e10e06245848309e504ee1ff813b08a50cb61fb838e849f122c24184f6829f0e4c06c869c82270b942e681130c9e093c365814f0d520cb2127c24f0dda0fd20aac61902a90d6e68d8cdc8343078403181a086930fe41c44345970a059a1a0c48f090e13ca19fc489090213ca19ecd3d0aa50cee342847906110c3600c800901a90bb62db8d6685c31494352414d8c3e13940cf8b711a5e1bfc0a688cc85af2a4416b8a750606292216bca491bea27bc18d8a9082b311a423582d082a3029c1cf855b06e9047e21083f281d705ac6b4400d88c218040ac815108be118c304800d0aea0c3417080eb13660bb41eb83d5107e26f408f86411111047e23180eb061a117c170846113660f541e7800d069a047a168c4c9058d047e6b8858a81d70b4400682d705c210fc21e80ea8143047c050431584ca13da170c2e1061b0d340c042e38e261c0c41d42d78b6e0cea168c2e305a10b0e21b890109dd03ae2c5800c81430474011400d869a0034075846308be117405089bb061a117405080eb08be118c4dd852b0a1d03b61a183450c22058c1e640a1867e003407580ed058614ac15780a1062a0b5c2fd833c862b003419f82c30a660d3430242c3869a0c32076c45b067e03ac00680a108ba0d341ad8349055603b465682c302be1ffc174c5d3082503b619f800d01d6116c1ad834d06920e0407682df01421e4c307852b0682374c174884b07b20c521adc34d08c211744eb85d30826057c1ad8cad0a56275222dc00d069a0cfc18680eb01da0cfc1a6800d08b6145c3078dd3072636b228bc34d001a03ac19f8517078209ba28bc46108ba263222dc46108ba0e0422d83c11319116e1a183450c1e220a1c0c40b081a183c4b041218242338219fc0eb05c31174231897681db03ac231845d12ee0d34006830d0142003417082df08b6183c29580ed07a21aac53b8a4b06062a52076c52b01d61174076433d8706211a170c46108ba03ac1a6800d08c626d4170830d811632b2170c46108ba118c4da852b067903ae006846308c20c3407583db05c226b41ad879713890b8607583e1061a0034231846105c220f41ad879710910b861a6847b001a0c3419f8d0f05c2118c230888706b61e5c44642e181d60cfc3c9834d1a1e0f8400680c51a9e0b844fb433f861a003419f42e994ee0be452540eb861a0034231846101d60cfc21f843d07020ba44d643818a2e1e4c2bc83808a2f118c23082e9136d0e06231846105d226e219fc46108be118c4d9835b0f2e274a186c33f07ae0c32189c43f08f50c36006879306260b86186839b06220be41d38a7313d227fc1708a70862700341c042c3868632b41e082c302be0c4c2094381947a0bf4527434987020d0a19fc3cf001a0f5430582e985d20d1a189c5d50bb21272174c2df0142116c307852b0d560ba2006c00d05c70c34189400d801a0b4631c8a4681d70d3423d400d801a118c22f846101d60b5c16889b306b62d644e942d788c6118422e89b506b62d644ea42d181d600342318461087a0b444d682b105ad0b4600680eb07ee10f405082d10f26110423082e30a560cfc42583e1062a0d6c4e2431586920c3c18a8a4313c20e7c4fb80370b090d26527839b15150b8e1a6808b06910b4616f8a6505a2292a075c2e301d50cf61ad89d486770b7c174c2db14950b8e1ff83fd001a116c171833d06760ba413c816685d3116c26842e388b604aa075c00d08c6117c230834d13660cec1ad855513a50036174800d05c6339c075450f86b62762171c00d05d20b8c03482f485c7003417482e285db118c22f845d13760f3c4d742e399ce0bd4032831108b6059c1e482d113c9003616d800c81db0d6c4e5400d87fa0fdc17482ad05be02843c9845b01da0e4c5258a43073e27dc17683d707aa110435582e305e614ac30a82eb001a007c06b42e380120b8a176c50f0a2e143c3c980a105be0fdc0768a43073e27dc52583fd05d2116c17685fb0b320ab41758ca3079a0cec30a4599806e03aa28bc46308ba0d6c4df450f81da0e4c1ff83fd05d2143c22d852b1bb20eec19e82d681db0ba4076850f98de03ae07589e085d7131c2cd849c81db1e4c1fb83fd07fe0bac0768a4306de1adc2ad82a905be292c22183d1014211741ad859909e61fdc4ed84bd149e145c28786528b330ff4295845b0c2a0f1c5ac40ed88c6116c22e89b101da16641ad86150a56272a076c45d08c626c41f680ed1be50bae1fe82e905be028422d83d514961aac1a68a4f062a27846618c6e85d3140c17482eb0f320c3c16f80a1069a1e841a685550cd91e8624483d51b6e292a174c2e90f330b6c52742e986b6118c22f845b08ba0ba44ec89bb061e0c544f08b59028e0f1c2e8845485d30ba4281848901420d341ea8db685d30b7c1878a4a80b3118c22f80590a020ba23cbc52b068d0286050879286270c4c5274639861e2a3a1b7c45f08c2156c1b740a185b6028416f8a4a81d70c5452740a185b6293c18a831305fa27845238a3d028e01842408c6f1b56290c67383ff01421ae43308639149e12dc50580eb0f2e1a2c6a789f681d737cc07d8487090a040c07489f7004a0e7c6dc40a18ab6121c242845f08c20ddc1b780a1014e0e4c4fb80370286008c06b80eb1be50b5e16b8a388f2f07ec51547938f26294a1b8c45f08c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c210842506aa044c1728e0505560ab423c8c3118aa0b4c63c443d86aa0d9c08944218f3e0354210841f0f3510861aa834d0f3e044c16182970e7223a41b1874681cb043406a82af05620394620836d0faa0c8434f8e0509c2311a20cc3cb0b410d560898d71055a11243424315852a01fa089c10d02261fc421e861f01d60a5c3a54113821a044c30f8295052e1dac07587408227044c06a87e1083e09b424b8485003a124c24682ad058607a43c38315087e1f641728295052e1ab422981d717a10c561618787083e0ab41a688e908421f62089c31506aa0a5c16187970832148408987f10e9603ac21ec2950edd10663fd87f30f120d461a8849a882f0aac15785930b2a1f7a089c41708320d4408944178536043406a87a3092a1f821aac7970536043406a87d30fb21f6c3eb845d0d920d7420b85cd0fd211bc2ca86db0dce148c1618782862b035415582af0a9e18442fe41dd8cee052e15682af082637542054133874e2b4c0a18b1481db3234624839b19290396156841f05ca0ac461840d5821a035412f80ec81ab039409987a701da0f4c06a82ad06aa0d7c3ea84210fd5035607280ed07a61f0409987a705560c5461080d50d521e140a682650ec1035607683d301ca1f5406a81330f4e187c1b4843d0fce106423786d30d461b1c322864f0f0a1f2c044852d03ba0a44410809681db04cc3d380e501aa10f42f0839305560ab4157814b1b9618bc076834d0e5a37f436986a308421b2c6fe86d70e0619f430f82ab055e16545b88bcf0b4e137c16c82dd0aba15f461186f90d5e0dca365c7c30f7e1914161877e81db035431782ab02960ab415780ed1b9604cc3d3861f01ca10f415c86cb09ae1ca46fe86d70da61c0c3518b710f861efc3228cd90efd1ca630f87310e5e106423786d30d46191439446cb8aae18be70282ab055e052c6e580d5002e1214246800f058606e414a8ca903a609aa2e2c16d1cc9112614a882082970fac099c0d5026603941e787eb09c203541e78e050bf210f43f382ad06c61f541728e810295039622480e507ba1e9a224c61f0b26035421e82c3051a112414b879f0e821e443be87f9024d153e15582ad0f8d14c630f8d7c88930a6c14f8780887b110c37640e581ca1d0466980d5055a0fc4224879f026611ec3d78e0506c61384212879505ca31e2072c0d50e5a03941a68d7106b21e9a072c0d5089e03943d38d7102660d8c3d7862f0f29039607282af0c3e05b42988e650aea309a06ac0d50f7509be15582af0b26153a06ac10d01aa0f743d3878d0c2e0d6407086d70e0616ac27282650ead03562e2810d0f1a185c3658497090a1624161877d0f4a1cb43d68021001e0abc1e7879d08c2039414980d50e820edc0b4847904de10f43ca879f02221f8a137c2ab055a09ba3d2c72d021a1e943d345c5855a0abc2e385c48f4b11743c686170f5a0ab415787a50ff21b8c2b785c58b8a1e44090879e8ff30aac29185250f5e2d643ca47a58da61bfc6fe82df0b551e3615582af0b2616543c646cb8ed6121400786cb1952007424982c303ca003c03f81f28d9712140078ca9003a124c16181e5092e16243d282af028e1b2a18ac485091a0c523d1c2ab055e164c2ca87a282970aac156814a8fef0d9c2aa47ed90420cea3f4c2ab055e1efc6e587d48a9f16542a7477f85560abc3bf8dcb0f091d0e15582af0b2616543a147e38a4a36fa3efc7e71b961f0a215c42b0da91ca616187288f8f022c1a547c585861e1a3d6c29f05861df20b0c1610c291e363c68dcb0f390dde230845f06ed0376010800f01b91a960e681b68a9f1f1c6e587ec8937106447442e9855a0abc174443f85560ab4352432185560ab4295836106850b0e190849b087e005c24682c304ce09843d642c3821a125c2428589001e00843dc80d5087e0a2415787410f761e4439685c70c2e043c0b482c3076e337403686bf0f5e144420a854e858705a43dd875105861e6a3dcc43f002e123412f82650f5b06dc71a873b8412337224dc321052a10fe4108cdc87e310fc37643218112125c242801d09260abc14b83210236045c6c7873b09360a2c13381e70b120fc239dc1170642046c14b8497090a007424982af04c2162414581e707e335ac39d8073076e1d441f847ab84b206da3d4c1c30ead1e960f9876a8f471f146e587e88f430ab419d47998c3e11ba3cbc7970ffa188440147978c3a187c3fd473b855a1cea34ec5211ac90fc615682af0d3a300c60a8c0f07e21f7a3a1c7431b961d223c9c2ad055e261c205815f0c1e0892376c2ad055e3782365c141076d1ade220811a8d5314dc15582ad01260d2a352c52b068519de30685fc8237046c4c346538866107c3fa4641988e0b646124639812632ca273c47f0916139c19e460b954a2aaa201c61508061802304c401024518062b4838e897312e41408d128bf70f4c22c45d586ca155a2cdc3c1076d05362ca814c81d7043c217807101d5026e045836501351666284827f03d1161672288308a670c3c17e8b5c894b1dc430a44a18cee12945b284a116c5145e18782fd1865143e126845489df022c04282f288b714b404144378112089a210c08b0a560d9465643f581ce154a1c5c59f1cb50cb605b83f707520e2c19683c509220fd21f9c2f507e6377a1facde302cd0fce3b9824905e1) (q (ReplayFast.packedGroup 6 0x3c04f809d010e2cd2093c44b0291047e30f8b708237022c6d440ed8b5e1852072c0e505f62ff417c8bea81cb2fec602830117cd037607b859f1955005e55b8be506363002007c01703760b0c6a5800e802f005c1338756808318842e2400f802e1214007804081ab149415b40418b7a06640e1402184121dc200ec2dd1799005e00b82ad055e008400e834d087e0104090834f0f9101061698021003a125c24280d501ca161c0208d99069a10fc08682ad055e115c076811b0622047c63b80dd15b5047e15682af073604ca08dc2ad186e15e41a787dc81db039406a82d30042007424b84850b0e0d3421f810d05f20bf408d857918a10396010801d069a10fc15c801d069a35c4156844905fd010600e8021069a10fc15c401d85a6035402080ed003903761ce81431639007600e82d301aa125c24282ad055e1634072811f185e30dc1cf80dd1609047e15882d281cb0ab41578c3118e60e6c63e4041803a0b4c06a8497090a010408f858d01c9047e15682af023e11e4618839b18e5047e15682af185a0e6c63540e5855a31c423c8c7c803b00841698017021a035424b8485055a0abc072801d02420fc42c387d10af20d9c1588c3e803b0394020802106420b4c08680d5092e121400e8587023615e4222830308e5046e3fa82e50fb9007600b802101ca0c8408f811b0f42113400e800f051e01fa08fc7cd05ca1f2208dcd9900410106169801701aa105420f843500821bb43e682910e95039616980d501ca03b620a814b0dda0102072c017055a0abc07281210f9e046c15782ad0242005c510874502d60ba4084810d0c3e11bc36a8cf1023e07ac076411f855e0ab409087451a221db208dc2af01ca035415581dc81cb008407282ab16b103960728795002e0b943e6828d021a105c30f846f0dae1c0c169883b0fe903963f882e50fb1008601087ae80831004219811b0e990086169801701aa125c24280210082039408f86ed0f9a107c2c6812681cb010401082d3002e043406a8497090a161c07287d0823f1054020802105a60abc2fb8567023e0304086861d002e0abc1f88a2105d21f3c3a2810902be0d746af812c823f035414b811e8083008412281e9055e0ab409080d500820a44229424583d20abc156812105a6035424b84850b0e114422b856702861e820f4c2af055a048416980d5092e12140f485870ca6049a0f4c2d301aa125c242858d055e0ab409081270082052a093c2af182a302c1cd8bea823f0ab4229811f17ca3004187847915b9047e08f8bef05f211e4604411f855a163c181847917cd03962bc8511183100861698017021a035424b8485055a0abc01085930b2a047c09080e50ca6161c13785790a22049c6418c5104ea1142072c021055e164406a82ab01ca17f208fc2ab055e1f2c6e587bc8043043430e82d3023e00840f4835d084e11bc36b8703021a187414e40ed802e03b20f4c497090a124c24682950d5a08ac3e2414b884e107c3f840ed8f220a3c3b54021823e043430e82d301aa125c24282ad055e161c01081210ca61144093880106ba11bc36b870301da14f43a885a481db0abc07641278af20afa010c497090a03542c3810d0c3a0b4c00b82ad0f9e1f4421685790a22320c6288c95004211442df814a823f03943d082d3002e043400e800f023e1f44145828900fd047e288811385c61892072c01700820b0c3c0822b052a1db2020c2ad051e0a443f64017802e0b4a010c42d05f20c0c21580e0802f0c8c24b848501aa044c2c3826d021a008400b801d09260a8424682ab055a0abc2bc8433023e091416181e90372010406a80e502261164191810d0af2125c2428587055a051c5718d37186e0c2c56540e5821a044c0728323023e1d041368021092e09142198579090a03542c38017003a124c150848d05560ab415782c303d206e4093804198fa323c6258c65183a2f6c5d6855f01560acc15a84c30a020102093c2ad08f2051c342411f864610cc0868579092e121406a81130b0e047c1588c4a823f0d5408f82ab055e372c191810d0af2185c2e380e5092e121406a81130b0e0a6c1b686b70e92118409386e30a3e0aac156847906861d1c158832686db0aac1578dcb01aa0f8a1aac11f05560abc6e5810d01ca03543a186b704be0f9a13ac30305f2111208fc2ab055e372c191810d0af2185c24b848501aa044c2c3879d023e1e7a093c5790c2e1bfc6ba411f8866171c15682af06da047c6228c770d8e0c0c38685e68237105408d865281cb03942e3811301aa10041aa40e58226049406a827508ae100414d810d04de1fd407288010c3e14c409386d30a3e1b1c327854f0fb9039606a87e5024a008400780e501ae2d6c39b40e581aa1f943fa83d701c909d613a85c70645100621c84350fc909d615682af04ea1834200840a84eb09d44c38401882a0c8c1aac10d0c2e044c06a87510bd61c4c381878d0b4d0c8e08987ba84eb0aac157815d079a0c8c23383550802185406a83e904ea0d9c3db4275824a11e43dc827486ab0aac157815d079a0c8c09280d507d2007400787a100fe082410587931b3238141328d4b0f510c8e08980d505560abc0ee411382260abc5108449022638ac17442d381aa1e6a089c3550f3e044c2108425087a0b4c08680d506c638143ed87d309c20ac419142d3887a) (ReplayFast.packedGroup 6 0x17d42e982ef061116060b282e68afb012418445358bea013a1adc0950079088e152848905cd086e1ad8249043607ac2c08223044201cc29a804504c215f40ba458186b60924025801c8afb06540c9847f0002001c0db82228af3010c0db435b86b633722acc47f004d07f60fe8487890e0b742ac4573800e14622b5c00505910d6e10d81eb00420d6c6b1826100e634342b584df12f61ed4665456d80f204522b5c51909bd0d6e0f5856b102e008410d808906b633b411386110742137a2b5c21b167a358c26f412188b211541d48120893b083c0ee813d00f212722b4c6630c8d133e0b281b6890f2afc16c8ac683f7121c1d283a318a207ec5b34487890e133c64a456187460e522aec395074e34d22a7c5d705a5150624881e683e337441db83c307d5007600e81f118cd07f60fe8c66843707ac13380730436072c21b4531816e0e32292c3910b41146619382ca8a03140458682d51625140616e82d9160508ce1e183cb007a09f414c81231a52110c20541a3834608ca249c507009d086e0e9850104363374010804f0926137a280c249009605d2273c37d017d07e657082dd03f2150471444df8a8607ec63344d18b16163414684811b01133e1d383a51891133605b85728033006407c44c3816e0eda260c3cb07d512c613e803c894f16d402740a98152154a252c0010aa512760748464803b1dec16a801c8937040c01e449989a61eaa16fc06105e601fc2448cf7007a0ba41734115836e0454174803c82e705cc16d82df16c504fe09f803c892f0f2416444959b5e074a249c3c71995123e0b281b8891b18442aa448783f607c45a244858b022fe20facb53177207d460944758962336a05ac0b5007907a60de81e8842b085412042f78a0e0bda203c40702c111ce14281e688d7174c09144698f620be62c78c0105f22fba233c6050b9103be07780be833f067c46d4099861e0262232c08900790e8602780050d4d011e023804300790e5e09b803c872b11941ca8b2307422c221cac395072e2c42232c56b165111362968089089a0f9c2a9444d9aae14b413e8067087a079c6a885b30ec9112e12c8257087a103e033803c80930bcc1788507081d00160028048864f001419340ed800a03b2224c0051cb1100e0028402888b0014300443d800a12921a2c005068910860028dd6834300140d0432d800a0cb220fc0051bed0fc600286aa87cf00143ae422f800a08ba1c8c0050ad10dd600285608257001409542e7800a1e3a16bc00518b90a9e0028e12854700146ec4215800a08520b7c0050d6904660028118816f001405b4167800a17420b2c0051a59056600285b0819300142ed406f800a32d2027c0050c2900f60028166805b00142b483908053001409b8e58804f001402482ca800b05940028a0d02ca001422489f102b20b545084005804e00a4002843d054600ac0b783e705ae119423482dd05aa0f8c1f589f107260ec41d480fb02b200b453089fd014e1b4438280c9009e18d40378628800b009c00282dd05aa27c40ac89e6805316f42224027800a00a401e802713c500f62de843d13f100a6002816507ce0b5c232846700520e4c1d883a913c6294452a8d03148a33441f880a70cba33243758a9680530f9c16b846508ce114414b8452800b0594210841f13e200f4500846508d2112c22680290c6611240b784a708ea0b7432b865f0cc21abc1f282a707ce0b5c1c983b10752295452283f1014e0dd432a82e7000911361f384c105ad112e4f8803d02ca03ec08380290892071c23a865f0c620152224c2dd1419107e20f8a0d0606286a20fc5bd087a0f9c16b846508d211244fc841f07c628b407d839307620ea40e28d030e022912224c5bd087a05641f382d708ca11a416a841f07c627f407d83a914c228bc0e28704887b0f9c38f82d6884337d451f82dd13e2056416a8a5882cb11240e88445089228b40b286130396089c0e88a1f13e210f42a9842112960844512820713be120468c44499ac610f2222c2dd13e110fe245858c887b059404b4433800e18f2016ca5505aa29b2014c02d005227e2215c4cb0d491086528853d1459107e23284690b7a0faa20bc4b114f100f601e803f140910061b6899e87e3156c2ae8a4519fa28da1f3c3e707e229f41808a5087e30c5c1838a3e87cf119c2358cf907ce294418e89e287cf0c5c18c89f486f712d42dc8a4c86db10e443f4355863a2fba1a4c5bd038501260248dfe80d701ac28581e48687347404b433d878e0582051c05d01450c9e26684d0801f003c27342eb801e0baa191c00f0679028600780a08643003c35e4115801e045218fc00f0b9d0c460078e06861f003c6c941a7801e069a17fc00f16690bee0078d2685d3003c65040e9801e03a2172c00f0e390b8e0078ca28047003c01142d3801e1272161c0df0aa507e60fc81fb15910afe243848f09ed09be0b5826e8573174c28c42b7896a1b920f7c1ef03b109b61bd826c856b15b41a4402180be0082006c00d14050ace0068a40855f003454242ad801a2a0a155c00d14290a8600689ea853b0034543429b801a29ba148c00d15010a3e0068a8884eb003452d426f8c360c7a0ecc50503b109b624588508353133c0d442458932121c2dc858883d319345a841dd857a1de20ccc17702f2070a0a5c1750bfd04ce134858a825b))) (q (ReplayFast.packedGroup 6 0x59c45f84550e7e08a64478400832f019c71040eb84ee08fc2488d8080e707ac3994001832e33740cb8073000207ac04b87330b66021454f824b087901ce000807301d613e2039c07301d607ac226407380e600040cb80eb03d6027c2a882c302b202a454f407383d601cc0cb80eb00021d941618ea1153d06f60398554832f000407581bd04d2065c27c41a381d20d6a0cbc0eb03d611340de81eb04d201cc2aa8095084204f40f581bd04d201cc0758001032e1fdc3b289df04be1a6411481a3117508a60e2823a834703ac0de81eb04d201cc3fb8555069a000404a81a3051a198c0368421021205742c685d3054e05841768bab082a07ee31d88608347097c1348001049e07ac3318241032e1d944ef8699053207e40d188bb08aa08a42d382ea8347097c1348001049e07ac3318241053207e422a807303be065c036888f05d610847388037034607ec14042eb838a070459b428184d2000412781eb00e6097c210810905020a9c0b085a10c760f4c43241bd837a07ac00080eb0b7a01cc707808900e609ac1138d6b04b210f208ac13d00f20b5c08a41bd800216f40de42c580be230c21e41bd81d606f427c800084572bc42ae8bc4840b34fc2ce41bd800216f40de80eb00020afc1028075027a01e41ad82e904d508160de80eb0002093c1b381eb07d6025468e8d7704d603dc1c5821f007906f60f580010aaa16f40394197896e065a075c265000207ac1158cdd03a23954075828b034207ca075c1bd045603ac1338cdd040906f61158001012e0214715809f04ba07440f5826700e633742748367037a07cc248850b087a02a40f085a1051a0a2c45f84550611081600081eb067e081454f81e5054a0024224422b84ca03ac0a081eb0ad107c630e85aa82b7187c30b89da81d7099407582670002056c19f81bd800207ac66e81d11d4207ca0adc0eb03d6099c039800109d213b412e81d119ba027c72a8e2b012e0d9c0428a9f02f610f4054806b03ca0684248828d0516059c2c488bf08aa07c2075c26503d6099c0398001039e097421b80eb02b606f414b8075028e04f403c847b069a0d8c1ad834105c60434122822b129e24f44a085130d3909164a5895f12f20b844c741bd82b603ac0f5826700e600040e7843704ba074468e866305ee068c12283cf01f208bc0de828d0bf208cc15c812306b506f600080eb04ce056c0f58073039e10dc0e8825d05ee068c122833f0cc6085414c81df03f2339c1a382eb037a0b14115832e85d70f3c04a8479005a0eda162c1bd069e25e2122c5850456250c472881c82b703ac0f5826700e600040ad8297028e0a2c0ef833f07da07c41db804f064a0e442ef41d9895e12cc2e58b8082b707ac0ad829904ce000403980eb067e0fac1f681d9012a08cc15c866306d2339c2c683c9069508ce25a85f307e1056e133800103d601cc146815b03bf12d41ba858882b7076404a800104ce0fb412e81eb00e6073c21b80eb02b60fac19f828d0cc60da410a81f919ce11542cd834a83b3099c00081d103d601cc0e7843701d6056c3db886d03be06f20adc1eb05ee0002075c1eb04ce01cc00080eb028e366403c813d00ea0a5c2aa83eb06b60b8c12281d881d707ac13380730fee000413383ed03d601cc1198299039e10dc6d2811b03a2135c2aa81a3069a198c2bf831f009e1644260835b0b1a042415c857501d603f60868827100a0b1441740eb8002135c07f80fd021a03ac12387070db6056c6fe89768467000408d81eb04ce01cc1f583ed019313b4274825d0aaa0254331857f042a08cc06481f90c1a0baa169c86d02e9081625b820482cf0b4c2d0816701920a62051c35b006e028a17bc33f13bd032602780c90a9d08ce010805f0466013a175ccf90a1a0baa177c4b10341086e03a832083fb0df418740a98a1202a20fcc5dd16f9077e6f9866c83b335741f64175845e01fa00cc011003105ce003848e81d704344a4861f01d502a613f81e2803b0e441c64001803a07ac0008173015100060fc801d03d600042528d20800300742ab8001027a086c0f585530516184430781df074205d2000c01d043607ac0b98553000206540fe8e5503b2165a0fec1eb003a154c00081950aae086c4618d1d0d4e05d20b9c01d03d6154c1338072803b07ac0fe829702e6086c1458e5503422a7c71582d71be6027c00e83690272009c28c81490912122c22085de83fb05cc10d8e5503d607f414681a1012e021c7158df305de146400e40eb929224fc075887083fb07ac14c8173012e02140438e2b1caa37cc04f836903fa14642ee82f7067504e610281390ab107b61ba8d1e82e7137c0f5817304ba346a0b9c4df043607ac12e85af02e60a2c03a8079027a051c0f082e906b637cc23d866d037905ce26f825d03d6198c10d81731a3a0984039846b03d916be0ee819904561d8a235c499036a095c027822f06b60a0423584b88b4f223c439843912a1169600282cc89bf07ac26f80391ce2346c10d8d2108fe09942d2835b0902277c13c801c8b4b348424181eb1a36099c01c8e7102ee21b404e822f061e01fc1458147028208fc23d84e689bf086c2d284df0d8607b60e181ec8a8f011c0d841ed914a08ac45e417389be086c0f581730c0a07b424489df0a8d169610d81d31b5e137a2c7c37d0b1b0d6c117812285df) (q (ReplayFast.packedGroup 6 0x6340c7830f070e0c8a06ac267011b003c14a80d5011a0afc11c800f023606fc036807d00ee01ec1048d6301d2355c34c812d069a0d6c08482bf08da08ec115811503f508ae447822b111508ee22c845504570f4c05082d1042d04b606a800f037e08246ab8699011a0afc6b1811b0eca31bc03e846d025a3864287824d111e045417c41bf84720354046876509ae003c04f8097069a13bc14981bf07a608ac20a83088457043430f87990dae1c0c5b88c5f0b5506fe2368459061104561758b8b037e2d4a06ac22b01aa358c11c8115001e035403b807b01d20f4c08d800f00f611b410485571aae1c241ad82890aa604ac34a82170386028411d42f9851208ea06ac00f1c56025c0428293023611b4384855304e2035208ac2f91ac60452125cd350aba351c1ca411585f2045400782091aae1a542a941158aae08e408282f906b60424236800f00fa116404a834d1b2e02341f18d490386092c18883c100da041c104863b10ca217c09981148623085c2fe80b705fd0be6236811b012e021407984590aa609c4184423984d6023604685bd045705dc0bc81c30ea502362de808c83c7003c1068097010a1662046c0f308da154c3848527011a358c71581bd812e13bc06ac3091ca61152046cd510aa6003c144823906ca11b40a98095011a16ec6a885530d2a070c63d8323062208ec1c180d482a7003c72a81530419059e05b8444829b166410641158456159a079c293001d037e38c8d2a808b1edc023400f808a003c03984ea808b037c12e804501be13c4274811506ce03ca08ac04501be13c426b8073022a0d3447e8813021a05b4437881a822b011406f84f109d203ce0de8466808b01cc2ab83650aa60fd429485ff008a059c04b40df801e01cc449408d86f208f2007c14d022a06ec00784cb1972023412c876501be154402780f31aae02241f3868900be11ca079cd77010e03cc04b40df8f6e078a046c14d022a06ec37b8699000e00440438d57012e01fc0468d3e801f003c12f80de823307145b540df829a06ec06f8d49022a046c03982f906ce046217cc11b029a06ec08a8765013e01cc637855501ce0be45c4414d801e097c0dd844d029a06ec13dc547036239f4715414d8376070c2a9807301ce183c08d831e823323f474988e3021a0534478411584d2003a079c0071ce2011a06ec0470369003e039827b0a52039c007836708cd003e13d852d0a52003c0dd81190aa203746b181c301e619ba06ec27b022a14ac2948527001e38ac013809709de037208cc27b0a5601cc073852d0a5206ec04f8d611ac6046213dc553022a003c0dd855506ce1134190827b099635dc079c0f31a3909ee1f5859f071603dc027827b1be20d6a190c5530aaa06ec00781150eca0d9c1b28097010e13bc69580dd81ba0c2208ac261001d03ce0bc8011010e03cc08a8096863f064c2b985fe82333a4c5c4400f837609ac2de81bb089a003c03983f50231003e0bc800f0365046611c8365037604640e18d63012e003c02285fe823301cc3b3408d88fe12040468b490232079a176c5d3009d0b1608787e285870ff422842a782ca06ca13bc3270b4909b61748023007a02e412d424b885e109c432423b916222cc45d88a506a222e206ec0dd07d502a623f848b0b0d01ce0548073049507de3388b9a83c711946b041a397260c0c5d14191800207da064c509009d02a604f807380e609841b280c9000207ac0548d1b032235442a98529118616b40b382d9090906462de807282cf059c353417b9a56059e73e8026815302a40b380c903d600042a985ff0d4e001c0c94167819207ac06f80a983e602a40f5823a81530324039817b001e07ac054816681ab22dc45788a51176035445940a98ee2023405441678aa2056209ac005092e00f2080c0a9064e040413e802680e703240f581351a3601cc3848d97000238ac0b3407380e604d61b38365019207ac09a809503461c2413b8d570aa6078c12f83eb07da03dc1ad8e71000e19bc136819083c707ac13581e31a3a146414042778346365c09a80c903d6113416241a3826a0d9c06481eb049e09dc6ab81a304be0fac07b859f06b6087c738825b000e35da0d1c0c906ca04d415f81eb04d6068c68e8d2b026a09dc14041a380ea01e409e81a284ef03243b281eb089a277a0fbc27717dd078e04a834d00ea01e409e835b0776151c07481c303ba1d6c3ac82e10ebd078626385a0826b03240f981350a0a1d942a9413583e603240f5844d1d4104060f181e109120402064c26704ca04d42ab81f7019200e40f581351ce2365c00085530c1e059e1d085fe826b07dc064803903d613b465440c98192155c06481d303ee0d9c0b38d5703d60fac1538d1d0aa6097409a42a782f201d409e807905c60d6a064c0c903ee092e000811b0aaa149c6378468819313a40fb816703d60d941b3855107d60fb415381df0192051c0a0824a8193032414c42a783d60a5c68e82cb0503000424285c105aa09de0008582849704f41db83c506b507de0b3800104961c9c16e8bb3156a07dc5f7424b82ce01cc0f9416782ce352429681cf0aa5059e0f5825d02ce230c4ef82c51b4a1554244849104fa10641ad416783d6059c11dc5531caa07ba0b3c25d03d601ac054817b000213b427486971caa38ac04b87f703420a94145828d0922) (ReplayFast.packedGroup 6 0x36bc049c24901e5023e2a6808f01260b22079c0f3009611fc6854347879e265a197c26904ca13e2163c593058d0c9e12e82e703a50c9643a8805174221fa191c953104a2e844b5432184ba125218fc47901d1071e5a681c717d909461288db2837f06fc1ad43118c8e0bee05680af06b5098e0e982631b5d0be60a4808b1bb503ce124804b01e61c8c11042eb861e025a021c6c303621a54021834a81bf037c30d862113b90b1e30e853f03e106d643d84251301063e0c781b4858b0c1418d8c7e857f141c63742bd8cf630ac16c8c4e80cb00f400e806500910a1e39e8bea84df316c16a8c3880c7018c207426d854a0bba12ac31d06361902127c2c7059212246e440f58786100a048c4790379013607a8091009903260648d80800b033c09b80050045093627189388497059406e4241816a09020b3c1670079048e0088123008d090e05a824284770ec422c41a9807a02dc0d44239876611ea050c0a10825088e0008222846b04f401e423188fe3552115c2430c92107a111c1dd0e9e08b43ba406f80de036a074c24b072a0e94074421f92860866116898483eb22c40fa88ba823b04742064167880e059a05cc287016b02e405a4157821a13940ab411f823e22f20f1c20105e906f60de8ab506aa2faa0dec1bd062e0c6455e41bd98260c6c55c4017837a005a0cfcb2d03c6067a102c64906e90806281849283f722f41a988b283ef16ec68a41f5918209bc43041e3965a2c941d18c92837b06f43478abc837b0c0c1858ab483530fec1c741a7849234a431c41a3809e10dc2cc419f989e0e94623418f9a2605920adc00103e9054e0008484825b00042bb412b800216b208fc5151cdd03ae10480ea823701d424e41198432088a08ac0010b85031e1ab80c681fb0af40d340f3857a0bea078c0010401039e000823081cb000411a40df8c3a056a06ac16b177902f6269804e8137187436f40738b7a0d0200fc00101cd003e00783670aae16f40078367013a1fdc29384ef0de2007c0418468803f003c3fb8367013a149c277811b098a1bc4039853b1ac213dc25b849f01be11a407282350ce6196430183bc801f03c400f825f001e03cc1048d5700fa02f406a801f051203f404d855681fb003c144801f01e608246ab807700f601f405e80d5057e0ba407e847f013602f406a801f091a136204dc3eb01ee0e2c361809b16721632079ce551c5603cc05e801f1b2e1c2412d811519ba05940238710822b03cc0078cdd0aa60a240a940f3803e097c00f80d5017a395407e84b701e503f610284f681e7007c007820d017a035466e869707d6167c1c5804f1aee00442cc40f184c2007a05ec01f04c2007c12f80bc81d30e642b08c4481cb03a407281c103ed03a634081c1034502f608d80bc81cb071429940bd817a007c00780e500ee05f403d82e901aa03c4074835a81e3003c1448721017a0a541bd80e500fa01ec6fc807702fa386404e8555061e09c4287837e81d3093c10f40bd81ca007c1288255001e01dc0be807b0aae025413680f105d20d6c05c8109069a1c2403e806d01aa358c2a9812b0512070c35d80bd0246102c20a81fb1175039606a801f001e09541288d490512027c0728551009e107c0058d0903c50396007801f05121c842a985291c56009c31640bd878202f407882fe81ab097400f409b87d60df46e540818b2a37ba00fc00f052a007c1b3800f013601dc04086690b7a046c3fb827108b611a2040c01f06ce02043fb85570a5216f43604081803e0d9c37887f70aae046c28f852909ae16f413587b7013a0f5c01380810b92043406a88af11661b8445b40d582320cbc1a7895512fa25cc2ca8617033d007e007809b00fa007c07485bd05121afc08d8949053e21fc06a8265105e25744cf810d01ca25da06ac01f001e026c03e80e90b7a21fc105811b0d7e09ac34c88bb01e60f4c06a40f388b2045421a8439139903a6074809b001e082c13282670512063a074c09b001e007c104820b1aae154c34a80fc8137026c1b3809e813703a413280e9012e02140078cdd0136007c14980f304e2047a079c0e9001e007c04d8cdd012e03cc14985530eca13bc08fc0d50bf60c22079c3d901a903a6079801f001e027c715834d06ca0a4c133828919ba0fac4a480e903a208340f18cb7117e25dc4b5840111d2264a074ccdd001e0ca407440d592ee0d3c06a40f381e609ac2de8e2b0aa61c2429381bc81fb070c45d40e592d6118c07186170b2a05a42e382c481ab25dc4ae894905c2263200fc00f052a007a046c1e1009d007e046846d001e04b403e807700f608241058d5701aa0994144811b07da0fac0c784d709d2073c072834d012a154422481df0352047c1ad8217037e007c0918325079a0edc2c8841501f9047e23683eb07da0f1417183b70e5610540b6878b08e21b5c381811f021903960078265023601dc436848d0aaa037c655808304e203920dfc0a10046115426141a99a560f0401383c700260edc3048160831f0fac007807b00ee01f42ab85d51b2e074c0bc804b05c60f34192858e825b0234132808d025a027c1b2800f03a2083465b86971c56073c6a484f109ae11b41f5829303c6013c45f8591111e03f6236810d1bde03f2096c08d01aa09940078329011a11b41f58cdd01d3154c04f83651c56003c04b81a903a6)))) (q (q (ReplayFast.packedGroup 6 0x5e417f81b9091e02dc68982bf0239028e30780211ad500b603a821b05c6085a013c2e3009a06fa00cc0a3007205dc00e8019004e00b41db826708f607f404e402d804e006400e826708f60fb2013c0190146082c01c81cb02ee00741a68095004e0edc05b826704ba39c4016835b00ea363c171816f019a0d8c2ff80010775033600e83ea805b347427a8174804f028c00c8d21090611fc105803902ee099c04a801d01ea0d8c1f48e7106b6009c02d82e301d201d406640198032028c6908483041600e40a3829904ba0b4c00e809504823474331817500fe03e402f81f908ae0f3c22a40198146082c01c8019175634c408d83b7027a025405b8297051a0bb42c683c50059046e051820b0072046c09ec86d052e05d208dc0a3012a00646908483041600e400e811b06c639c41ad813500b603a414b80cd90520334093c0010bfd046e00e84da80b70f1429840198146082c01c81470bea01fc02d809d014600e4105807f039638947388d2109020074007835b04ba00641e5804f003e14e42ff40a3814638ac08d81270779046e7158e551be6025c66e825d04ce028c0e5813d02360edc66f83bd079e06340428299034607e40cf418d810a05dc0c682e5033f0bc419d411b9c56395408d4081803a003c08688ff11fa23c40408812827b025c0428e2b1caa37cc15c82f106760ef208dcdf3013e04160078dda81eb00741f640d1840213ba051c2670145033671d85008147027c715801d07d20fb41b18097010a11e419d857d07aa09c41c280f480bb26142888988803b003c197821d0146007402e810501a203343928d0508520262082c01d03ca0874082807d0146017407d800f027a08d408d8df3069e009c13483d7078211fc24481e30cda34644ef81e9071a067c126421d814630820f2c0a3013d071e2dd8e7881470414051801d012a08d2081c1cb1a35028e0f281c703ca040c05141e5803a003c04b8e2b05f1071e0e3801d019a034400782eb044605140de41c7803a033406881c68147007406680d1038e028c1fa83f0838f007403e832905d5068e04281e5043a122424885a10345067e044826282c30714305414d810a0532099c3811b4d04261bf81c680d30d2c034824302c10076134801c80cb16d41a584a700d2042200ec065003a017414a8132803b01940cf820b003a04146f98465001e099427c806504be0a542a381c3021a22f445988c1115e07ec290836a833f0ef41eb809704be0cec1fe84ee803b019400e820b1c55007602e801d0f6e0d8c007826509f2041c03282951baa067a00ec15f001e099427c810700ca0174123801d19da11e414a819f85ea055c0cf42f589f2030c45a89851312087e2888d86803b003c132815f048e0f5c02e81070f6e11e400e80e9021a22d44c2897f12e2087c063401d82be0072123c00f1cbd064e2708246818719e438d406584d2019408280c3007205d2061c265001e13e406187b719da099412f85470326070c44941938186064c142c0010c45064e132800f09f1030e13280651a36003c13284f900ca0254082825f045e030c0c983631a3a224c0e1849906f61c2a0c9c0c300ca04141ad822f04be003c132805d1a3a13e41b488930326070a061c065001e099427c800101860f5c1b18d1d059217fa061c065020a0d6c117825f001e0994083805d1a3a13e41b480c303272cf4021849907e610142fe40c387c600040e185ff078222d40ab870e80d7043447e88fb147621aa032c06507c20ef2032c3bd07ae027c23c800f04ca13e404b808b01123954715805d001e01ac0c981950016030c032830880d7017404b808905ea070c142806b06110a1600781f3049a0a1217ac097011238ac12f8546850b226442e83e7158903260648160850717c40b040c9850a03220ecc1d91a05007605b801c8487102417a401d8a62192400e41e388fe10fa084c40903c5019e03382830a82090a02ec00f07be099427c810507b201741e9813d06b6042202ec25f00b902f61b383ae80bb0f4c02e800f017a21b43db832f02130d3c61040bd852a0f64036820b0412003c04a834d051209941ee8421065e0da408482490742070c02182a7081202f202ec05d02c60f641e9815f069e0254007832f184101761ec838700ba1082118c5f304610e1e1e98421020a0f7c1c3819703de122424885a108790e1e13283d91ac6003c1ef84f90802001c38581c3070d100603f83d885ef074c4bd82f687fb122424885a10401093671785a904990fd60bb82ea858b0b141858c3287e3074c0bc82ea87cf0f9c626831919210f9e18e831b188d0f661ee83bd801e08da1ddc8f511f223c417088e2875f2214217899e83cf365469481e70bb2102a1d1ce2b19ba151a1d0c8bb0c7e21821cac8a911aa231c17088ca871b321c6448c8516ee2c7c1d78bd4870f055c1c1c12b11250dfe0e48bdc86fb0c5c1818b1686f71a4421e437991ea238c47d88e911e50db6024840c81b700dc06d40bd83661a5468980bc86cf10b41b6435781b6367c1ab40df88da037a08cc15f02310876282821c82f713240bd42df82f20b7a1b2c20909a1008e06980cf00450d5e05683cc843b0874152423d8c3a151205ac0b50479010e59e863900850d561d6862c82cf0f141e1816686a30f241f5434f9be615aa040c4e101010156015805481e7) (q (ReplayFast.packedGroup 6 0xcc63c80e30242082c14c40e38072038c3d9820b02e9038e29a8c7881bb11646e8853481b30ec411d85f1054500ce28b8c6d186612ac18b8c7901ae2ffc0008b1916e6071401981870cba1bac0078c81004e203404288bd075214443288c7481af00dc04cc143003a0bec04c40d38952156c1cf8dcd02a1033e0bc856c819b0b6c0c840bf9b560fdc24883d5016e0e3a059c331020902be1da8107038e036202dc56500b502b60a18037194d02661d980d6811b126403e8d1d19b902163b48860810310e40aa407d8c1a059403e407586c60fb2035c12910d501261fb8772808312dc0e88562807722b46fe40298eaa0df458583071609005600783688013028c1d14005803a39b4002847b003a00b4715800508f6007400483630016025c04280490675002e1d68d9e800b0074002802d002a16ec2da85bd04c200141a680090182007466e809702be058c045800b07a20d5c06c806b020204e40f980408017030400e800f069e0e5415e85ff0002010414a880d118a002c2e2867f0bc6238200ac005001200741f583ed04d60d5407b801519ba1b0c1c5817d007637e200ac01d012a00a41ad4005803a003c676800509f20fac61083510d86002400e826b071605f40588df9061e0e5c04c40058012007413085bd00ea0f446108081002a004c219809900220012040c01d0592022c6828449026e0d1203ac5bd04c2030400e80d905260a14020c01d001e202c44f8895113a038c005403b803a0024067830f005a025a005c35f00810026005801d006e38ac72a8df301b236f401b8009075a15f2005c29701a6002c00bc2670b160062005c00f007600dc046800b002e13e40e140179c56025c66e80dd091213bc0b080168017023401b803b0526020404b800b000e051403a849901a20c2203ac00f052e047c00e826b1c5639546f98cdd051601d411581f304b6228445185910225023601b803b0526098414583a300ea07cc1a48892810300dc069803b19ba00740078e6d05160a4c03a81f311ce2264490822d037901f612c81b280eb395404b8089034101ce0438342805b0504188402784ce0066013802d0031008e07181690c3a137200cc01900e6008c01d8ca90902009c72a8e2b007a13bc00e8e6d061101ce0e9819d004e3954715802304ba033401e402380320074011806b85260362011c023001e009c11b4023804e0064035801d1c56395401e80850652021c0118d23016639b4042832b1c5615f2035c0271c56395401e808719ba0cac00781d3041a0534348804f04b2123a026c92109c2248a013c019003a050406c86470ad20c3418880b3015e02b41058289052a37cc11c80270282007432380af016610cc186800f0cda34ac736836d045209ba013cdf319da097400e81d301ea16046898e6d06d9006600c802704ce00b604b83bd001e0cfc277833a804f009c00c81cf03a2003c133825d067e00b414b828d1b0238d4026806b0f6e21b46f9866d03d221ac47e842f010101ae007833f1b02198c036801d07da0fac15c858d07920a04035404d801e0e04146833f1b020a5c331864302f60b3c026847b0626105414080e906f1013623c8bab05da0d1c1c7831f050223da016c00f04ce0cfc1c08341005a01343db886d013a33b416b8df3054a34ac33681e91206106c61e85e501010136007809506d2090417b806d003a0fac026821b053207e422a822902b601aa016c00f04ce0cfc321817b005a027423d8ced054a051c16782990cc608540fc8457079e0a0407483ba805b190c0078267067e31bc1c08341012a0d34321817b08f201cc03c80751b1e00b41dd8001024501ce23c82990cc61a841a3838f063e23dc0da8001050d009e104807d00ee01ec00c81cf03a206ec00e800f0b7a01cc1c0825d052a0a2411f808d07da0fac17180270f6e0274273830e804f003c0138368811b003c1c0823f052a01cc71a807d00f6190c167810f0f6e21b404e847b061e02fc1d480fd0119043e007833f00ee190c17982951c6a01f4036801d08f2043c0a78123079e0472091c2d10e69043e04a800f059e0a5403e806d003a043c1f48167063e04764148989130a21ec4b38511023718646c4410f88f20d3400782cf067e01dc179838103b201f40f584d7079e0784027810d0b7e0074007824516c2061432d867501ce043c08d882710560b84411411b8a460a7c30e87770b2a19945b882110dfe289c371410f821e201421c8834821f148c30e87770cca35941088317060e2f0207ec38508ad02361c882b5011903e6303881a804f025401340f58f6e33b419340e991fe0d4c47a40198106006467683211841019e1298066811f0e2c07b806780ce00f2041c0830032074c1908cdd0146135413c808f04060cf41ad40cd823207cc05ac0b50219020e041825d04ce00640e9819d021a049c05ac01d001e23c447f86651025020e12e801903a6020c7158cdd012e011c0a6848e810701f404a806d052a0974133801903a6067414480b5097603e4041801d069a04341928323021e03d2041c363012a01f414a826703a6067423c80cd0026011c0d5812301fa03a404185fe81fb0074007831f076e255c41489850cca043207cc20902f206940518d6b01fa0bfc30884cc81eb0074007810d017a0c9431d882f133619944ae40e9880e0f0c2928406819b) (ReplayFast.packedGroup 6 0xc0c52b4025805e00944f0403588be11741d483f7138d009601789f3001a0c0c4f482d501662792006c02f01060a840248025006a0a4415983a7015a003201ac39b05650096159804901060a7401782a100c20aac012806d0521009601a802480c3012401782a100c20a72036c30305360fdc0c08cf880c300e4181829b00af01841058cd480930a741568317056500be017829d06360aca017c0a50636036405b8083014a12a422f846108ba28f4017804914860aa42ad836f0d721ac431586670c4e01b400a83311472033c50e808f0ee61fbc4e88a231b9613fc02b847d041e12f425f81b3039a292a047c0d9147a01b404180a5009200541988333016e0c74523802f07fe023c2218a21003a0372047c46108ba023c4eb8511001e2752047ca3914860dbc35886271b96033c50e80470856024a036c0a5063a11e45234049814a012418e8a468093036451e80b708be11741fb84790752271a017c0d9147a02dc052808314160c74523802f14860fdc02480cb146901260418a0b014a02dc06c8a3d005e290c18e8a4719a2197437583f703fe01b422f846108ba105c288804913b227241e789d280930fdc024820d011d00be0178025804a0dba06cc30b014902de1c98083014a02dc23c801501b203fc521839f13ee029423c801501860cd4199813b0936051406e40ff81860cd419640fb800228aa06cc31b0149033e2318461077d02de05b80a50636291a061c30b063628f205bc31d014b293c16a8a67060a29ec059809986322a3a049c2d91495023e231845f08ba24641b0892e811b0f0406c408395320a3c529830314fe0b54535831701662a4a03cccdd15e501d630786bb094501760ac8764809b10c407e4029813e020c04e401792860074414800f0112008c00b8ced012e01b40268289052a0a4c1048249044a1aec014858510f626244b3805d023500a60828028809b01340448267012e028c1308b6f1ce201be02384ce809b022413380971ac6028c1308023001e001c03d8079099e10dc6b6801f051a013404285bd0131013657f8ae7023d008e00e806f006e025a00bc01d10520774011808d0112025c03b807b022e0a24026858b003a005c135808501f60ba417f896f016e0ba4044809700da33b400e811d014a09640d78075021e0fa2046c023009a022400e800f012e005c135808d086e08847128d8f0a3e007c0478585010a25fc04c805d021a135c163408d8112025c00b8ced001e007412b81ad035e08bc06782bb0b0a000443d805d1312152c21c8109130501360268575052a007414b82bb0002003c2c2828d0112025c6768073004e028c6b6808d02ca013c28f887b022a260c6e7811d0bfd013614a801d052e0aec0078585051a022404b8ced00e6028c6b68165020614540498717009a36046e781330295024e00e82bb00023062026c7171b02089407f851f025a260a011c093001e2614044800f02420a5c0618001003e013443589231ad610dc011844b120d030e00780c302662bf457f85150099030e007811d15fa009c061412191ee00042c5811d1c8e2bf208ec00f004e13e2049c2950b161cec0078093004e13e42804113837613e4053406380c61dc2063c89b113e225c06388a0821f043c1e6803d0a5e0b2a087c1630821042623c8c12820f003c33641018aea009a07cc27309c20d7c07c40fd8daa33c436986830de903ee0d682091c6903a635d80dc81c71aec19880d9057e0cf409a40d98662093a066c1ef044e0bba065c3a90839029e04c81c90382029c052831b175d029e04c81c903822e62052c099038606ec6b18aae8133070c0dd8099014a358c55d40a581322e1c18d8c1681330b745c3400b820e002a041c1eb00b601fe01c819b004e346a02dc1eb00b61a1c2448001012a119a02dc095019a07a202ac4790762015400e83e480ab041419b847907620f241e38df30506375201dc3c11b7500ce01c82071b0500c623c814700b5009625686b90d5e198437c80e90315000e04184ad02fe00cc1818003004a00dc586803b189e00c40c5865d0dd6007403d8079004e0424435880b018a040444c403b80660c0c07182fd0006007403d8bed0002204c1d88575187611e42dd80a5021a00ec4c1400380660c0c001803180022fb2001c00300660c0c03f8c4f05fa30ec071847900b5000e04184ad00660c0c015818b00fe0bf461d80e302862c345f68c4f0056197c31b8099024a071432f8631189e11e4052803100060152052c39301f617ba04cc1250196029c0528c43183603640fb407f81c6051c0198303010615d40bf809900fe017c01381090705026601983030106038c17e8c3b01322c3407e857502fe07ac345865d0dd6009c08488b50203020c019830305fa30ec07184ad08f20ea462180d30ca20fbc6f640fd8726351423c814708a60fec00e835b078a0f9204cc03306060bf461d809901c503d602f8147041201fa074c51b0ca1038e0198303060e311a041c03306060c1c62380330606020c5b140d9889e111c20e408380660c0c1858ac705fa30ec0a38de90416198c00e8d230106358a019c033058a2b5a019c01d0065016e2fb823a806730cc28b8c6d062e31e406b8b19012a016c0a3803280b70e4c1d3839d190231d42b2805b035100ce28b8c6d18660c5c63c847905aa041462b833701b2))) (q (q (ReplayFast.packedGroup 6 0x5740378e1505160a342dd801d0002003c40688bd10c223042898b5715fe2f8460c805102e206240628d9d0af50056066823500e600a2009c00d002207ac0078e5519ba018c0f7826d00ba2b842538156801b003404f8013001b07ac00684d703a6004412e8119012e017c2b8802704ce0054010843d06ea05942d0401583d60044133800d04ba135c0e98119004e025c02f8571003a00ac72183ed002a0eac0f3877306960f241e380c91be500ae1e7837506c900361338027001a00cc570400d804e00440f5805b001a017c133825d03760004010803303a6305c5aa8bdf0ae20594015843d06ea17b42d083650cae0ee41c986af06e60f0c6064033801e006a008c00f0022009c12e8267006604ac00dc01b0466077a019c4d703a603cc16c81528023003c00884f902ae04aa008c1f300b602740f582610012003c003801504920042018c8bd00a620c2017c04d01a900960008025002e224a012c025003e000440a8437003a35ac044844b04d50096000800f11fd008e1af8b94801300242de80a6801306ec13d800902ba057c01184cf074608d468e402382be05743078063044900260dd8547001201ba00bc1bb002e16f4053802304c22cf400f8025034e06cc2a3807d0912057c034402580860a3401282490366151c25c82a6804b142c0cb827f00dd008e13085bd014e005c0dd80430046059414a82891a2610240048546804706ec2de8017014e06cc29b81b70af22cf40328046802f003c01180a7004a09840dd83a30052011400a83db06fe0ac410c80168053133c05181b0804b06ec01180a704c2358c03c4023837638c200dc00f056e0092003c01b0526224c000800f117a0a5c4608619023e00a41458a31069a0d8c45888b30b8e084c2908007114a108c2c88cdd1172028c03a804e8037003c45e80230c8622cc290801a8047008c14a88930002003c2e9831306c601cc28c8e310bfd008e14a88b9005e008c452402f90c222e4212800f117a224c28a8001021233b2011c00f117a21840888425052a224c0388515003a20340b481310c9619ac07881d7051a22c200dc861118210e400788bd0a22186400e880d02d2006c44982891162055409786430e2a02140fd86f307b6055c2a2401b90c2230421c800f117a14440388001157a04246b1801380b60272008c8bb00260a5c460842d0021004e45d88bd114a148c43081151126004c14a88c0802722f445d88a50a46218408a88930bc2144414481f4802322f4310835d08de1b6437988a50dfa0a4c449400d80ce02e2003c00709f5002e2b780078016003400384b5099200ba006c01104ea003400d8a62801b004453383171471002e008800b006a28e2005c00b000e00cc2dd82b31496282c00680af148e27dc0098a4300461ae4330803080270034003856507560f0401d808d0712004c05d869301520b32019c03305ba0aba019c00d05ba00ca01ac2dd00222994157800d00672a3418b8a948017002c6f48006806303ec366401b8062001a008c01100360b54049401b800e0eac6e0401180220b54521401185aa001c00d89f7076a004200dc01b05aa00cc1b840318062002a00dc2d5000e0acc0058393002227dc1cc8031148d004616a801b002200ce3588627000e118c230803f05b20b0452584bd096a00be2db800f09e5006e0608a350162007400580db13ed002e017800b00360c1418d8a7a805f00cc01780350662006c005831b05aa299a01ac02f002a11e401740338036002c18d8098805f002c00d831b0539008e1cc83708037002c00d8a4f0046041415940238016030c1598363003a001c19983b11c8603b42f882c28037291c18e8a4e8023157c05583768017002c4f689f3062e2782005c00b13ca0a84006c055000d002e16a89e0800f006c00e8007005e00444f08a4f148e27dc01b8023001a002c521400d81061794006845f08ba0dbc35986cf087604941884023800e006c008800d005e27844fb80950726008a00dc00f000e020c0088a4f148e0e940138a2b0036292c012c5bd0239006e230845d0a7a072446f88d1079e235a008c00d0022025416a801b06060c5c53980e314c5006e0068a8f14ce0c040718a7a802300bc4f9831713d9001e01281470066003401280d713ee11e40418a4f0952117c00880070072282c00d84590bc200d432b865b0d1a1abc3748151148602fc51e84fd00b2288c51580010a3a14f45258da1020a18e43e3807b118500d6019808308ea0714515401b8066003401280d713ee020c01c8a0b149e117c1d480d314850046019800d004a035c4fb808308be00441d48a4302a21ae435986610d3603d45118059147a33a40f5820b0d16282a008c01d001a11e422984590ba600cc01280350082004400d80a108c2117436e807714560f1400089268083003423c8459062a009201ac00d004a11e40744033804a003406b8025001a00cc059803505aa27ea01ac2d5001a02cc041845f14ce00d40698a0f0072015a019c025001a11e4041845f00660c0c4ff82d505ba0e9c52b8a77009229c4069804114250126230845d07520f044e14033801a041423c808308be281c53d82d505ba299c54a8339066e132413c813f003a037451983a900022a2c0a886b90d66198434d868b00b228640198a28806b003423c808313f6297c53383a7006a) (ReplayFast.packedGroup 5 0x121c633847904a9002600083bd012e021c04f83630596146423f85f3004e0652002c001077a027c0488025003e099c0f6802680070a540078267004e081468f400180060d3404e800300020024133800502be02240084009869a003c04e808b03f50006001834d00020a5400781bb013e33b404e87b700f6022c0438107051211ec71881db0386066412880290496063c18783f901dd000e005800d0a2200340008289000600240058013000a00544b58293021a138430c8295003202f46cd4015821a138400a85111b0e001a00ac10d0512186412e801b0a22186400c8014803711dc4a940158b8e00542f440198e261c5438186f303e2181c11e401384ce0024001801300a622ea009c2670012014c003400d8012000414a800d04ce004a006c00b0012000414a8005021a1874270801304ba11dc4b1400b80020a5400789a30012002c0008293001e0a24440810d12da171c02988bd04ba257c2ca8439001a00562ba8018801b185c52e85ea8017003c13380531179002600e800f1062000414a801d0012099c1498289101a20d400b801d0a22152437786fb104a0204402400980020a54004825d05260a24005801d1069002e08685110c3200744128805104610e42ca810b02aa0754386800b0a3e148c6b5881c8013003c27c801d00020a5441a8157043e2032001c001052a0074007800300120434418883506be138400640098006043400a835901c21b5c33e801b09c2002200dc003001e001400d825d12be35e46bf401b803a003c018401580020a54007800301be0d6468386d70e06014c007810d134623040808192801b0384004c5110135000e00082890526099c14a801d001e000c4188835100a20941af8183086205ac07e400382da000c0118009001a0134009c0531181003602988608013014c4584003910225b401789a280030004001826704c200244494003800a00040018013001a09740e9819d01690036012800c800700040028003002700747204005801e006c08e400380060004007809f1c56337423c8011004a09340028afd157630440a4806a8023097400c81d305ce08c42c040038022007401680950c860004007801304ba074c02584a10bfe14042a18c671cae196c33a80e501ce14f4107800305be0afc0b94013804a09345f68c29018d004623d8dc3004e0094311400d803a003c44e880b1142227c0b680f880030004008801300be016c00681eb003a09ac00a8e150d8a112a00ac01103d6004c02d801d000200341358021001e13e413e828d007a095c07b80a7023e09dc6334001801a0044009805b00be07ac2d182610012001401080eb002a)) (q (ReplayFast.packedGroup 1 0x2440008005077a027c1b18cdd0006001c0008005077a027c1b1800f19ba025c0018017022601f4068833a800b000403f8001077a027c39980050012) (ReplayFast.packedGroup 0 0x2001410583bd013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24210 : (runProg 6 (evenMask 217) (s24210,get4 s24210 0) p24210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h36 h38 h68 h72 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s24210 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4720,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1100 u30 30),Z6140,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2331,(R (R Z7544 u88 88) u118 118),Z2331,Z2331⟩,(R u63 Z3235 63)⟩,⟨⟨Z300,(R (R Z5112 u26 26) u90 90),Z300,Z300⟩,⟨(R u94 Z1483 94),Z6631,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2526 113),Z7816,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3579⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5338 u26 26) u90 90),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u38 Z1929 38),(R Z7094 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u49 Z2719 49),Z3859⟩,⟨⟨Z876,(R (R Z5567 u26 26) u90 90),Z876,Z876⟩,⟨Z2116,(R Z7292 u118 118),Z2116,Z2116⟩,Z3002,Z4324⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4965,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6284,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2354,(R Z7734 u98 98),Z2354,Z2354⟩,(R u63 Z3272 63)⟩,⟨⟨Z406,Z5206,Z406,Z406⟩,⟨Z1659,(R Z6903 u88 88),Z1659,Z1659⟩,(R u49 Z2542 49),Z3677⟩,⟨⟨(R u79 Z660 79),Z5400,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1948 38),Z7159,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u63 Z2814 63),Z3883⟩,⟨⟨Z935,(R (R Z5584 u26 26) u90 90),Z935,Z935⟩,⟨Z2153,(R Z7368 u118 118),Z2153,Z2153⟩,Z3068,(R (R Z4405 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5032,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1285 u90 90),(R Z6543 u98 98),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2378,(R Z7755 u98 98),Z2378,Z2378⟩,Z3437⟩,⟨⟨Z459,(R (R Z5234 u26 26) u90 90),Z459,Z459⟩,⟨Z1791,(R Z6993 u98 98),Z1791,Z1791⟩,(R u49 Z2598 49),Z3721⟩,⟨⟨(R u94 Z714 94),(R (R Z5423 u26 26) u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2022,Z7193,Z2022,Z2022⟩,Z2875,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u4 Z976 4),Z5834,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u108 Z2217 108),(R Z7445 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3125 63),Z4448⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5059 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z6580,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7781,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨Z512,Z5311,Z512,Z512⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z7034 u118 118),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,(R u36 Z2664 36),Z3765⟩,⟨⟨(R u79 Z750 79),(R (R Z5519 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2064,(R Z7253 u98 98),Z2064,Z2064⟩,(R u113 Z2940 113),Z4232⟩,⟨⟨Z1070,(R Z6063 u98 98),Z1070,Z1070⟩,⟨(R u108 Z2287 108),(R (R Z7499 u88 88) u118 118),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3177,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4920,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1110 94),(R Z6164 u118 118),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2341,(R (R Z7550 u88 88) u118 118),Z2341,Z2341⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5167,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6651,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2530 113),Z7831,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩,⟨⟨Z618,Z5346,Z618,Z618⟩,⟨(R u38 Z1933 38),(R Z7131 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u113 Z2744 113),Z3866⟩,⟨⟨(R Z888 u26 26),(R (R Z5571 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2130,(R Z7313 u88 88),Z2130,Z2130⟩,(R Z3013 u90 90),Z4360⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4972 u26 26) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1183,(R Z6343 u118 118),Z1183,Z1183⟩,⟨Z2360,(R (R Z7739 u98 98) u118 118),Z2360,Z2360⟩,Z3323⟩,⟨⟨(R u1 Z423 1),Z5218,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6914,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2546 49),Z3684⟩,⟨⟨Z689,Z5405,Z689,Z689⟩,⟨Z1990,Z7169,Z1990,Z1990⟩,(R u127 Z2837 127),Z4064⟩,⟨⟨Z951,Z5628,Z951,Z951⟩,⟨(R u108 Z2163 108),Z7382,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R (R Z3095 u28 28) u44 44),(R (R Z4409 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5044,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,(R Z6556 u98 98),Z1357,Z1357⟩,⟨Z2386,(R (R Z7764 u98 98) u118 118),Z2386,Z2386⟩,Z3454⟩,⟨⟨(R Z483 u26 26),Z5246,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1813 u100 100),(R (R Z6999 u98 98) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2623 113),Z3735⟩,⟨⟨(R Z719 u80 80),(R (R Z5427 u26 26) u90 90),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2028,(R Z7200 u118 118),Z2028,Z2028⟩,Z2882,Z4168⟩,⟨⟨(R u4 Z989 4),Z5844,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u108 Z2224 108),(R (R Z7451 u98 98) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3137 63),Z4484⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5073,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z6596 u118 118),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7795,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3528⟩,⟨⟨(R u79 Z539 79),Z5323,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1897,Z7050,Z1897,Z1897⟩,Z2680,Z3813⟩,⟨⟨(R u15 Z759 15),(R (R Z5527 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7257,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u113 Z2952 113),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z1075,Z6071,Z1075,Z1075⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z7525 u88 88) u98 98),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R Z3199 u30 30),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4936,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z6200,Z1130,Z1130⟩,⟨Z2345,(R Z7561 u88 88),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z344 79),Z5193,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1536 94),(R Z6696 u118 118),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2534 113),(R Z7849 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3652⟩,⟨⟨(R u15 Z622 15),Z5351,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1937 38),(R Z7136 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u38 Z2767 38),Z3875⟩,⟨⟨Z906,(R (R Z5575 u26 26) u90 90),Z906,Z906⟩,⟨Z2135,(R Z7354 u98 98),Z2135,Z2135⟩,Z3018,(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4976 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R Z6393 u88 88) u118 118),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2364,(R Z7744 u98 98),Z2364,Z2364⟩,Z3357⟩,⟨⟨(R u65 Z440 65),(R (R Z5223 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z6932 u88 88),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,(R u49 Z2550 49),Z3699⟩,⟨⟨(R Z695 u30 30),Z5411,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2004,(R Z7174 u88 88),Z2004,Z2004⟩,(R u127 Z2847 127),Z4104⟩,⟨⟨Z964,Z5819,Z964,Z964⟩,⟨(R u108 Z2174 108),Z7396,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3105 108),(R (R Z4413 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z5050,(R u36 (R u4 Z156 4) 36),(R u36 (R u4 Z156 4) 36)⟩,⟨(R u92 Z1369 92),(R (R Z6564 u98 98) u118 118),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2395 u102 102),(R (R Z7768 u98 98) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3460⟩,⟨⟨Z496,Z5295,Z496,Z496⟩,⟨(R u36 Z1819 36),Z7009,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2634 113),Z3756⟩,⟨⟨(R u15 Z730 15),Z5505,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z2032 38),(R Z7208 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z2891,(R (R Z4197 u26 26) u90 90)⟩,⟨⟨(R u92 Z1011 92),Z5853,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R u108 Z2271 108),Z7464,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3152 127),Z4512⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5088 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1468 u30 30),Z6607,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2476 u44 44),Z7802,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3545⟩,⟨⟨(R u79 Z551 79),(R (R Z5327 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1919 u102 102),Z7062,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2691,Z3828⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5559 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2105,Z7268,Z2105,Z2105⟩,(R u113 Z2958 113),Z4298⟩,⟨⟨Z1080,Z6092,Z1080,Z1080⟩,⟨Z2300,(R (R Z7530 u88 88) u98 98),Z2300,Z2300⟩,Z3209,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z6227 u118 118),Z1167,Z1167⟩,⟨(R u38 Z2350 38),(R (R Z7566 u88 88) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z5201,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z6711 u118 118),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,(R u113 Z2538 113),Z3661⟩,⟨⟨(R u79 Z647 79),Z5392,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1942 38),Z7149,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z2771,Z3879⟩,⟨⟨(R Z914 u90 90),(R (R Z5580 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2143,(R Z7359 u98 98),Z2143,Z2143⟩,(R u127 Z3050 127),(R (R Z4395 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1260 u26 26),(R Z6535 u98 98),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2368 38),(R Z7750 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3420⟩,⟨⟨(R u65 Z449 65),(R (R Z5230 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1770 36),(R Z6955 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u113 Z2576 113),Z3706⟩,⟨⟨(R u94 Z703 94),Z5415,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2010,Z7185,Z2010,Z2010⟩,Z2855,Z4132⟩,⟨⟨Z969,Z5827,Z969,Z969⟩,⟨Z2189,(R Z7407 u88 88),Z2189,Z2189⟩,(R u92 Z3112 92),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5055,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1376 92),Z6572,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2400 u102 102),(R Z7774 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3489⟩,⟨⟨(R Z508 u90 90),Z5302,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u36 (R u4 Z1828 4) 36),(R Z7014 u118 118),(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,(R u36 Z2653 36),Z3761⟩,⟨⟨(R u15 Z737 15),(R (R Z5515 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z7214 u88 88),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,Z2912,Z4202⟩,⟨⟨Z1046,Z5863,Z1046,Z1046⟩,⟨(R u108 Z2278 108),Z7473,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3164 127),Z4636⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z5107 u26 26) u90 90),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u94 Z1479 94),Z6620,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u108 Z2491 108),Z7812,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3561⟩,⟨⟨Z562,(R (R Z5334 u26 26) u90 90),Z562,Z562⟩,⟨(R u38 Z1925 38),(R Z7089 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z2698 u100 100),Z3842⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5563 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,(R Z7276 u118 118),Z2110,Z2110⟩,Z2977,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z1088,(R Z6132 u98 98),Z1088,Z1088⟩,⟨Z2327,(R (R Z7537 u88 88) u118 118),Z2327,Z2327⟩,(R (R Z3224 u118 118) u128 128),Z4710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1101 u30 30),Z6143,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2338,(R Z7545 u88 88),Z2338,Z2338⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5113 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,Z6639,Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z7817 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589⟩,⟨⟨(R u108 Z595 108),(R (R Z5339 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u38 Z1930 38),(R Z7128 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u113 Z2738 113),Z3860⟩,⟨⟨Z877,(R (R Z5568 u26 26) u90 90),Z877,Z877⟩,⟨Z2121,(R Z7293 u88 88),Z2121,Z2121⟩,Z3005,Z4340⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4966 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6311 u98 98),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u38 Z2356 38),(R Z7735 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3317⟩,⟨⟨(R u1 Z411 1),Z5207,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6907 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2543 49),Z3680⟩,⟨⟨Z669,Z5401,Z669,Z669⟩,⟨(R u38 Z1950 38),Z7162,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u63 Z2815 63),Z3884⟩,⟨⟨Z940,(R (R Z5585 u26 26) u90 90),Z940,Z940⟩,⟨Z2154,Z7370,Z2154,Z2154⟩,Z3071,(R (R Z4406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5033,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1286 u90 90),(R Z6547 u98 98),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2380,(R Z7756 u98 98),Z2380,Z2380⟩,Z3439⟩,⟨⟨Z460,Z5235,Z460,Z460⟩,⟨Z1808,(R Z6994 u98 98),Z1808,Z1808⟩,(R u49 Z2610 49),Z3722⟩,⟨⟨Z715,(R (R Z5424 u26 26) u90 90),Z715,Z715⟩,⟨Z2024,Z7195,Z2024,Z2024⟩,Z2878,Z4140⟩,⟨⟨(R u4 Z980 4),Z5839,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u108 Z2218 108),(R Z7446 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3126 63),Z4452⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5060,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1428 92),Z6587,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7792 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R u15 Z518 15),(R (R Z5313 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1871,(R Z7036 u118 118),Z1871,Z1871⟩,(R u36 Z2666 36),Z3771⟩,⟨⟨(R u79 Z751 79),(R (R Z5520 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u72 Z2065 72),(R Z7254 u98 98),(R u72 Z2065 72),(R u72 Z2065 72)⟩,(R u113 Z2943 113),Z4242⟩,⟨⟨Z1071,(R Z6064 u98 98),Z1071,Z1071⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7522 u88 88) u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3189,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4921,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1119 94),(R Z6195 u98 98),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2342,(R Z7553 u88 88),Z2342,Z2342⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5177,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z6667 u118 118),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2531 113),(R Z7832 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨(R u15 Z619 15),Z5348,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 Z1934 38),(R Z7133 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2745 113),Z3868⟩,⟨⟨(R Z889 u26 26),(R (R Z5572 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2131,(R Z7316 u88 88),Z2131,Z2131⟩,(R Z3014 u90 90),(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4973 u26 26) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1186,(R (R Z6363 u88 88) u98 98),Z1186,Z1186⟩,⟨Z2361,(R Z7740 u98 98),Z2361,Z2361⟩,Z3324⟩,⟨⟨(R u1 Z426 1),Z5220,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6915 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2547 49),Z3686⟩,⟨⟨(R Z692 u30 30),Z5406,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1998,(R Z7170 u118 118),Z1998,Z1998⟩,(R u127 Z2840 127),(R (R Z4066 u26 26) u90 90)⟩,⟨⟨Z953,Z5639,Z953,Z953⟩,⟨(R u108 Z2165 108),Z7387,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5047,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1363 u28 28),(R Z6559 u98 98),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2387,(R Z7765 u98 98),Z2387,Z2387⟩,Z3455⟩,⟨⟨(R Z484 u26 26),Z5288,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1814 u100 100),(R Z7000 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2624 113),Z3738⟩,⟨⟨(R u15 Z726 15),(R (R Z5428 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2029,Z7201,Z2029,Z2029⟩,Z2883,Z4172⟩,⟨⟨(R u92 Z998 92),Z5847,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u108 Z2225 108),Z7453,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3139 63),Z4492⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5074 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R Z1444 u90 90) 92),Z6599,(R u92 (R Z1444 u90 90) 92),(R u92 (R Z1444 u90 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7797,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3531⟩,⟨⟨(R u79 Z543 79),Z5324,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1911,(R Z7051 u118 118),Z1911,Z1911⟩,Z2684,Z3823⟩,⟨⟨(R u15 Z762 15),(R (R Z5528 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,Z7258,Z2083,Z2083⟩,(R u113 Z2953 113),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1076,Z6075,Z1076,Z1076⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z7527 u88 88) u98 98),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R Z3200 u30 30),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4938 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,Z6203,Z1153,Z1153⟩,⟨Z2347,(R (R Z7562 u88 88) u118 118),Z2347,Z2347⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5194 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z6699,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2535 113),Z7850,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3653⟩,⟨⟨(R u15 Z634 15),Z5359,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1938 38),Z7142,(R u38 Z1938 38),(R u38 Z1938 38)⟩,Z2768,Z3876⟩,⟨⟨(R Z911 u90 90),(R (R Z5577 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2136,(R Z7355 u98 98),Z2136,Z2136⟩,(R u63 Z3024 63),(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4977 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1207 u8 8) u32 32),(R (R Z6395 u88 88) u118 118),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u38 Z2365 38),(R Z7745 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3372⟩,⟨⟨(R u65 Z441 65),(R (R Z5227 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u38 Z1729 38),(R Z6944 u118 118),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u49 Z2551 49),Z3701⟩,⟨⟨(R Z696 u30 30),Z5412,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2006,(R Z7178 u98 98),Z2006,Z2006⟩,(R u127 Z2849 127),Z4112⟩,⟨⟨Z965,Z5823,Z965,Z965⟩,⟨(R u108 Z2175 108),(R (R Z7401 u88 88) u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u92 Z3106 92),(R (R Z4414 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z5051,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R u92 Z1370 92),(R Z6567 u98 98),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2396 u102 102),Z7769,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3465⟩,⟨⟨Z503,Z5296,Z503,Z503⟩,⟨(R u36 Z1821 36),Z7010,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2635 113),Z3758⟩,⟨⟨(R u15 Z731 15),(R (R Z5509 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z2033 38),(R Z7211 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z5854,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u108 Z2272 108),(R Z7466 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u127 Z3153 127),Z4624⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5098,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1470 u30 30),Z6615,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2477 u44 44),Z7804,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3546⟩,⟨⟨(R u79 Z555 79),(R (R Z5328 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1920 u102 102),Z7067,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2694 u100 100),Z3829⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5560 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,Z7269,Z2107,Z2107⟩,Z2961,Z4300⟩,⟨⟨Z1082,(R Z6095 u118 118),Z1082,Z1082⟩,⟨Z2318,(R Z7532 u88 88),Z2318,Z2318⟩,(R u94 Z3210 94),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4951,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,(R Z6228 u118 118),Z1168,Z1168⟩,⟨Z2351,(R Z7594 u98 98),Z2351,Z2351⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5202,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6891 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2539 113),Z3665⟩,⟨⟨(R u79 Z648 79),Z5393,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1943 38),(R Z7150 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u38 Z2773 38),Z3880⟩,⟨⟨(R Z915 u90 90),(R (R Z5581 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2144,(R (R Z7360 u98 98) u118 118),Z2144,Z2144⟩,(R u127 Z3056 127),(R (R Z4396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,(R Z6536 u98 98),Z1274,Z1274⟩,⟨Z2371,(R Z7751 u98 98),Z2371,Z2371⟩,Z3432⟩,⟨⟨(R u65 Z450 65),(R (R Z5231 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1771 36),(R Z6956 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z2593 u98 98) u118 118),Z3716⟩,⟨⟨Z704,Z5417,Z704,Z704⟩,⟨Z2015,(R Z7186 u118 118),Z2015,Z2015⟩,Z2859,(R (R Z4133 u26 26) u90 90)⟩,⟨⟨Z970,Z5828,Z970,Z970⟩,⟨(R Z2211 u44 44),(R Z7408 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u108 (R u92 Z3113 92) 108),(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5056,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1393 u95 95),Z6575,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z7778,Z2401,Z2401⟩,Z3491⟩,⟨⟨(R Z509 u90 90),Z5304,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z7015,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,(R u36 Z2655 36),Z3762⟩,⟨⟨(R u15 Z741 15),(R (R Z5516 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 (R u36 Z2042 36) 38),(R Z7248 u98 98),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,(R u49 Z2920 49),Z4222⟩,⟨⟨Z1048,Z5870,Z1048,Z1048⟩,⟨(R u108 Z2280 108),Z7485,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3165 127),Z4640⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z5108 u26 26) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u94 Z1480 94),(R Z6623 u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7813 u118 118),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3572⟩,⟨⟨Z565,(R (R Z5335 u26 26) u90 90),Z565,Z565⟩,⟨(R u38 Z1926 38),(R Z7091 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R Z2699 u100 100),Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5564 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2112,Z7277,Z2112,Z2112⟩,(R Z2989 u26 26),(R (R Z4315 u26 26) u90 90)⟩,⟨⟨Z1089,Z6135,Z1089,Z1089⟩,⟨Z2328,(R Z7539 u88 88),Z2328,Z2328⟩,(R u63 Z3232 63),Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4907 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u30 30),Z6144,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2339,(R Z7548 u88 88),Z2339,Z2339⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z5114 u26 26) u90 90),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1493,Z6643,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z7820,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z5344,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u38 Z1931 38),(R Z7129 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u113 Z2739 113),Z3861⟩,⟨⟨(R Z886 u26 26),(R (R Z5569 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2122,(R Z7297 u98 98),Z2122,Z2122⟩,Z3008,Z4348⟩⟩,⟨⟨⟨Z35,(R (R Z4967 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6312 u98 98),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u38 Z2357 38),(R Z7737 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3318⟩,⟨⟨(R u1 Z414 1),(R (R Z5208 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6909,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2544 49),Z3682⟩,⟨⟨Z671,Z5402,Z671,Z671⟩,⟨Z1977,Z7167,Z1977,Z1977⟩,(R u63 Z2826 63),Z3885⟩,⟨⟨Z949,(R (R Z5586 u26 26) u90 90),Z949,Z949⟩,⟨Z2155,(R Z7375 u118 118),Z2155,Z2155⟩,(R Z3092 u44 44),(R (R Z4407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5034,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R Z6548 u98 98),Z1287,Z1287⟩,⟨Z2381,(R Z7758 u98 98),Z2381,Z2381⟩,Z3451⟩,⟨⟨Z472,Z5241,Z472,Z472⟩,⟨Z1809,(R Z6997 u98 98),Z1809,Z1809⟩,(R u113 Z2621 113),Z3724⟩,⟨⟨(R u94 Z716 94),(R (R Z5425 u26 26) u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2025,Z7198,Z2025,Z2025⟩,Z2880,Z4144⟩,⟨⟨(R u4 Z982 4),Z5840,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u108 Z2219 108),(R Z7449 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3127 63),Z4456⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z6591,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7793,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z519 15),Z5315,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 Z1873 38),Z7038,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u36 Z2667 36),Z3773⟩,⟨⟨(R u79 Z755 79),(R (R Z5524 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u72 Z2066 72),(R (R Z7255 u98 98) u118 118),(R u72 Z2066 72),(R u72 Z2066 72)⟩,(R u113 Z2946 113),(R (R Z4257 u26 26) u90 90)⟩,⟨⟨Z1072,Z6067,Z1072,Z1072⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z7523 u88 88) u98 98),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3194,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4923 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6196 u98 98),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2343,(R Z7554 u88 88),Z2343,Z2343⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z340 79),Z5180,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6691,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2532 113),(R Z7838 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3642⟩,⟨⟨(R u15 Z620 15),Z5349,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u38 Z1935 38),(R Z7134 u98 98),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R Z2750 u118 118),Z3873⟩,⟨⟨Z902,(R (R Z5573 u26 26) u90 90),Z902,Z902⟩,⟨Z2133,(R Z7317 u88 88),Z2133,Z2133⟩,(R Z3015 u90 90),(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4974 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1189,(R (R Z6364 u88 88) u98 98),Z1189,Z1189⟩,⟨(R u38 Z2362 38),(R Z7741 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),Z5221,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6916,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2548 49),Z3688⟩,⟨⟨Z693,Z5407,Z693,Z693⟩,⟨Z2001,Z7171,Z2001,Z2001⟩,(R u127 Z2841 127),(R (R Z4068 u26 26) u90 90)⟩,⟨⟨Z960,Z5817,Z960,Z960⟩,⟨(R u108 Z2166 108),Z7394,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5048,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1364 u28 28),(R Z6560 u98 98),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2390,(R (R Z7766 u98 98) u118 118),Z2390,Z2390⟩,Z3456⟩,⟨⟨Z486,Z5289,Z486,Z486⟩,⟨(R Z1815 u100 100),Z7006,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2632 113),Z3739⟩,⟨⟨(R u15 Z727 15),(R (R Z5429 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2030,(R (R Z7205 u88 88) u98 98),Z2030,Z2030⟩,Z2884,Z4188⟩,⟨⟨Z1000,Z5849,Z1000,Z1000⟩,⟨Z2241,Z7458,Z2241,Z2241⟩,(R u63 Z3140 63),Z4496⟩⟩,⟨⟨⟨Z247,Z5075,Z247,Z247⟩,⟨Z1447,Z6600,Z1447,Z1447⟩,⟨Z2454,Z7800,Z2454,Z2454⟩,Z3536⟩,⟨⟨(R u79 Z545 79),Z5325,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1912,(R Z7054 u88 88),Z1912,Z1912⟩,Z2686,Z3826⟩,⟨⟨(R u15 Z765 15),(R (R Z5529 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2084,Z7262,Z2084,Z2084⟩,(R u113 Z2955 113),Z4268⟩,⟨⟨Z1077,Z6087,Z1077,Z1077⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z7528 u88 88) u98 98),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R Z3201 u30 30),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4939,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z6207,Z1154,Z1154⟩,⟨Z2348,(R Z7563 u88 88),Z2348,Z2348⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u72 Z383 72),Z5195,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z6703 u118 118),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2536 113),(R Z7851 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3654⟩,⟨⟨(R u79 Z645 79),Z5361,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1940 38),Z7146,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u38 Z2769 38),Z3877⟩,⟨⟨(R Z912 u90 90),(R (R Z5578 u26 26) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2141,(R Z7356 u98 98),Z2141,Z2141⟩,(R u63 Z3025 63),(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4978 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1208 u8 8) u32 32),(R Z6411 u98 98),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R u38 Z2366 38),(R (R Z7746 u98 98) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3417⟩,⟨⟨(R u65 Z446 65),(R (R Z5228 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u38 Z1730 38),(R (R Z6949 u88 88) u98 98),(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u113 Z2569 113),Z3703⟩,⟨⟨(R Z697 u30 30),Z5413,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2007,Z7179,Z2007,Z2007⟩,(R u127 Z2850 127),Z4116⟩,⟨⟨Z966,Z5824,Z966,Z966⟩,⟨(R u108 Z2178 108),(R Z7402 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 (R u92 Z3107 92) 108),(R (R Z4415 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z5052,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u92 Z1371 92),(R Z6568 u98 98),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2398 u102 102),Z7772,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3467⟩,⟨⟨(R Z506 u90 90),Z5299,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u36 (R u4 Z1822 4) 36),Z7012,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨(R u15 Z732 15),(R (R Z5513 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z2035 36),(R Z7212 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R Z4199 u26 26) u90 90)⟩,⟨⟨Z1023,Z5857,Z1023,Z1023⟩,⟨(R u108 Z2274 108),Z7471,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3162 127),Z4628⟩⟩,⟨⟨⟨(R u72 Z275 72),(R (R Z5102 u26 26) u90 90),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1471 u30 30),Z6616,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2478,Z7805,Z2478,Z2478⟩,Z3547⟩,⟨⟨(R u79 Z556 79),(R (R Z5332 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1922 u102 102),(R Z7080 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2695,Z3830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5561 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R Z7270 u118 118),Z2108,Z2108⟩,Z2965,Z4302⟩,⟨⟨Z1083,(R Z6096 u118 118),Z1083,Z1083⟩,⟨Z2319,(R Z7535 u88 88),Z2319,Z2319⟩,(R u94 Z3213 94),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4952 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1171,(R Z6255 u98 98),Z1171,Z1171⟩,⟨Z2352,Z7629,Z2352,Z2352⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z5204,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6898,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2540 113),Z3672⟩,⟨⟨(R u79 Z657 79),Z5395,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1944 38),Z7151,(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2775,Z3881⟩,⟨⟨Z917,(R (R Z5582 u26 26) u90 90),Z917,Z917⟩,⟨Z2145,(R Z7361 u98 98),Z2145,Z2145⟩,(R u127 Z3062 127),(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5030,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1282 u90 90),(R Z6539 u98 98),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2375,(R (R Z7752 u98 98) u118 118),Z2375,Z2375⟩,Z3433⟩,⟨⟨(R u65 Z452 65),(R (R Z5232 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1772 36),(R (R Z6957 u88 88) u118 118),(R u36 Z1772 36),(R u36 Z1772 36)⟩,Z2594,Z3718⟩,⟨⟨(R u94 Z705 94),(R (R Z5418 u26 26) u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2016,(R Z7188 u88 88),Z2016,Z2016⟩,Z2872,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨Z971,Z5830,Z971,Z971⟩,⟨(R Z2212 u44 44),(R (R Z7409 u88 88) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 (R u92 Z3117 92) 108),Z4424⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5057,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z6576,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7779,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨(R Z510 u90 90),Z5306,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u36 (R u4 Z1834 4) 36),(R Z7020 u118 118),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,Z2658,Z3763⟩,⟨⟨(R u79 Z747 79),(R (R Z5517 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z2044 38),(R Z7249 u98 98),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u49 Z2921 49),Z4224⟩,⟨⟨Z1051,Z5872,Z1051,Z1051⟩,⟨(R u108 Z2281 108),(R Z7486 u118 118),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u127 Z3166 127),Z4648⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5110 u26 26) u90 90),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u94 Z1481 94),(R Z6624 u118 118),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2524 49),Z7814,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u4 Z567 4),(R (R Z5336 u26 26) u90 90),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u38 Z1927 38),(R Z7092 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u49 Z2706 49),Z3854⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5565 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2113,(R Z7288 u118 118),Z2113,Z2113⟩,(R Z2990 u26 26),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨Z1092,Z6136,Z1092,Z1092⟩,⟨Z2329,(R Z7542 u88 88),Z2329,Z2329⟩,(R u63 Z3233 63),Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4919,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R Z6163 u118 118),Z1108,Z1108⟩,⟨Z2340,(R Z7549 u88 88),Z2340,Z2340⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5166,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1499 u95 95),(R Z6647 u118 118),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),(R Z7830 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3595⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5345,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u38 Z1932 38),(R Z7130 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u113 Z2743 113),Z3863⟩,⟨⟨Z887,(R (R Z5570 u26 26) u90 90),Z887,Z887⟩,⟨Z2125,(R (R Z7310 u88 88) u98 98),Z2125,Z2125⟩,Z3012,Z4356⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4971 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6335,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u38 Z2359 38),(R Z7738 u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3320⟩,⟨⟨(R u1 Z415 1),Z5209,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6910,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2545 49),Z3683⟩,⟨⟨Z678,Z5404,Z678,Z678⟩,⟨Z1978,(R Z7168 u118 118),Z1978,Z1978⟩,(R u127 Z2834 127),Z3886⟩,⟨⟨Z950,Z5590,Z950,Z950⟩,⟨Z2156,(R Z7381 u118 118),Z2156,Z2156⟩,(R (R Z3094 u28 28) u44 44),(R (R Z4408 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5035,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z6555 u98 98),Z1355,Z1355⟩,⟨Z2384,(R Z7763 u98 98),Z2384,Z2384⟩,Z3452⟩,⟨⟨(R Z480 u26 26),Z5243,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1812 u100 100),(R Z6998 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2622 113),Z3733⟩,⟨⟨(R u94 Z717 94),(R (R Z5426 u26 26) u90 90),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2027,Z7199,Z2027,Z2027⟩,Z2881,Z4160⟩,⟨⟨(R u4 Z986 4),Z5843,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u108 Z2223 108),(R Z7450 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3128 63),Z4468⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5070,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z6595 u118 118),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7794 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3525⟩,⟨⟨(R u15 Z531 15),Z5320,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1891,(R Z7039 u88 88),Z1891,Z1891⟩,Z2678,Z3774⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5525 u26 26) u90 90),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u72 Z2076 72),(R Z7256 u98 98),(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u113 Z2947 113),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z1074,Z6068,Z1074,Z1074⟩,⟨(R u108 Z2291 108),(R (R Z7524 u88 88) u98 98),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3198,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4933,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z6199,Z1129,Z1129⟩,⟨Z2344,(R Z7556 u88 88),Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z343 79),Z5186,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1535 94),(R Z6695 u118 118),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2533 113),Z7839,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3644⟩,⟨⟨(R u15 Z621 15),Z5350,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1936 38),(R (R Z7135 u98 98) u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u38 Z2761 38),Z3874⟩,⟨⟨Z903,(R (R Z5574 u26 26) u90 90),Z903,Z903⟩,⟨Z2134,(R Z7353 u98 98),Z2134,Z2134⟩,(R Z3017 u90 90),(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4975 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,(R Z6368 u88 88),Z1195,Z1195⟩,⟨(R u38 Z2363 38),(R Z7742 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3352⟩,⟨⟨(R u65 Z437 65),(R (R Z5222 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6929,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2549 49),Z3697⟩,⟨⟨(R Z694 u30 30),Z5408,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2002,Z7173,Z2002,Z2002⟩,(R u127 Z2846 127),Z4092⟩,⟨⟨Z961,Z5818,Z961,Z961⟩,⟨Z2169,(R Z7395 u118 118),Z2169,Z2169⟩,(R u108 Z3100 108),(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z5049,(R u36 (R u4 Z151 4) 36),(R u36 (R u4 Z151 4) 36)⟩,⟨(R Z1366 u28 28),(R (R Z6563 u98 98) u118 118),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2393,(R Z7767 u98 98),Z2393,Z2393⟩,Z3458⟩,⟨⟨Z492,Z5291,Z492,Z492⟩,⟨Z1817,(R Z7007 u118 118),Z1817,Z1817⟩,(R u113 Z2633 113),Z3745⟩,⟨⟨(R u15 Z728 15),(R (R Z5430 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 (R u36 Z2031 36) 38),(R Z7206 u88 88),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,Z2885,Z4190⟩,⟨⟨(R u92 Z1005 92),Z5850,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u108 Z2269 108),(R Z7459 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3151 127),Z4500⟩⟩,⟨⟨⟨(R u38 Z257 38),Z5086,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1465,Z6603,Z1465,Z1465⟩,⟨(R Z2475 u44 44),(R Z7801 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3542⟩,⟨⟨(R u79 Z550 79),Z5326,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1918 u102 102),(R Z7058 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2688,Z3827⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5530 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2104,(R Z7263 u118 118),Z2104,Z2104⟩,(R u113 Z2956 113),Z4296⟩,⟨⟨Z1079,Z6088,Z1079,Z1079⟩,⟨Z2295,(R (R (R Z7529 u88 88) u98 98) u118 118),Z2295,Z2295⟩,(R Z3203 u30 30),Z4693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4948,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,Z6220,Z1155,Z1155⟩,⟨Z2349,(R (R Z7564 u88 88) u118 118),Z2349,Z2349⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z5200,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z6704 u118 118),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2537 113),(R Z7852 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3658⟩,⟨⟨(R u79 Z646 79),Z5390,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1941 38),Z7148,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u38 Z2770 38),Z3878⟩,⟨⟨Z913,(R (R Z5579 u26 26) u90 90),Z913,Z913⟩,⟨Z2142,(R Z7358 u98 98),Z2142,Z2142⟩,(R u63 Z3037 63),(R (R Z4393 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4987,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z6412 u98 98),Z1235,Z1235⟩,⟨Z2367,(R Z7747 u98 98),Z2367,Z2367⟩,Z3418⟩,⟨⟨(R u65 Z447 65),(R (R Z5229 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R Z6951 u88 88),Z1765,Z1765⟩,(R u113 Z2571 113),Z3704⟩,⟨⟨Z702,Z5414,Z702,Z702⟩,⟨Z2009,Z7184,Z2009,Z2009⟩,(R u127 Z2852 127),Z4120⟩,⟨⟨Z967,Z5826,Z967,Z967⟩,⟨(R Z2187 u98 98),(R Z7404 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u108 Z3111 108),(R (R Z4416 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5053,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1375 92),Z6571,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2399 u102 102),Z7773,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3488⟩,⟨⟨Z507,Z5300,Z507,Z507⟩,⟨(R u36 (R u4 Z1825 4) 36),Z7013,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,Z2647,Z3760⟩,⟨⟨(R u15 Z735 15),(R (R Z5514 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z2036 36),(R (R Z7213 u88 88) u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨Z1025,Z5859,Z1025,Z1025⟩,⟨(R u108 Z2275 108),(R Z7472 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3163 127),Z4632⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z5103 u26 26) u90 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u94 Z1478 94),Z6619,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2479 u44 44),Z7807,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3553⟩,⟨⟨(R u79 Z557 79),(R (R Z5333 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1923,(R (R Z7085 u88 88) u98 98),Z1923,Z1923⟩,(R Z2697 u100 100),Z3831⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5562 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2109,Z7275,Z2109,Z2109⟩,Z2976,(R (R Z4313 u26 26) u90 90)⟩,⟨⟨Z1086,(R Z6131 u98 98),Z1086,Z1086⟩,⟨Z2326,(R Z7536 u88 88),Z2326,Z2326⟩,(R u94 Z3222 94),Z4709⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4962,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,(R Z6256 u98 98),Z1174,Z1174⟩,⟨(R u38 Z2353 38),(R Z7733 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z5205,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6902,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2541,Z3675⟩,⟨⟨(R u79 Z659 79),Z5396,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1945 38),Z7155,(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z2806,Z3882⟩,⟨⟨Z922,(R (R Z5583 u26 26) u90 90),Z922,Z922⟩,⟨Z2146,Z7362,Z2146,Z2146⟩,(R u127 Z3063 127),(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5031,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1283 u90 90),(R Z6540 u98 98),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2377,(R Z7753 u98 98),Z2377,Z2377⟩,Z3434⟩,⟨⟨Z455,(R (R Z5233 u26 26) u90 90),Z455,Z455⟩,⟨Z1784,(R Z6992 u98 98),Z1784,Z1784⟩,(R u49 Z2597 49),Z3719⟩,⟨⟨Z706,(R (R Z5419 u26 26) u90 90),Z706,Z706⟩,⟨Z2019,(R Z7192 u98 98),Z2019,Z2019⟩,Z2874,(R (R Z4135 u26 26) u90 90)⟩,⟨⟨(R u4 Z973 4),Z5832,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2214 u44 44),(R Z7444 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3124,Z4440⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5058,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z6579,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7780 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨(R Z511 u90 90),Z5307,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u36 (R u4 Z1837 4) 36),(R Z7032 u118 118),(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,(R u36 Z2661 36),Z3764⟩,⟨⟨(R u79 Z748 79),(R (R Z5518 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z2047 36),(R Z7250 u98 98),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u49 Z2932 49),Z4230⟩,⟨⟨Z1053,Z6032,Z1053,Z1053⟩,⟨(R u108 Z2284 108),(R Z7498 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3175,Z4656⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z5111 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u94 Z1482 94),Z6627,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),(R Z7815 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578⟩,⟨⟨(R u4 Z576 4),(R (R Z5337 u26 26) u90 90),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u38 Z1928 38),(R (R Z7093 u88 88) u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u49 Z2707 49),Z3858⟩,⟨⟨Z864,(R (R Z5566 u26 26) u90 90),Z864,Z864⟩,⟨Z2115,(R Z7290 u118 118),Z2115,Z2115⟩,Z2997,Z4320⟩,⟨⟨Z1095,Z6139,Z1095,Z1095⟩,⟨Z2330,(R Z7543 u88 88),Z2330,Z2330⟩,(R u63 Z3234 63),Z4718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24210 ok24210)
