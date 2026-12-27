import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s38715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 882782498147827724) (lf 57349)) (node (lf 778263) (lf 8265123208911926280208) (lf 778263) (lf 778263)) (node (lf 532543) (lf 9150666020136072118318) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 107758515421220) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 3293523) (lf 101158828245028) (lf 84122371432581)) (node (lf 1035923583082487942) (lf 7896071238244798824472) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053962173398212802) (lf 9150548936441364922432) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 108864469516336) (lf 1990771) (lf 1990771))) (node (node (lf 82208726765350394861289480) (lf 927848735286345744) (lf 93463857463338) (lf 82208726765350394861289480)) (node (lf 26941189333009) (lf 9150422815860589019164) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820693) (lf 105014501302310) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284664) (lf 990899682979577924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 9297861653864642740240) (lf 7305757431078695960632) (lf 1253401)) (node (lf 66524816023607) (lf 7896134297435675148328) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 1004411577950584844) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 666607514057605128) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 873778601320824964) (lf 3227955) (lf 765693305882492948) (lf 873778601320824964)) (node (lf 8191210140627507527822) (lf 7822122132363240767512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 7896134305132256542774) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642281) (lf 122610311200804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3539297) (lf 101160438923300) (lf 10403029131)) (node (lf 57727649128485) (lf 8855392002071987912728) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249052440094292082700) (lf 9298113889528636407886) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13724918087124272316500) (lf 860288695843356722) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570207763) (lf 878307491728326696) (lf 1098976173398310960) (lf 5570207763)) (node (lf 11289920813158002606098) (lf 8043735265026314502172) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653250196) (lf 74773166325768) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846119099) (lf 122608834723910) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278484) (lf 7600842263873569800208) (lf 101162049732664) (lf 828750302635278484)) (node (lf 12953526441) (lf 9150566937645734903848) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 122605478903828) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018049) (lf 74772159791112) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 9002857866071852417044) (lf 13221601413)) (node (lf 10805780625) (lf 8855193843688383250456) (lf 10805780625) (lf 10805780625)) (node (lf 1026937276495052932) (lf 8855301948771138011194) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 1004406082137194534) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3539313) (lf 134148203872292) (lf 9731940485)) (node (lf 32438747488267) (lf 9298275989428408090648) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965263) (lf 8043744303011894837332) (lf 7583965263) (lf 7583965263)) (node (lf 16443547861) (lf 1004411580903374904) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046450943836164) (lf 1008913531800387648) (lf 1098981670956531760) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 6715398561528040243240) (lf 16443138197) (lf 16443138197)) (node (lf 8120967193) (lf 909832137216704520) (lf 8120967193) (lf 8120967193)) (node (lf 17249050845) (lf 111057654505546) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111115) (lf 7600896307069098344464) (lf 103361073004604) (lf 14698111115)) (node (lf 102816351084699) (lf 9297978763947629002798) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 891817739512496148) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522827) (lf 747674506507878412) (lf 3522827) (lf 3522827)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 91262686642212) (lf 7305658333200028598407)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 1622212) (lf 9298276008120105762874) (lf 1622212) (lf 1622212)) (node (lf 16175194287) (lf 1098969576328912934) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3473789) (lf 7231952430489609371686) (lf 11745222795)) (node (lf 1548429) (lf 7822203199355556839452) (lf 1548429) (lf 1548429)) (node (lf 102158438002440724053245970) (lf 8855446079352376918102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393833) (lf 990896933999181884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295408773) (lf 8043465042451602014224) (lf 120952453726256) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 9297978760649094119464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1004384090159480844) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 6980100178) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 7896134284241535614992) (lf 9003002007648207601732) (lf 121506572230797)) (node (lf 1548475) (lf 7822347324439237607470) (lf 1548475) (lf 1548475)) (node (lf 1925351) (lf 1098959680724262932) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 990868890009862156) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 909804095912099852) (lf 548869)) (node (lf 1319055) (lf 8855446040869469945872) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 7822257256844736544822) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 122608834625572) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520453) (lf 3277145) (lf 111055640854564) (lf 11342520453)) (node (lf 26940786663461) (lf 9150449835259330035736) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 9298140903429819285568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 5369225264) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072136) (lf 1116999919636250640) (lf 7231970447087142141994) (lf 82209907429036952849072136)) (node (lf 62125695688721) (lf 8043645193033766928412) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045637) (lf 107764958093380) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615723) (lf 107759119622212) (lf 8389615723) (lf 8389615723))) (node (node (lf 31338296188937) (lf 7084306408210998558736) (lf 846777891995222072) (lf 31338296188937)) (node (lf 35737953443865) (lf 9298086847040151207976) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 76972189958156) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 828737101985251336) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 81369229557780) (lf 2483101701)) (node (lf 4362346525) (lf 8855139800492854706200) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 9298113876334496874550) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 134153237332004) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3178857) (lf 909830483788398628) (lf 13624270987)) (node (lf 31339370061833) (lf 8265105198911463276568) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523139655) (lf 9150548944137946316878) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 891817741525762098) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 101160438923312) (lf 5570453523)) (node (lf 16308953267) (lf 8043744272225569259548) (lf 16308953267) (lf 16308953267)) (node (lf 122060220711062) (lf 860280996443275272) (lf 122060220711062) (lf 122060220711062)) (node (lf 70926889558109) (lf 108858631249990) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 8855220860888101011472) (lf 990893080071340088) (lf 1269787)) (node (lf 16711622825) (lf 9298167911833444024360) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 1004396185324437524) (lf 778327) (lf 778327)) (node (lf 9482761497348356702400) (lf 6936804508817045258248) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 882786897804951572) (lf 4764803079)) (node (lf 15100813457) (lf 6862972505321892069400) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 9150512904345811009594) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974501) (lf 909832139229970470) (lf 1974501) (lf 1974501))) (node (node (lf 1171471) (lf 3309941) (lf 801731996492890150) (lf 1171471)) (node (lf 10994736881380117200906) (lf 7084306414808068325404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 9298122900026426048596) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 990896933730746424) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235091) (lf 1008919579315667022) (lf 990899676335603760) (lf 117108257235091)) (node (lf 16443220117) (lf 7895990182247599030312) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 74773166702600) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 6376013904) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537051025429) (lf 8855274904083629555728) (lf 909834882237677636) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 7896044228741662457902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1004413777510744084) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 882782497342259212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 909818389160312868) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 9150404799263056248856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1622152) (lf 8265069192104676802624) (lf 1622152) (lf 1622152)) (node (lf 16040911023) (lf 1004411579963850794) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 3383707) (lf 846767994779959334) (lf 13892968591)) (node (lf 26941189349391) (lf 8855220867485170778140) (lf 26941189349391) (lf 26941189349391)) (node (lf 6241820755) (lf 9298239994716249522262) (lf 6241820755) (lf 6241820755)) (node (lf 8658034805) (lf 1098981670956818492) (lf 8658034805) (lf 8658034805))) (node (node (lf 5838675991) (lf 9297843639466133225488) (lf 6979993648) (lf 5838675991)) (node (lf 101717107859607) (lf 8264979106917989695528) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 860278797688422412) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 134155384815698) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 9150512881256066826256) (lf 120952453742672) (lf 103914386137229)) (node (lf 16980091067) (lf 8855364992568851546158) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 105014769303588) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 7231952416195958210572) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 990868890815528972) (lf 1106053)) (node (lf 1269903) (lf 9298239956233342550032) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 7600923349557583544374) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 12818448420) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342651529) (lf 3490139) (lf 6979715108) (lf 11342651529)) (node (lf 31339370061863) (lf 8043708241229526974488) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241738821) (lf 9150666030031676768320) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 12818464816) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 878307490654584856) (lf 990885382684540970) (lf 720655664502898824)) (node (lf 62126769446929) (lf 9298023790048298139676) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206597) (lf 12818645087) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 1099000917779185732) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094462613) (lf 8043537100045640073232) (lf 882806687537856568) (lf 101715094462613)) (node (lf 11511056563710617518104) (lf 9150539916047970631720) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 123709890928797) (lf 105012756545548) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657969217) (lf 74773770305544) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 801722102901522452) (lf 4630618117)) (node (lf 6509830169) (lf 6715371531134182948888) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 9298167919530025418806) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 1004396186532397094) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 909834881834975268) (lf 7453250302387237781643)) (node (lf 89464347826477860678582308) (lf 8265123213309972791320) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113813078204559) (lf 9150566958536455831630) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 990889780932476978) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 1098979471933243440) (lf 12013723795)) (node (lf 133602945163411) (lf 8265123215508996046876) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120885333) (lf 1004400582565707784) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672658288700) (lf 1099000917913403462) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 7084369458605781860368) (lf 882808888037507132) (lf 6107389979)) (node (lf 9150449853405433495704) (lf 6863008546213539004462) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827031) (lf 860288693830090772) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 8117414143935113560072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 990873288056635412) (lf 10134560903)) (node (lf 319523) (lf 7895990173451506008088) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 8043744288718243676218) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 105014501195814) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3449251) (lf 909818389160394790) (lf 5301723147)) (node (lf 12550758539) (lf 8264898035527627112476) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 9150593983432754987092) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 122607895380024) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 6198790635077291409424) (lf 108857020432432) (lf 86321931657349)) (node (lf 134153036513428) (lf 9297942731852075089960) (lf 134153036513428) (lf 134153036513428)) (node (lf 1126021967399051466) (lf 105012488110088) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056879) (lf 12818645072) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 7822284257551779889168) (lf 107757643104324) (lf 51131384569877)) (node (lf 35738222026781) (lf 9297996778346138517550) (lf 35738222026781) (lf 35738222026781)) (node (lf 843843) (lf 81370236469268) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 747674507178983436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098951421958) (lf 3457359) (lf 91266444738596) (lf 9740061028098951421958)) (node (lf 127005338443943) (lf 7822257240352062128152) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181295691) (lf 7896161332227578953792) (lf 7181295691) (lf 7181295691)) (node (lf 62129454063665) (lf 1098971775352168490) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 878285499884830736) (lf 891803991053746214) (lf 26939175854089)) (node (lf 91277957943849737030778894) (lf 7822239228152575868956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 9298276025712291807322) (lf 51132995625029) (lf 51132995625029)) (node (lf 8658034793) (lf 909834883244310596) (lf 8658034793) (lf 8658034793))) (node (node (lf 12282175639) (lf 6862891436130552741904) (lf 134148204068912) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 7600923341861002149928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 122604942131212) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 1099000919389798492) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 8855391997673941401616) (lf 1098999263142838352) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 9150539919346505515054) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 8117396131735627300876) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 81370840072212) (lf 1204359)) (node (lf 1564823) (lf 6715317487938654404632) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241712) (lf 8265006136212335362102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 6376013860) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3440993) (lf 846777889042399268) (lf 5033271307)) (node (lf 57728185999399) (lf 9298086838244058185752) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436383245) (lf 8043735292514105196622) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867109) (lf 12818645040) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170760) (lf 1116976278524944408) (lf 97861903990832) (lf 87970662170760)) (node (lf 11216124835161333628944) (lf 8265069172313467502620) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134155184283844) (lf 860268901815189512) (lf 134155184283844) (lf 134155184283844)) (node (lf 16846315739) (lf 108858027147334) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094446217) (lf 9297915697060171284496) (lf 909828285167910968) (lf 101715094446217)) (node (lf 16711622839) (lf 8855401018067335692328) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 1098955282677751820) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050849) (lf 8117315064743311228936) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 8117396136133673811988) (lf 9463472261)) (node (lf 10805813401) (lf 7822176175558769311768) (lf 10805813401) (lf 10805813401)) (node (lf 1613893) (lf 7822284280641524072506) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 1004400584578973734) (lf 2056427) (lf 2056427))) (node (node (lf 86321394720907) (lf 3408241) (lf 111057654333476) (lf 86321394720907)) (node (lf 11342758024) (lf 9150593950447406153752) (lf 11342758024) (lf 11342758024)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 860290895269298232) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 927848738507571264) (lf 103359462211632) (lf 46731190542357)) (node (lf 12416606357) (lf 9298167905236374257692) (lf 12416606357) (lf 12416606357)) (node (lf 8120885273) (lf 882810539452432392) (lf 8120885273) (lf 8120885273)) (node (lf 16980599029) (lf 122609103159370) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698127515) (lf 8855256889685120040976) (lf 103359596593212) (lf 14698127515)) (node (lf 67624059232299) (lf 7896026214343152943150) (lf 67624059232299) (lf 67624059232299)) (node (lf 106390194929471084095471648) (lf 1004406080929234964) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 990866691792273416) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 81370840449044) (lf 13355835527)) (node (lf 1315106069458231330) (lf 9150368770466037219352) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 127008023109831) (lf 9150593969139103825978) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 105014501376038) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3375485) (lf 91266444820518) (lf 9731956875)) (node (lf 1053944579064422538) (lf 6715398554930970476572) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63228026216531) (lf 8265123247394833252438) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 1004410481660166204) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235077) (lf 7084234350616960499728) (lf 990902974870536240) (lf 117108257235077)) (node (lf 65424767508531) (lf 7822239234749645635624) (lf 65424767508531) (lf 65424767508531)) (node (lf 1126021967331803290) (lf 1098953083654496264) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007711) (lf 134155384815696) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 8855301925681393827856) (lf 990899676335718468) (lf 85837127663781805736280084)) (node (lf 1423205656064114716) (lf 8265006131814288850990) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 105013293416468) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 846753699786522636) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9731907719) (lf 3244369) (lf 93463857414180) (lf 9731907719)) (node (lf 127005875364007) (lf 9150422813661565763608) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 9298113881832055013440) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323012656) (lf 105015977410608) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26940249612301) (lf 837748699420712976) (lf 91266445099046) (lf 26940249612301)) (node (lf 1071961176664260774) (lf 7084387479601361141788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 105012756471820) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 122608700489796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 7895909104260166680592) (lf 882803390479368242) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8855301938875533361192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 846753702135431180) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 630578717843881992) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 8265105194513416765456) (lf 134148204068946) (lf 270351)) (node (lf 2072765) (lf 8265123225404600696878) (lf 2072765) (lf 2072765)) (node (lf 7852564517) (lf 122607894986788) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 7453331359479384997900) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 882782498282045452) (lf 90117)) (node (lf 86441664369572614215221262) (lf 8855419019271705673744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 9298239972726016966702) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 122608700391460) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3342675) (lf 103358119936036) (lf 92918464454789)) (node (lf 1035927981128999046) (lf 8043645190834743672856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 981897982089117834) (lf 9298122889031309770816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 122608834625584) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 954870333050617872) (lf 6936804527508742930474) (lf 82209907356971112272592904)) (node (lf 62125695688745) (lf 7600923335263932383260) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433477) (lf 105015306608690) (lf 7852433477) (lf 7852433477)) (node (lf 136905708437688) (lf 990899676537126980) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 31337759285257) (lf 6420223621556246741008) (lf 7453331383668640809016) (lf 31337759285257)) (node (lf 31339772715033) (lf 8265069178910537269288) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890978005) (lf 909832137485139980) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067569) (lf 666607514862911496) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3277107) (lf 828743699055116308) (lf 1089541)) (node (lf 1318945) (lf 7895909108658213191704) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151800) (lf 8265069186607118663734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044900) (lf 12818645028) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3162467) (lf 990893079265738788) (lf 11476770955)) (node (lf 31338833158153) (lf 9150539907251877609496) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495245659191197708) (lf 8043744299713359953998) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 13724936101522781798484) (lf 882810542271004722) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422740499) (lf 1008913530189774888) (lf 846777889042399280) (lf 3422740499)) (node (lf 11289920815357025861650) (lf 8265096193911231774748) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269653250196) (lf 122604673597448) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298289549712696230074) (lf 990900782491205702) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 1098979471933440056) (lf 828746454143238280)) (node (lf 12953526425) (lf 9298140890235679752232) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 860278798225293332) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 990866690986606600) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 882786896194338836) (lf 13221666949)) (node (lf 12953329817) (lf 9150341748868272947224) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537279629) (lf 3178869) (lf 6979993636) (lf 10537279629)) (node (lf 10994520702000933650442) (lf 6420223628153316507676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465169) (lf 8265105231896812109908) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513108) (lf 105015709139000) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046451145187332) (lf 1080971125838446656) (lf 909834881834975280) (lf 10182981046451145187332)) (node (lf 12685090965) (lf 6862972514117985091624) (lf 12685090965) (lf 12685090965)) (node (lf 1549304248956272724) (lf 1004413776705437704) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549853) (lf 122609103339594) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698373275) (lf 7822257235954015617040) (lf 990895279094595644) (lf 14698373275)) (node (lf 138001260109995) (lf 7084387489496965791790) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 1004411578487455764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 76969035464716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3391821) (lf 828753594659684388) (lf 1122313)) (node (lf 30239724216359) (lf 8043600154838469885976) (lf 30239724216359) (lf 30239724216359)) (node (lf 13289160840) (lf 7822347334334842257472) (lf 13289160840) (lf 13289160840)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3506557) (lf 828753596270444582) (lf 13892706443)) (node (lf 12617859212) (lf 7895990175650529263644) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020455122562727954) (lf 9150593984532266614870) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147497) (lf 990895278490615868) (lf 8121147497) (lf 8121147497))) (node (node (lf 7822122132367603810436) (lf 8264825971336519286800) (lf 6979977264) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 7084387486198430908456) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 105012755988492) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 14966128722) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 8043708236831480463376) (lf 1098986069003403332) (lf 88521223348365)) (node (lf 12685107357) (lf 7896134300734210031662) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 76972793659404) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 8117477196528920117260) (lf 155655)) (node (lf 1564833) (lf 9150593946049359642640) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 8264979114614571089974) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 111063492804644) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001391241) (lf 3342681) (lf 5369102372) (lf 92919001391241)) (node (lf 31338833174565) (lf 9298023787849274884120) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 8855446067257749012544) (lf 5436432453) (lf 5436432453)) (node (lf 16846332147) (lf 12818448432) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849055752) (lf 1135014318145765392) (lf 846770193803214890) (lf 82209907429036952849055752)) (node (lf 35737416572945) (lf 8265006121918684200988) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 108864469721158) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 122608700686404) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410057) (lf 7600815242275805528080) (lf 9002857885863061717048) (lf 3825410057)) (node (lf 66524816023593) (lf 7896161319033439420456) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 122604942409740) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034785) (lf 846751500763168776) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 990873288056373268) (lf 4630585349)) (node (lf 6509830173) (lf 9150287705672744402968) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 8043744286519220420662) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 134148203995172) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3211625) (lf 103359462211620) (lf 11476885643)) (node (lf 57728186064937) (lf 8855401009271242670104) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 9298122896727891165262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 1004411580500721714) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 101160573141040) (lf 10134659219)) (node (lf 12550824083) (lf 8265105201110486532124) (lf 12550824083) (lf 12550824083)) (node (lf 135254830145686) (lf 105012487651336) (lf 135254830145686) (lf 135254830145686)) (node (lf 68727329235005) (lf 122608834904134) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378259) (lf 9150368766067990708240) (lf 7453367414664683094076) (lf 1946378259)) (node (lf 16711622809) (lf 9150666016837537234984) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 105013292957716) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 828737103596027912) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 9002893894868871446548) (lf 2617434119)) (node (lf 15101075617) (lf 7084333434206809341976) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 9298086856935755857978) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2072817) (lf 1004413778718703654) (lf 2072817) (lf 2072817))) (node (node (lf 3154255887) (lf 3342709) (lf 828753594659766310) (lf 3154255887)) (node (lf 12550791339) (lf 7822176177757792567324) (lf 12550791339) (lf 12550791339)) (node (lf 7584096337) (lf 8265123246295321624660) (lf 7584096337) (lf 7584096337)) (node (lf 16712130803) (lf 990893079467360312) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 1008922871206674467) (lf 107759119401008) (lf 10537312403)) (node (lf 103366442500244) (lf 8264925063722461151272) (lf 103366442500244) (lf 103366442500244)) (node (lf 51133398278219) (lf 122604673974280) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 14965948496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537319477269) (lf 9150422809263519252496) (lf 909834882371895364) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 8264979110216524578862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 81370236452884) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 909804095509135372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3539277) (lf 91264834125860) (lf 9739988966106397196292)) (node (lf 88859811120682653817520134) (lf 9297978751853001097240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1605768) (lf 8855365002464456196160) (lf 1605768) (lf 1605768)) (node (lf 16040714415) (lf 909832139498405930) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 846767996390572070) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 9150368772665060474908) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933445) (lf 9298276023513268551766) (lf 5704933445) (lf 5704933445)) (node (lf 8121131113) (lf 891820491177246788) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838921751) (lf 6198808649475800924176) (lf 134148203888688) (lf 5838921751)) (node (lf 135802102669479) (lf 8855274917277769089064) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1004393985764278284) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 120959097700444) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 9298086833846011674640) (lf 6979993680) (lf 121506572181645)) (node (lf 1581245) (lf 9150512897748741242926) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 12818186276) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 7453313345080875483148) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 747678904554389524) (lf 1138821)) (node (lf 1564827) (lf 9298275985030361579536) (lf 1564827) (lf 1564827)) (node (lf 35738222010417) (lf 7822284278442500816950) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 6375997476) (lf 16040911047) (lf 16040911047))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 134148203610148) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 8265069170114444247064) (lf 26940786663433) (lf 26940786663433)) (node (lf 5033730061) (lf 9298239982621621616704) (lf 5033730061) (lf 5033730061)) (node (lf 1126035163149394098) (lf 14965948464) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 720655664502898824) (lf 954870333587488792) (lf 846774590507466800) (lf 720655664502898824)) (node (lf 11215908654132681310224) (lf 7822347314543632957468) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330671253) (lf 134153237332063) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599019) (lf 909835989198389318) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 8264898028930557345808) (lf 8117450199120411656248) (lf 101715094462601)) (node (lf 12953526455) (lf 9298113868637915480104) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218653) (lf 76972794044428) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 747672308155727880) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 7231952420594004721684) (lf 2483200005)) (node (lf 4362346513) (lf 6862945483724127797272) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 9150666024534118629430) (lf 1614019) (lf 1614019)) (node (lf 8255266859) (lf 105014500917286) (lf 8255266859) (lf 8255266859))) (node (node (lf 1155085) (lf 3342697) (lf 107757508788260) (lf 1155085)) (node (lf 101716168335497) (lf 9150566928849641881624) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 9298140911126400680014) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028053) (lf 105015306682418) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013756563) (lf 864793387331960867) (lf 882808885621522480) (lf 12013756563)) (node (lf 133603213598867) (lf 9150566931048665137180) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 860288693024784392) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227422780) (lf 111057050402890) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361555) (lf 7600878292670588829712) (lf 9002893916859104002108) (lf 10537361555)) (node (lf 1531963) (lf 7084369475098456277038) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004403881905946644) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 846751503716155400) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 81370840432660) (lf 11208302727)) (node (lf 352291) (lf 8043564126041450856472) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 8265105217603160948794) (lf 15503909063) (lf 15503909063)) (node (lf 7584211051) (lf 122606687240230) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239495) (lf 3539321) (lf 91264834207782) (lf 3154239495)) (node (lf 15772115115) (lf 8855193845887406506012) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078771728) (lf 9298167936022699835476) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880279) (lf 1098983324787834936) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537345173) (lf 6420151563962208682000) (lf 1098987168514752560) (lf 10537345173)) (node (lf 134153036562580) (lf 6863008542915004121128) (lf 134153036562580) (lf 134153036562580)) (node (lf 999920078253801626) (lf 74773770788872) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1056863) (lf 6980100176) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 7896071233846752313360) (lf 990899676335702084) (lf 51131384569869)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 843811) (lf 122605479280660) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 747674510937079820) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098951421956) (lf 3490127) (lf 1098969576328445988) (lf 9740061028098951421956)) (node (lf 100616656707719) (lf 7896044216647034552344) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302214667) (lf 8265096213702441074752) (lf 5302214667) (lf 5302214667)) (node (lf 13577380161132323209296) (lf 105015306240048) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44533509398543) (lf 878287698908119056) (lf 909818391173873702) (lf 44533509398543)) (node (lf 96218744414351) (lf 8264961085922410414108) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 9150666047623862812768) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024313) (lf 1004413780731969604) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429659287) (lf 7084252365015470014480) (lf 7231952437086679138354) (lf 14429659287)) (node (lf 9076653869361651925158) (lf 7822284270745919422504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 860285394758287372) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 134153237332072) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 9150539902853831098384) (lf 134148204068944) (lf 8117414157133615939724)) (node (lf 16980123837) (lf 8265105211006091182126) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 122607492284452) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 828739304229896204) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 747678905225494548) (lf 1597575)) (node (lf 1826967) (lf 6862891440528599253016) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 8855301946572114755638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 14965948452) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3473761) (lf 882806686598234148) (lf 5033517067)) (node (lf 57727112241161) (lf 7896161310237346398232) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787917) (lf 8265096221399022469198) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867093) (lf 134153237332016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662154376) (lf 1116999920173121560) (lf 97862038208560) (lf 87970662154376)) (node (lf 1466419) (lf 8855364982673246896156) (lf 1466419) (lf 1466419)) (node (lf 120960574849172) (lf 666607518017028104) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846315707) (lf 122608834707526) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349897) (lf 6715398548333900709904) (lf 8117477220718175928376) (lf 101715631349897)) (node (lf 136902151184567) (lf 9150548923247225389096) (lf 136902151184567) (lf 136902151184567)) (node (lf 9298167940976811344028) (lf 1099000914021089292) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050817) (lf 747672311913824264) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 9002839851673342902292) (lf 10000343173)) (node (lf 10805813393) (lf 7895963151853741735960) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 7896071256936496496698) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925323) (lf 860288695038050342) (lf 1925323) (lf 1925323))) (node (node (lf 9731940491) (lf 3457393) (lf 5503582244) (lf 9731940491)) (node (lf 101166412513416) (lf 9298167903037351002136) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 9150666037728258162766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114389) (lf 882810542673657912) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182728842672787832836) (lf 954868679756505152) (lf 103359596429360) (lf 10182728842672787832836)) (node (lf 16443187379) (lf 9150666010240467468316) (lf 16443187379) (lf 16443187379)) (node (lf 8120967253) (lf 1004410478170505224) (lf 8120967253) (lf 8120967253)) (node (lf 16980599005) (lf 990902975072010314) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627475) (lf 9150404794865009737744) (lf 990895278289190972) (lf 12550627475)) (node (lf 32439015923739) (lf 8264961095818015064110) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474209) (lf 882810540257738772) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260681) (lf 1098953083654569992) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 1098959680724156436) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 9297942723055982067736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 9298167921729048674362) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 91266445205542) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3391869) (lf 1098969576328527910) (lf 9731956871)) (node (lf 12684976269) (lf 6862972507520915324956) (lf 12684976269) (lf 12684976269)) (node (lf 50033618214931) (lf 8855419057754612645974) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 891817742196850748) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295441557) (lf 7600743184681767469072) (lf 111057654333488) (lf 14295441557)) (node (lf 93694038668630720082395158) (lf 8264961092519480180776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 120952655151186) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 9150449830861283524624) (lf 107759119515716) (lf 85837127663781805736280076)) (node (lf 12953559227) (lf 8855301942174068244526) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 81370840555540) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 882782497342357516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325703) (lf 3162451) (lf 93465468026916) (lf 92919001325703)) (node (lf 127005875298439) (lf 9297996766251510611992) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416439435) (lf 8043744292016778559552) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991730552880) (lf 107764957872176) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398541) (lf 837748700024881168) (lf 990883184466690086) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 7822257242551085383708) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 105013293342740) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 107764957986884) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 8264843985735028801552) (lf 97862038454322) (lf 14429642887)) (node (lf 1515577) (lf 9150449844055423057960) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 882810539720867852) (lf 8389369941) (lf 8389369941)) (node (lf 1958079) (lf 6789032397843495747592) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 8855401004873196158992) (lf 1098999263142936668) (lf 778273)) (node (lf 16980091037) (lf 8855446057362144362542) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 105015977410596) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 846753701128798220) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 8117450174931155845132) (lf 155653)) (node (lf 1319067) (lf 9150566924451595370512) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 9298276001523035996206) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 108864469516324) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907717) (lf 3178841) (lf 107756703318052) (lf 9731907717)) (node (lf 1035927981531652230) (lf 8265006119719660945432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 8265123235300205346880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 111063492804656) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429028706310520840) (lf 1008913528579162128) (lf 7231952432688632627242) (lf 82209907429028706310520840)) (node (lf 35737416622097) (lf 7822284264148849655836) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 105015709261880) (lf 5704818709) (lf 5704818709)) (node (lf 140754200477880) (lf 1004423676336767044) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1677893641) (lf 6715371526736136437776) (lf 846777890384609336) (lf 1677893641)) (node (lf 66524279136297) (lf 8855364989270316662824) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 76972189941772) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 747672307484622856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3309875) (lf 846758097833033748) (lf 872488965)) (node (lf 2214830105) (lf 8043483061248158040088) (lf 2214830105) (lf 2214830105)) (node (lf 9445602264933595545760) (lf 8855392018564662329398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751488355205487820840) (lf 6980100132) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624254603) (lf 3195235) (lf 101162049536036) (lf 13624254603)) (node (lf 57728185999397) (lf 9298113859841822457880) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495245659191148556) (lf 8265105228598277226574) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 139104933028083) (lf 882803389875388466) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570224147) (lf 1116999921246863400) (lf 882806686598234160) (lf 5570224147)) (node (lf 12550856883) (lf 8855392004271011168284) (lf 12550856883) (lf 12550856883)) (node (lf 5839151175) (lf 860278797419986952) (lf 5839151175) (lf 5839151175)) (node (lf 2072701) (lf 1004423676470984774) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278472) (lf 7895990169053459496976) (lf 101162049749048) (lf 828750302635278472)) (node (lf 16711688377) (lf 8855446054063609479208) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 74773770403848) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3408193) (lf 882786896328556564) (lf 1105927)) (node (lf 15100813465) (lf 9297915701458217795608) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504854511682) (lf 9298023806540972556346) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1974507) (lf 1004410480183771174) (lf 1974507) (lf 1974507))) (node (node (lf 10537246853) (lf 3195253) (lf 120953259130916) (lf 10537246853)) (node (lf 10994736881380318601250) (lf 6715371533333206204444) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192783) (lf 8855401042256591503444) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 122607895183416) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 1116999922857476160) (lf 107757508788272) (lf 86321931657363)) (node (lf 16443220153) (lf 7084333443002902364200) (lf 16443220153) (lf 16443220153)) (node (lf 1549291054145634328) (lf 74773166686216) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549821) (lf 1098989367538212938) (lf 16980549821) (lf 16980549821))) (node (node (lf 8043618171440365453450) (lf 7896044212248988041232) (lf 9003002003250161090620) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 7600896323561772761134) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668512) (lf 909832138022010900) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375377) (lf 828739301008506892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3440973) (lf 846767993437601828) (lf 13745036271623)) (node (lf 30239724199943) (lf 8264961083723387158552) (lf 30239724199943) (lf 30239724199943)) (node (lf 13289160840) (lf 7896134310629814681664) (lf 13289160840) (lf 13289160840)) (node (lf 16040943791) (lf 882810541734133802) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 3539325) (lf 828753597881057318) (lf 11745222791)) (node (lf 1433647) (lf 8043564128240474112028) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 9298167937122211463254) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440295481) (lf 105015977771068) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 8855121781696298680336) (lf 134148203872304) (lf 1237015)) (node (lf 101717107957911) (lf 7822257249148155150376) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869909) (lf 76972189581324) (lf 6241869909) (lf 6241869909)) (node (lf 2105583) (lf 134153237332050) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 8265069165716397735952) (lf 990900775847329862) (lf 121506840682645)) (node (lf 16980091067) (lf 8043708253324154880046) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 105014500835364) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 1098955282677366796) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 990868890010124300) (lf 155659)) (node (lf 1826977) (lf 9298167898639304491024) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 8855274924974350483510) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 111057050353700) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268844169) (lf 3359067) (lf 5503320100) (lf 10268844169)) (node (lf 22542605918217) (lf 7822347312344609701912) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787979) (lf 9150593972437638709312) (lf 6241787979) (lf 6241787979)) (node (lf 16443662515) (lf 6375997488) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 878294296514854936) (lf 882798990822244394) (lf 79724190736521)) (node (lf 62126769446953) (lf 8855301932278463594524) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 12818571346) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 1098986074036666436) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 7822176171160722800656) (lf 7453367412465659838520) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 8265096200508301541416) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 990896930777956364) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 74772159692808) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 81370840170516) (lf 1409392645)) (node (lf 2214797329) (lf 9297861658262689251352) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 134155384815652) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3228009) (lf 990895278289027108) (lf 13624369291)) (node (lf 57727649128457) (lf 9150548914451132366872) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 8265123242996786741326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 909832140035276850) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 990893079265738800) (lf 10403094675)) (node (lf 16308986035) (lf 8855401011470265925660) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 860285394489851912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227619420) (lf 1098987173548294214) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959660571) (lf 9297942718657935556624) (lf 882808886426894396) (lf 3959660571)) (node (lf 106115288604825) (lf 9298239969427482083368) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843423) (lf 122605479002132) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 828737105206640648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 909808493958610964) (lf 4765048839)) (node (lf 8265006124671490523280) (lf 7600842268271616311320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14430101703) (lf 8855392020763685584954) (lf 14430101703) (lf 14430101703)) (node (lf 2072805) (lf 105014501179430) (lf 2072805) (lf 2072805))) (node (node (lf 5301739535) (lf 3252619) (lf 846767993437683750) (lf 5301739535)) (node (lf 11745452171) (lf 7895963154052764991516) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 9150566961834990714964) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 105015709335608) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 1008923977362178134) (lf 1098986069003108400) (lf 117108525670547)) (node (lf 134153036562610) (lf 8855220874082240544808) (lf 134153036562610) (lf 134153036562610)) (node (lf 104576584825608357357895706) (lf 990896930509520904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 120952655151184) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 9297996761853464100880) (lf 8117477227315245695044) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 8855274920576303972398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 122605479264276) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 76971182948364) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740061023700435124228) (lf 3359055) (lf 91264968343588) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 7084387477402337886232) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 9150512907644345892928) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 122606955659306) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 3506559) (lf 882796791798988838) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 9297942725255005323292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433491) (lf 9150593986731289870426) (lf 7852433491) (lf 7852433491)) (node (lf 66528306077753) (lf 1004411581708681284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893331) (lf 6420169578360718196752) (lf 120953259130928) (lf 10268893331)) (node (lf 100617327796375) (lf 9150422822457658785832) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 860280996711710732) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 122610311299164) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 7896161305839299887120) (lf 134148203888720) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 9298086850338686091310) (lf 12953559197) (lf 12953559197)) (node (lf 1089999768121016514) (lf 6375735332) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3440927) (lf 828739302619283468) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 81367081975828) (lf 1204357)) (node (lf 1826971) (lf 6198808653873847435288) (lf 1826971) (lf 1826971)) (node (lf 70922862567473) (lf 7896071254737473241142) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040911015) (lf 14965932068) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3375457) (lf 97861903990820) (lf 1138699)) (node (lf 57727649128487) (lf 8855364980474223640600) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241738765) (lf 9298276011418640646208) (lf 6241738765) (lf 6241738765)) (node (lf 2007157) (lf 120959097602096) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 1008889885857439768) (lf 882803388063301680) (lf 79724123619464)) (node (lf 11216124835161333678120) (lf 7896134290838605381660) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134705007206549) (lf 860264503768612872) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954912905) (lf 8855193839290336739344) (lf 882806689014251576) (lf 88520954912905)) (node (lf 12416639145) (lf 8043744278822639026216) (lf 12416639145) (lf 12416639145)) (node (lf 139103053717661) (lf 122604942589964) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 6789149491433807593480) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 828743700665794580) (lf 4630683653)) (node (lf 6509830161) (lf 7084306412609045069848) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 9298239977124063477814) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 122606686961702) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3285391) (lf 107759119400996) (lf 1946296333)) (node (lf 101166412513416) (lf 9298140881439586730008) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998051014) (lf 8855446074954330406990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 122607492726834) (lf 16980582645) (lf 16980582645))) (node (node (lf 801725406134829203) (lf 864793387533336634) (lf 891816085010481200) (lf 801725406134829203)) (node (lf 1089973376620322962) (lf 9298140883638609985564) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120967255) (lf 1004403881100640264) (lf 8120967255) (lf 8120967255)) (node (lf 14020088513050675216444) (lf 122609103142986) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10537361547) (lf 7822239221555506102288) (lf 909830484191166524) (lf 10537361547)) (node (lf 33539064487979) (lf 7600878309163263246382) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 860290892853379092) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 990866690986868744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 1098959680724140052) (lf 13355786375)) (node (lf 417827) (lf 8264925054926368129048) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 8855419042361449857082) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 990896932522786854) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3187075) (lf 91264968425510) (lf 5301723143)) (node (lf 102816082649227) (lf 9150341751067296202780) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 9150666041026793046100) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 882810542942093372) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525703317) (lf 6715299469142098378768) (lf 111056043720752) (lf 117108525703317)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 1126021967399051418) (lf 122604674154504) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056831) (lf 14966128720) (lf 1056831) (lf 1056831))) (node (node (lf 85835946946058649289785356) (lf 8043645186436697161744) (lf 107759119499332) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 7822284274044454305838) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 990873288258060308) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 801717702841729036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432583) (lf 3539279) (lf 93461709930532) (lf 84122371432583)) (node (lf 127005875314855) (lf 8264979098121896673304) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979639883) (lf 8855392024062220468288) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209264) (lf 105015708942384) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175837705) (lf 878297594512916496) (lf 990883183661285414) (lf 26939175837705)) (node (lf 131403384971431) (lf 8855256896282189807644) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 9298276029010826690656) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121032761) (lf 107764957970500) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 7600761199080276983824) (lf 828760193340211250) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 7896071247040891846696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 860288693293219852) (lf 8389402717) (lf 8389402717)) (node (lf 2023647) (lf 134148204068959) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 9298113855443775946768) (lf 120953259130962) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 8855401021365870575662) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 105015708942372) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 9002839847275296391180) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 747678907372978196) (lf 1204363)) (node (lf 1564815) (lf 7084252369413516525592) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288176160) (lf 9150449851752004452406) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1108016365720617126) (lf 120959097602084) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80396297311661228071944203) (lf 3490145) (lf 891813885987192868) (lf 80396297311661228071944203)) (node (lf 31339370061861) (lf 8043735262827291246616) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241689613) (lf 8855392031758801862734) (lf 6241689613) (lf 6241689613)) (node (lf 112434676557187077582389332) (lf 134148203995184) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 878297595318222876) (lf 990889780730806320) (lf 1204243)) (node (lf 63225878470707) (lf 9150512887853136592924) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184283796) (lf 1004384089891045384) (lf 134155184283796) (lf 134155184283796)) (node (lf 16846250203) (lf 108864469614662) (lf 16846250203) (lf 16846250203))) (node (node (lf 6789122479188201341064) (lf 6862972500923845558288) (lf 101160573337656) (lf 6789122479188201341064)) (node (lf 101717107875993) (lf 9298122875837170237480) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135030266232520860) (lf 105013292859412) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018097) (lf 828737101985349640) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 7231970434992514236436) (lf 13221568645)) (node (lf 12953329821) (lf 8043537104443686584344) (lf 12953329821) (lf 12953329821)) (node (lf 15369674949) (lf 8043645209526441345082) (lf 15369674949) (lf 15369674949)) (node (lf 1925291) (lf 1004403883113906214) (lf 1925291) (lf 1925291))) (node (node (lf 10537246859) (lf 3482023) (lf 120952453726244) (lf 10537246859)) (node (lf 12349415560) (lf 9150666008041444212760) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092016033906830) (lf 9298239990318203011150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461525) (lf 882806688410271800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046451145187346) (lf 963877535526600768) (lf 990895278289027120) (lf 10182981046451145187346)) (node (lf 12685041813) (lf 9298239962830412316700) (lf 12685041813) (lf 12685041813)) (node (lf 6510256153) (lf 891817738707189768) (lf 6510256153) (lf 6510256153)) (node (lf 17249050869) (lf 1004423676739420234) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111123) (lf 9297978747454954586128) (lf 103361072988220) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 8855256906177794457646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 882786897200971796) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 666609713886167052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 10773348921001831055364) (lf 7084369463003828371480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 9150666026733141884986) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 122606687420454) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 3416479) (lf 801732000116785190) (lf 11745239183)) (node (lf 1548459) (lf 7084333436405832597532) (lf 1548459) (lf 1548459)) (node (lf 102158438020456222141603906) (lf 9150566962934502342742) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 1004411581171810364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312389) (lf 7822104113566684741648) (lf 1098989367538040880) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 8855256902879259574312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 860268902083624972) (lf 53332555817045) (lf 53332555817045)) (node (lf 909407) (lf 122610311200850) (lf 909407) (lf 909407))) (node (node (lf 86322065875085) (lf 9298023783451228373008) (lf 1098986069003223108) (lf 86322065875085)) (node (lf 12953559227) (lf 9150449847353957941294) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 122605479460884) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 909804095509233676) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10268778631) (lf 3195219) (lf 1098971775351734308) (lf 10268778631)) (node (lf 819750800968704134) (lf 7600923333064909127704) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129206509461643) (lf 8265105220901695832128) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161131920359472) (lf 107758515421232) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 44533509398537) (lf 878304191582781456) (lf 1098969576328986662) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 8264979100320919928860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 14965792804) (lf 6241820741) (lf 6241820741)) (node (lf 140754200477940) (lf 107758515535940) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429905047) (lf 8855139796094808195088) (lf 990889780731052082) (lf 14429905047)) (node (lf 35737953558569) (lf 9298023796645367906344) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 1004410478438940684) (lf 6241820701) (lf 6241820701)) (node (lf 9445859000902036996286) (lf 6936606350433440595976) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 9150548910053085855760) (lf 221199) (lf 221199)) (node (lf 16980091037) (lf 9150593962542034059310) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 122608163455012) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 8117414146134136815628) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 882782499758440460) (lf 286725)) (node (lf 1319063) (lf 9298140877041540218896) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 7084387493895012302902) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 108858027065380) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778629) (lf 3211609) (lf 108856349163556) (lf 10268778629)) (node (lf 1384489) (lf 8855301930079440338968) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 9150566950839874437184) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 122609103093808) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072140) (lf 1080971122617221136) (lf 828755795293700138) (lf 82209907429036952849072140)) (node (lf 62126769446959) (lf 7896071240443822080028) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 105015977697340) (lf 7852433429) (lf 7852433429)) (node (lf 140754200461496) (lf 107764958167108) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3825410069) (lf 6862945479326081286160) (lf 8117414170323392626744) (lf 3825410069)) (node (lf 66524279136281) (lf 9150512894450206359592) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 122604942393356) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 74770012209160) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 882786895388868628) (lf 1409359877)) (node (lf 2214830097) (lf 8264843990133075312664) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151776) (lf 9150539923744552026166) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 14966128676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3342691) (lf 1098979471933243428) (lf 11476787339)) (node (lf 57727112224777) (lf 8043744270026546003992) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 136905641320661) (lf 1004410480989077554) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570256915) (lf 878307492130979886) (lf 909828284765110320) (lf 5570256915)) (node (lf 12282388627) (lf 9298113862040845713436) (lf 12282388627) (lf 12282388627)) (node (lf 135254830145734) (lf 1004393985495842824) (lf 135254830145734) (lf 135254830145734)) (node (lf 68727732084829) (lf 108864469794886) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 828750302635262088) (lf 8264925050528321617936) (lf 1098979471933456440) (lf 828750302635262088)) (node (lf 12416524441) (lf 9150593959243499175976) (lf 12416524441) (lf 12416524441)) (node (lf 778331) (lf 860280997248581652) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 1098953083654111240) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 8117450179329202356244) (lf 2617319431)) (node (lf 12953329809) (lf 6715398552731947221016) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 8265069188806141919290) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2072811) (lf 1004411579695415334) (lf 2072811) (lf 2072811))) (node (node (lf 702640716170477700) (lf 3277173) (lf 134148204068900) (lf 702640716170477700)) (node (lf 10994736874783047434250) (lf 6862945485923151052828) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 9150548947436481200212) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 122607895199800) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 1135012667535679552) (lf 107757643006000) (lf 10268876947)) (node (lf 16443187349) (lf 7822203205952626606120) (lf 16443187349) (lf 16443187349)) (node (lf 1549304248285167640) (lf 122604673957896) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139104664395965) (lf 1099000918181838922) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 8264979093723850162192) (lf 1098981670956892220) (lf 1286173)) (node (lf 9224227824150620029098) (lf 7822257252446690033710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 909808494965243924) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 846753699786424332) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 882796790993436708) (lf 22541666230281)) (node (lf 56628540203047) (lf 8855256894083166552088) (lf 56628540203047) (lf 56628540203047)) (node (lf 13289160840) (lf 8043708263219759530048) (lf 13289160840) (lf 13289160840)) (node (lf 16040911055) (lf 891817740988891178) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3359103) (lf 7231970444888118886438) (lf 13892706439)) (node (lf 26941189349415) (lf 8264925057125391384604) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 9150666042126304673878) (lf 1744981) (lf 1744981)) (node (lf 70926621122665) (lf 122608163815484) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691192343) (lf 9150269686876188377104) (lf 120952453742640) (lf 3691192343)) (node (lf 135802102669491) (lf 7896044225443127574568) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 122604942032908) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 134148203995218) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 8855364976076177129488) (lf 990902974870585418) (lf 121506840682637)) (node (lf 12685107357) (lf 8265069182209072152622) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 122606686879780) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 6936804511016068513804) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 76972793921548) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 9150666003643397701648) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 9150422830154240180278) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 122609103093796) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342585993) (lf 3391835) (lf 120952453464100) (lf 11342585993)) (node (lf 57727112241189) (lf 7896134288639582126104) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436432397) (lf 9298167925027583557696) (lf 5436432397) (lf 5436432397)) (node (lf 16577880243) (lf 14965932080) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 878297595049787416) (lf 882798992432857130) (lf 88520417976457)) (node (lf 62125695639569) (lf 9150449837458353291292) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 120959097626716) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 1098986069003329604) (lf 8255135803) (lf 8255135803))) (node (node (lf 84122774184073) (lf 7895963147455695224848) (lf 882806687403638840) (lf 84122774184073)) (node (lf 66524279021593) (lf 8855392010868080934952) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218709) (lf 1004423672578670604) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969249) (lf 990866690986508296) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 1098959680723877908) (lf 2483134469)) (node (lf 4362346521) (lf 6420223625954293252120) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 9150593966940080570422) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 860280998456541222) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3260777) (lf 103361072824356) (lf 13624500363)) (node (lf 57728185999369) (lf 9298122867041077215256) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 8855419053356566134862) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662549) (lf 122607492546610) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 1116999921649516590) (lf 101162049536048) (lf 12013707411)) (node (lf 16308920467) (lf 9150548916650155622428) (lf 16308920467) (lf 16308920467)) (node (lf 6510272597) (lf 801715506838388744) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025499227619388) (lf 1098987168514957382) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6107144219) (lf 6863008529720864587792) (lf 8117450201319434911804) (lf 6107144219)) (node (lf 136901614182553) (lf 9298275998224501112872) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827035) (lf 860285395295158292) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 846751502105542664) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 81369364037652) (lf 9597689991)) (node (lf 303139) (lf 7822203197156533583896) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 9298113878533520130106) (lf 15503843527) (lf 15503843527)) (node (lf 138554573144292) (lf 122606687223846) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3154239499) (lf 3424633) (lf 882796790993518630) (lf 3154239499)) (node (lf 15772016811) (lf 8043537106642709839900) (lf 15772016811) (lf 15772016811)) (node (lf 7583965201) (lf 8855446078252865290324) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 101162049855544) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 5756068777307456864272) (lf 909835981346619440) (lf 14295408787)) (node (lf 134152768077972) (lf 9150368779262130241576) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733373595) (lf 1004423672310235144) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 122610311200848) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 7600923328666862616592) (lf 909834883848290372) (lf 51129237020685)) (node (lf 1548349) (lf 9150422825756193669166) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 105013293236244) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 76972793561100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098481635332) (lf 3408207) (lf 990883183660941348) (lf 9740061028098481635332)) (node (lf 96218610196615) (lf 7600896311467144855576) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107553867) (lf 9298086860234290741312) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 105014769811498) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 3539327) (lf 882796793409601574) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 7084369465202851627036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 9298167939321234718810) (lf 5704933397) (lf 5704933397)) (node (lf 8121131065) (lf 909834889686761540) (lf 8121131065) (lf 8121131065))) (node (node (lf 10268893319) (lf 6715317483540607893520) (lf 1098999263142838320) (lf 10268893319)) (node (lf 135801968418983) (lf 9297996775047603634216) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 105012756086796) (lf 6510321749) (lf 6510321749)) (node (lf 2056415) (lf 1098999263142862940) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 8265096187314162008080) (lf 120953259130960) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 8855392014166615818286) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 14965669924) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 828739302753501196) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 81369229459476) (lf 1138823)) (node (lf 1237135) (lf 6420169582758764707864) (lf 1237135) (lf 1237135)) (node (lf 96716463925156082222497824) (lf 8043645207327418089526) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 12818464804) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3408225) (lf 97863514603556) (lf 2885787659)) (node (lf 31338833174537) (lf 9150512885654113337368) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241787973) (lf 7896161339924160348238) (lf 6241787973) (lf 6241787973)) (node (lf 66528306159701) (lf 122610311200816) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87970662170764) (lf 1008889885857701912) (lf 909824986230177840) (lf 87970662170764)) (node (lf 11216124826914795094032) (lf 8043708243428550230044) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470204565) (lf 630578720997998600) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 108864469598278) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349909) (lf 9150341744470226436112) (lf 9002893914660080746552) (lf 101715631349909)) (node (lf 12416639129) (lf 8265105207707556298792) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266232520916) (lf 1098983321835044876) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050865) (lf 747672310303211528) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 828743700800012308) (lf 4630814725)) (node (lf 6510092321) (lf 7600815246673852039192) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 7600923351756606799930) (lf 1663171) (lf 1663171)) (node (lf 1958123) (lf 860285396503117862) (lf 1958123) (lf 1958123))) (node (node (lf 9887580933094851559428) (lf 3375473) (lf 111056043720740) (lf 9887580933094851559428)) (node (lf 12349415590) (lf 8855446045267516456984) (lf 12349415590) (lf 12349415590)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205973) (lf 1098976173398679602) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 878307492936286266) (lf 909830483788398640) (lf 1220629)) (node (lf 12685090995) (lf 9150593952646429409308) (lf 12685090995) (lf 12685090995)) (node (lf 6510272537) (lf 860290892048072712) (lf 6510272537) (lf 6510272537)) (node (lf 14020102025498824769596) (lf 111063492870218) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12550643867) (lf 8264961079325340647440) (lf 8117477222917199183932) (lf 12550643867)) (node (lf 33539064422427) (lf 7822239238048180518958) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321745) (lf 846758100181942292) (lf 6510321745) (lf 6510321745)) (node (lf 3482023) (lf 74773770665992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 990873288056651796) (lf 11208351879)) (node (lf 1315073083908046852) (lf 8855220865286147522584) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15503777927) (lf 9150566947541339553850) (lf 15503777927) (lf 15503777927)) (node (lf 7584210991) (lf 1004423674323501094) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3219847) (lf 990883183661023270) (lf 5301985295)) (node (lf 129204361715851) (lf 9297915703657241051164) (lf 129204361715851) (lf 129204361715851)) (node (lf 47834460741651) (lf 9298239993616737894484) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781975) (lf 882808887433527356) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 6862873421732043227152) (lf 111056177938480) (lf 10268876933)) (node (lf 31339772796967) (lf 7600878305864728363048) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1098983321566609416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 134148203995216) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 8265006115321614434320) (lf 1098986069003206724) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 1004423673115541524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 828739301008605196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92918464454791) (lf 3211601) (lf 828755793682972708) (lf 92918464454791)) (node (lf 100617059360903) (lf 8855274908481676066840) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 9150539929242110165056) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577312605488242360368) (lf 122607894986800) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361882121) (lf 878301992559493136) (lf 91266445082662) (lf 44531361882121)) (node (lf 855780147877691534) (lf 9150404801462079504412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 9298276037806919712880) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943288) (lf 107758515519556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 7822122127965194256400) (lf 882803388868755506) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 8265006128515753967656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 1004403881369075724) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 134155384815720) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 8043744265628499492880) (lf 1098999263142838354) (lf 8117414157133615890572)) (node (lf 1548445) (lf 9150548926545760272430) (lf 1548445) (lf 1548445)) (node (lf 7852564549) (lf 101161445556260) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 7305757406889440149516) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3195187) (lf 747678908983590932) (lf 1597579)) (node (lf 1826959) (lf 7600761203478323494936) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268019740704) (lf 9298023804341949300790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738601) (lf 120952655151140) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3514795) (lf 909828284765110308) (lf 9597722763)) (node (lf 26940786647049) (lf 8265096191712208519192) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495245659191197764) (lf 9150539936938691559502) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 13724936103172250681444) (lf 134155384815664) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 878307490923020316) (lf 97863514603568) (lf 3422724115)) (node (lf 11289920815357227327522) (lf 7896161312436369653788) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134154714382484) (lf 105012487553032) (lf 134154714382484) (lf 134154714382484)) (node (lf 16846250171) (lf 108858027163718) (lf 16846250171) (lf 16846250171))) (node (node (lf 720660063086346376) (lf 7084333429808762830864) (lf 990893079265935416) (lf 720660063086346376)) (node (lf 136901614297241) (lf 8265123222106065813544) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135028616763703452) (lf 81370236092436) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018081) (lf 846751500763267080) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 846758099175309332) (lf 10000375941)) (node (lf 15100813469) (lf 8264898033328603856920) (lf 15100813469) (lf 15100813469)) (node (lf 14295801989) (lf 8265006138411358617658) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 860290894061338662) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3506545) (lf 6979977252) (lf 86321394720901)) (node (lf 1400875) (lf 9298239960631389061144) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 9298276019115222040654) (lf 6510223439) (lf 6510223439)) (node (lf 16980549845) (lf 1004410481391730744) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981044251920580612) (lf 981891934036115520) (lf 103361072824368) (lf 10182981044251920580612)) (node (lf 16443220147) (lf 9298275991627431346204) (lf 16443220147) (lf 16443220147)) (node (lf 8120868889) (lf 1004411577682149384) (lf 8120868889) (lf 8120868889)) (node (lf 141304224719069) (lf 111063493050442) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627467) (lf 7084387473004291375120) (lf 1098981670956695612) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 9150404811357684154414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 1004410478975811604) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 666609716033650700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 1098959680724336660) (lf 13356032135)) (node (lf 1315106069256880132) (lf 7600878297068635340824) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13356277897) (lf 9298239979323086733370) (lf 13356277897) (lf 13356277897)) (node (lf 16175194319) (lf 1098983323579875366) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3441021) (lf 6936804525309719674918) (lf 13892722831)) (node (lf 1400973) (lf 7600842270470639566876) (lf 1400973) (lf 1400973)) (node (lf 102157552558725185994768402) (lf 9298140915524447191126) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 122608163635260) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 7895891089861657165840) (lf 5503582256) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 9150404808059149271080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 666609717040283660) (lf 6510321755) (lf 6510321755)) (node (lf 115457138689183988937637950) (lf 12818645074) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 7822347307946563190800) (lf 990899677141106756) (lf 121506572230805)) (node (lf 139101174472891) (lf 9298023799943902789678) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 1098983322371915796) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 76971183046668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520455) (lf 3277139) (lf 97859890708516) (lf 11342520455)) (node (lf 1035927981531660455) (lf 7822284261949826400280) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314768011) (lf 8855401031261475225664) (lf 129207314768011) (lf 129207314768011)) (node (lf 17181843694) (lf 122608700391472) (lf 17181843694) (lf 17181843694))) (node (node (lf 44533509529617) (lf 878307490117713936) (lf 882798990016774186) (lf 44533509529617)) (node (lf 35737416622121) (lf 8855274910680699322396) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852499029) (lf 12818571300) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284664) (lf 122608700506180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7896026202252887867526) (lf 9150287701274697891856) (lf 7231970454783723536440) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 7822347321140702724136) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 891817738975625228) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 8117197971152999383048) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 9298122862643030704144) (lf 778267) (lf 778267)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 107764957872164) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 7453367388276404027404) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b42e15343886a4d0a99ec39f26794afe11e92bea4a716c4929525b881a496a916c04324594d6e330867e91a3046402b82808fb723443ed42fb84fa0a0c30a82fa8fd71fac101535982824b26964843a900f2344403531182e64c440cf482b91a220aa91fd23f06414d5e1208118a6ab1a849a9c43b10ae23229a8c11f26054d3e11e8426a69b090c213534b8faa23229a4c057267e0a029a3c5ff08814d16029805f08cd4d0e02f861b08b94d0638b871106694cfe07280e1004110ee215843aa67b1034368817106e917062c785c0a67740ac89e81cd1fc124b60df892ca67313b4283850320894cde38a858d0e954cd620780dd24954cce0b99312a66308a41e881ad03b14cbe27d91d8a65b08ac45081d90fcf213c3f3532b8e2e0f1a994c53b0a6231f2993c53b0a622e5a992c53f0a7614c455453238cba196c2f65321881a05c41b848cf91a2233a98fd31f264228d41c08a30a6430e341c38b54a63f0e3c1c2838b14b94c76029931b8076024a98cd04b09de477298bd05d23c213e48fb5303885600d409f92c908754c069819300a62b06d405e81eca62716c436b84530a594c462d8921b25f21b5c296530f848a0682986c0b512cd4c2e54483d114f14c262d682450f3217021e4c40b07914c1e102820f03394c1612285c0a6074c0c1c4837f16bd4c0e5bd838318394c065348a4306fa2a2297fd2f725f14bf601d816325f7006404952f980a60a0a97bc6190c2a1df297ac2cb078d0c8612a8320a5e708e40ce52f186122f72977c71707914bb63cd8424a5d71824024862900de22c43dec8930f79216e204824307de1092409c85b10254ba606582ee8797102c1e552e788161c5c1e552e5836e07ca971c23b0186045a17ec40f05f94b86204823d08414b7e2f98628a5bb0be496dc6690cca17b22a3c5250a8d17163d185c488531e9c21452d98be610ea8e6c49b0932123c8e64f7b9ef63e7407b8fd69ef703ec07e8f7aa5af408c0c28f9ca5ab1dac3b08704a5a705cc29543cd88161a2c34683cca5a30814107819ea59f094c04d82c890af224c42b52cd824200cc27d92552597493c09f47d591261f52964c8590faf21043eb47238bc2178c391521b8c36486a25cc5ad01be12e2963c4090f4e092c21247b789a21e3c32b87b6a58b1e9c961c24b084d22e63c1870b0ad21ccc33c88db11ba22e2960c0dd022d4afe1fa92bd8f36109a95dc78708354ae62d2878f09a216e295bc247084d481e06180bd240e015c01052b590121fd2959c6850a0e047c09f83212563046c3e752af8e261e543be52ad886a16cc2d8845ca517092494552a98f4e4aa240ec09b058d046e46a881c822b046c1048114a5570c0c186899ea55316b412585c4a54f09040d3c0df0225068e0d18207034d0d7e202835ea54b1c1c429526f880249ba951c43500b203a422e52a186c6486a94fc02124420cc41ba529d814a120a94dc1b9036a120a94cc5b1244600840d98220a52f210c94ac8e910254a4e2d285b903ae4a4644b87e191ba1f82947c17303494a3642d886c8e271c4c38885eca517037408c5289814a1212943c40908514a1621a82470232016406f845ca50706bc2a652818cae0c0c33d527f8cae098c177523d8b6603a491e527d814a121a93dc43505fa12e402f845ca4f31c642aa527781ba045293ac5a5046e49bc2dc92739096227644f889ca4e3091c08c526f846e107a0fbc5af08161c843be41f583ea08140fb425d8bea0972936c611009a112a935c241034949a6146926784b6499603687b98fee1c1e46b87b88e071c1c3b18702a4c70a9c12d52618f5a214292fc2a104b5097e127802f04bd4976127825e8fa708e40d047b190aa1ec43e98140a4b71b6c0be8374a4b306540c78220a4af13ec0908140a4ab17e412f52538db605f429552518282493e3fd924d916a1f4a925c66105f9492638a8554a48f16b42e247b5886e1ed2922c05b05051ed632180af09091ebe2f887b90f7a1ebc3da88c511621a842e78628a4871c7c1e35241825a04ac110523f903a2354461523d8cd612e291dc40f0cd60bf291cc40f05f548de2d9866b0979481e0ee81e3017a088409580c7004207740f19206a46b16cc25c485b91d222da3d6c7ad10b5001e00380010c1609a2433c8bd10cd48b6219922c90132354404487f8f6221fa004c009000248ce3048448a46318a4455c7af11551a7631485cf0d39208e3d8882290bb1ebc42e522f8dd618a2401c8d7100548b6300851708810bde20782f6a457200c46b880a90032354400522990422036466880ca44f182c314522591361f2645e87c8a44705dc0bd8020a44305e40ba8020a43f05bc0b68020884f1024213521d8e2a06e42aa521b80be0a0a90cc83511d2236220ec40108391ede44d87b7117619e203bc0770106008290bc53d0a7614bc556521593e627bc29a89eca427081c10781f2a327484c8c984932335484e24a849d231948460da81b9090d483e00d85e50509482e104821103e5250e28484f1234d096e127825a925b1da43b082d10795249e3b48761036e0f22483c907128623fc1848926920f482c4968305120d483618383111339482e183831111e9482602b920780b60882902c307062226aa901d2030a7614c466c520399da14bc66e5201808211028ffc4eb09fa415a8fec2370835) (ReplayFast.packedGroup 6 0x1f9442553c5a78a10eaa02c209248d500e9eb82cb084e081410493d0a8031db49d34145828a07b29b8c7a5256d01de03b81b3248207b294cc79926e102fe05f9298a7ff0afc1dfc1ad077d4ff632b88ef102619e20dac1b3036a008295ec1730a590efe1ea83be90d7091c95e47cd8f9a21aa437c88f10dd22de45b8678a7f71b4c3be53f988de4fde32c84aaa7eb1c6c1e493f38d1e1df29f8c23d27df1e9421342ed8cb20bb29f6c62927d722ac3fb53e98eca0bf29e9c1b727a54f9e38f83caa7cb1eac3fa925ca7c7032c32b92dca7c30b2c9d3821125cd4f7e0d683d103b54f761eb878708394f6e11393d902230f5408853d98af21e142dc53d785961d843b283cb27ab08449d347b786121eda9e9c2cb27a34e9c3b683caa79f06b41dfc70d077d4f363d185c2a7931e1c9e453cb8f4a19fa9e4c41d278f1ccc9d6c8b5108905460a8814500414d963c7936525714e063c8938083fb07f49d653c58ffe21622a6c70f08de1532041c083018204529e1d22106ed4f060478114a77f035c25653bd8e4215629ddc243075a4a1a9dcc2e102294ede32485eca76b030405d8020822306b42bc822b112e1f8405a81da8117022c1208110a76713441889378a76305c41ba53af807e031a9d6c41d0f96041a9d5c0db02314ea606e93a7859648e29c0d381274b230433c53a38f0616040d7870b08de1ccc420854ca7431ccc3f3c7e711c94e7e06f8118a4ff49fc0ed539d836215329cdd21f033d4e6606e92e2a72f082410b819ea72b05c41bb5393889e17b29c8c05305014e3e9b285b8a71b08fc923538b8caa12aa9c4c2110225210642088e2a54f02349535387889a12da9c2c13903b119f63b9852c8cef19f43a88676a70708ac2dc538184524dfe3c8841c8f971f2c425537d81ba48e29b8c59326e14dee06e936aa6f31e4c20e9273a4e616e29bbd14909323f82948c1db252216e2460c84d11814dd61229246a6e709249235371847e170a9b7c5b9113b227445f536d81ba0b2c9b5c66124714da6335923885df1964177536790fe2152859c49321654d9639988b5112d4d8e95c922502114d8614d909088531024214535f8f66225298fc23d250d4c66027805104414c061219286a5eb04dc0ce52e98406228a96ec1070cf21f3446052d98cbe12ea966c01701254aee2fb9354a567113429652ab8cbe19fa94fd0850bee424a949c03526a94a0e33082f8907b20f4450527f81660452903c03f240d49ee207927aa4eb103494f469d8be21a72934c40f25b9497e12a92b2a4ab08ac9495233805249a28fed339263123be181927e91db100493a45c18b5a1702475c02b25b123a620392e891cf103c97a48dda63e4c0246dc30f2555235e20092ba91ab093c966481d8c6a2072466c5a72505231e2169232917b00cc92a489f8bf2497212ec24f04b9224e36686fc912317d492f4257849e095a20fc401083d0bb620382ec858b094c16242c984a60b22163c253058d16e62d285b8888b10b4222444b885a112a1b0c40506c109ae128826a84d3094413442ef880e0bba1aec40506b90d6e202835a85e3101c1784259849e0962161c25305850c8e12a8322863f095418f484f880247f220dc401083510662008418882f100420b44e188621382223c42d088d1126216844889bb10c426e44e58862139226fc43109bd15362d3854c895716ac25547e9909e1fa204ec84f01392136427884c907b213c41e482f909e20ba3e6c84f0f99080e44f82028fcb227c3f24869913e21a2439c89f10e5210644f88908f97227c3e5481b9082206a3ffc8410ffd1efe42087be904f2104413400f9126003a3e1c8930f8522064498880917722f445d4871917a21c245ac8dd11b5223e46e888e90c72374431483791ba20da3f9c8e90fe51ece47487b2911b23a4446486d91d221b241ac8e9106920a64748828914f22d44634889916a222241fc8b5107d20ce45a883290f3233443c4819919a2062443c8d7110d21de46b88769063235c418481791ae205a3f8c8d50fe11eae46a87aa90f7235443d475f91de1d7a452c8eb0ebd228e476875e8fe7239c3af45d7914a175a3f8c8a30bad1fbe45385d684071fc410147ed8fde080a3f4c7f304051f063f682028f671fa4101409d8f820272007c7b3001d1eae3d5800ea6bb010c2898440877b100c1de43bf88060efa256c5ab0959138e21884e2a3ff14148ff534788664d1a995c40b265549262d792488b8b16b42e252ed88124bb2214c24b08514c162d69304a40310cc90052d38b624b4a977c40b25dd216e1d1885aa543186c95052b9846a4ae2937c79324dd4b3e31a92cea583091c960529b886e4a6a94ec437253949f621b927ca51310dc944526d885a49b293cc5af24f1492e207924aa487102c921521d8b1a487217cc40f05f112f62d984bc8aa316bc2a8444188661102244c4370911120e21b8482890310dc24044b78b6612da25ac5b3096912ee2d984ba86e710341b94377881a0dda1bcc40d06f10f1e20583c6878b102c1e2452d8b6214b2295c5b10a550dc6206837086eb10341ba445d886a1172242c4370909121e21b84868a4f16c429345298b6214a2211c4090845109620484248843102421045598b5e15622aac5af0aa9154e2d785528aaf16bc2ab5211886e48422dfc5ad0b7d16f62d685bc8b87)) (q (ReplayFast.packedGroup 6 0x1104a834921819e38dc49083b505be38ba490c0d3019e38dc6f28e590bea00cc92e87f50236544434fc3230d0e3942067c1c91cbe39646f2840b08120cec71d8e51054a1a7c06789208d3f379472c81c91cbe0cec71d83cf0bea034c019925d0ffa1f54a8881370416084c20684091ad207b40e68aef02760e1ca788b0e819f072472f8de51cb217d4069803324ba1ff43ea9511019e050427c84f51c86072c72a40cf8392397c6f28e590bea034c019925d0ffa07441ea8e55019e13e472181cb8c02544a0e4c3cf1bca39642fa80d3006649743fd88a70ffa1f543fa887b2a2204dc680840b07fe103420784090d2a542c1a9835106f60c6c728925709f613840e681c903961a8c6b483d5180e2f0c16f81d51c5e0ba471940d39cb2368c06983471cbe1bac6f28e590bea251c14382590ff6229c6d180d307520d1c72f950b067238dc1a18e3f0816103c2048c430d3e1a841da83d509ce38bc587863d05be05749a382d91ad2390c05784931c91251e6d180d3068e397ca8583391c6e0d0c71f8de51cb217d4205840f0812251ca63825916c61fec1da88a71c5e1a8431e82df09ce0b646b48013015e4d1ca838e48a98f3964a718de4988b1fec453869e928f0d1c3758e5e81a7396471d86f501a524ee206840f08122ecc1c38a4a81a7034c6f28e591c760a94205840912430adc5b140d392760d0471b8e3b1bca396415285f504b20d2471f87f7115610241da8e2f01a61ad435486b9056e24844a38b790c4a191430185ec928f19bca6340d39bca396471d82a50812034a49dcde51cb238ec15287690eee102472f86ff0dda034e15b8b7a819f1f54a888de50066093c680840b07fe10342078409027e050411280d318f230e45ea8c1312761ad40d6816718ee033ca4740d38faa37940199511028204fc112824f1a02102c1ff840d081e102435d86bf192a251c6228c1f17be523c0d68167019f20b410180d3019e003aa8ac4ef1ca1544e2889200aa230484728550f8a721382a86c63b0c9d542e3418e50aa131bbc35055078926390a001c003000a0b249148322aa0b32441c38c1aaa074d2c09f5501827e4d2c35054ffa46a1172a7ec07301ee3932a7dc03329f304fc927825ca9ef02440d254f5806653ce09f924f04b553c63b487770e0953be30492dea9db1a1c09484e0a9d7497435094e9914e1feaa73c60129cb00f422054e3854238caa70c7690eee1bf2a6fc40d081e5376029827ca8a7195ca2954db88061c343f954d99052210a9f9c69127e5535e3868732a9ab0cbc09a543380424cfca1954d38066095aa68c0b5044e076aa67c6ab0d7a4b6aa66d23905fa0b3c13885eca9971d8c29654c9a48e082491a54c78c7a193a9fbc0d727ed4e4e91a84bb08f24e4aa62c173033d530e1218420a98300a415185f9297f01bca5ec7b904b552ee0e187210aa952e606c80db004102060408075004152de3e5841ea96b06b438683bca9670fa497354b18db20de2a57c55f08de12fc8f354ad87e2109aa3dc24701ba529ca3d9238907320ac41c54ab8ec65252a54c581286d529e16f92c0a94b2b04a1b8a78a947091ca4654a18af22e4aa4fc2a3212152762fd843aa9370e943d09286a86f0f54a1b4fad9f5a526c852829f225d526e15682a721013eb67ce8fad05423e22a4cc3eb26e1525e386938ea92b4884010832706e951ee3b2947aa9270cac1e45491a44614b2a47c38702ce1b1c1b0548d87d61082a45c5390a7e330aa44c5611459521e385938ea79f2dac5d693cf15a52cd62ba85770abe2cd2a42c5750aee28b2a41c14f004152060af81eca8ff4ec40b8833d034151f62ba85770ade2c9aa3dc3eb084d3156386870b18a951e61f7886aa8ef06dc1f181eca8eb08fc2c885bea8e751cc50584bf13d151ce26684c3196d51c62c385c2a81f039c32f940ea8df06dc1e5546d8ec219faa35c9db098e31b2a34cac10ac22acaa33c155033d516ea2d8cf2a8cb19ac07484baa8c7117c15c546188be0af2a2fc837108951760478118a73b1c3c9ce545b897e32eaa2cd4591416132c5075459899a133c67948b7844e1e0c05a93e28fc71fcc45b46c9816a089c26693d9020f489408341d582d61b24101882d06bd0566072827705f905260a48159004103be0d68403044e1f8c0ea80ef01ea1f043ed818c8fc71f8c3ef87db0f6603c40c654478cd6511aa2bc7a70b854d963869364a8ab1c2c3995453861219e2a28d43903b12cde2ba8581166d513e0ba837090e321c444d544d82fa14b2a25c0cd01962faa9c7c785271d512699f82fca88f03a417e48758fd221d2a22c16b0d924ba2a21c1bd044151063b08765287f155ca1ec2112469315e386870b18ad50ee3f381daa8731f9441d5437835a1c349d081daa86b1f9c3985433859a48e2a18c173256550be20188350f660ef40b2831b06e950b617e942b842e0ddaa01c3dd28054da60749368a41707d490581f32856044a9e6c23f279950ae01d8079036950a611f85c4a84f01049a354258e3e0b4c1e553f588164fd2a11c03b26320082a10d3190125507e1088118a83b09242e2541b8b0244f2a0cd21b08d1505e0dc858703e54de611b9378a82b036408b541383860f22a08c2490f32491aa07c4510975503622684609f2f3edc7c6828f1f2d502e09c81d6883b1074a04c1db280f) (q (ReplayFast.packedGroup 6 0x548c6fa953f1c521bb4a778287055e537c68f55239c9a54bc233418984aa39347029523031238a4284843b10aa229c96e8df506720d0c6f88dfb0d0a1cac35152dd881a102437694ef18ee1bce1be8c268313548c7268e050c120d1caa08df510b21efca8f8d1f00920abc22494ef0c4e54cc03686f3099219540c0838d0312033449d8309093a4b72a8fce4d1c0a537c143951e801322a445887ad10ae0024aa08e1caa8718ec9445541aa4610ec2788e16aa473934702840d081e0004018802b1ac6347c02982852a46124470540099c4622c442b95191b3a22a40048e292a7f17f4a9f40098f5a3934702842b0ee2084c206840f0a0623ac21d8d1f000200c400480532a5e358c1428df52a461bb4705855908de3332a9fc40d081e0d1c3a186c30bc609fc14280530579546601a843b09f2385a9a8c5fd241f1d0c36142559c9a3814304842b081a103c2739351050e546468f80532a5e0a146fa85d90bc254fc45488b10f5a215c21d80010062358ca918e0b0922387412a80351b390956206840f00a60a142f1920f081600ec0a78021066a37c412a80a31bd218d43f886850a2a38a2a9fc60929de189c376866f1c5254f635f864eaa77102c20693032a73047408f83351be14d462738ead2a6a37c40c0815b26a23672a8cc6090092139c21588eb10a21eb42258853115621643df802b2a3253baa9ac40d081223741d88df49a2b39347028e23081a103ca78952f0752347c13e827f1d5a005c2f08df10816103c16c8de904aa0124304842b2a6a21443d68449094e12147058e170c6a3452a9ac42b11d654d471483472a6f14146ce553589ee385aa95c0372a56096aa99c04900dd54c60198183054652fa789c2df2a2e35fc2498f12aa5f0acca6f552d84b24fac312552b8fee22aca775529a78a096a756c40b081a103c13e827f00323ab2a93c8570875549605182d8aa4717843019289094e1122a90d51104b1547e37a94ee9a83544492e48c79c9a1034207827d04fe537c02280170bc234f46a08485094e231aa8ece4d081a103c3018609050a014c69e551b8896546629c806eaa2f102c20795158c8602bc16c442d8bfe10b2a89c7f504b154469f58626aa1700442204ead8bc60cd2216c0cf085a3ab2a83c54119b137162f88dc4a9fb112c27094f990fe217aa71c5f527db4fb412e52eb9566157c55c4f518052097279bc53719d93c5e0ad819e9d5b3934234442d885a3934a6f82b3050e3c5c7a88ec31c22182437a8e858bea18a4735c8b30ffe096272fc5390a8227e272ac9fd12ce14dc5054e378ed210343bb84091c6d39462f886eb25d5390e2d580d7040538fe4aa838112b138de1d886bb0df938ce0c2806e9bcb047ca7c4dc58d0a251a6c1c8810ff9345634387f0885b3934205877b043a103420784bb1bca11040088013002a008c021803d008209f414282870bc2178c16c8485066a34542478dc51e2639ac6a08e0b1d5a10b412980970092047c71994d29a2b36446ae8d7f1ae6360c68a8d631ada10b412a811f0092026c12e8e33801e1ff26f2ce4d1bca38dc7198e3f0ee2084c28885549c6f1da41058e430b8638dc2468e4d1e263cfc10c877b0ed21ddc29685b71e6e19fc74285250ce23382726c40d081e392630d805f0509390e6f282190eee144429593431c7f1da410592471bca1ddc37e846929be023c15994731c7738ec37a86ef1ee538ee76686eb1da538de2068e372436537c2344e37843a082ca2e8f6b0ed2082c2e18de50eee38dc6a682b30e0a3b2437a94729c6f3dac10987710aae1da410585c30ef619fc74a80fd0ce2279c50494af140538ce206840f0902120c2f08017050937963bd821d081a103c25d844f08a20a126b4c63b24f9033e3b88213019e3954726849b091a35a472480a51b4718ec2aa84868d3f005c06340cf9bca538c72185fb006e49743fa887b1c9a1a7c6d180cf0932122c6b48e490c7649f417085491c7e38cc72884131c760d1c19c8e5f1c6e542c27b812909c5538e34f8da3298f010c28993469cb3062c0374e2f8bea00dc2758d01a78a4972490c60908891a7ea8a95111a021fd408d87fb114e379401987fd0faa050409f89211c5e1a7c72f4e2f819e08a4a8586a30d420f5c3c3838d1c7e106c71d8847066e20ac71b948f06411a7e6f280332a2234043fe87d5027e05043fa811b019e061c71d8345067638fc71b83d10d3d34963408322924324846f24d019bca00cc92e89218bea39620e4c187027d034e30487f0819f033c71f82e10392390c68080d30a22248472f40d38392390c6b48de51cb217d4069803324ba1ff43de9347007a3494153818529f934066b480cf1c7e379472c85f501a600cc92e87fd0faa544409b820b0426102472a81ef039e05041fc857b1621251e37585070d412486a858de51cb217d4069803324ba1fec45384e70dd61a820e4cd69019e38fc1fb81c91cb2379471982a107f217d4069803324ba1fe440c87fd10ae124c724863b016a0c64337864f0bfa397c287843a839339646f28e330542033c71f85f501a600cc92e87fd0faa544420481411592143c15b83451cbd033e6f28e590bea034c019925d0ffa1f54a8881370816082c109840f08120f3c0e48e5f019e38dc4908d6903da073457c8141076a139c717863d05b2004c05785fd1c92) (ReplayFast.packedGroup 6 0x34461459528918f140c2758f648ebf0024147875f006e231c1a0833904ba1fdc45580090c1634e2685c4f70d41305637686a0918f1d7c4638dcf09d600dc004828f15c34f1412e48c7918e1d7a475c33b056d231e01b8009051e0974417c7fd10ae1f06282843a8ebf002414782590fee22ac004860b051e189c73d86711de91b9e1738e7a8dc3102c207863d2a49194e00e83348c6719c4313460f876a000a306c6090c4d135e18483111495129e36f83b088931ee4a69442d824204fa20aced306823a821dcc40b081e033a1dbc5e705b1095638387f704ad05a609081688313062ca9941698816103419a868d1ec9048e0908e16812f025c04c8e652a2e3bba078c0372a51033e171863d05b10026216800900db01b42fa85f31bfd01b678385fb1c45002621680cf1c9a002412781231e0e3c9c01b81892a5e3544024825504b61fd43fe87bd10ae01bc036843b1d3208b43d68809019e3934793842d1e0e54bc6a8804906f610ac688840b07fe103420480f101ea364416f82e11cde3b940b484d707522d545b181670c6505a61168d1107fe0c1420a881d1e7e18ec94484a70892111c2e6860d0c1e05a416283b9076e4ba226bcd11019e393410c840b081a1ddc20784090ca6301c5d982c10a5a3d7c3d584d71829194e20583ff0812059c319853f188518ce1da83b706b620ac3e042559aa20a7c74c41899d9a062414382a329be35420c4cecd006e3934793840b0ed21ddc204825b0ffa1ef40c48d51009201bca98806d0302376431986ff06820d247598ee51d320af407a84131b222d8c16f82548c673b342068409057a23720c4c03704b61ff442b840d081e014c14285d90bc653c40c44255876a39ba0c4c43b09ce140c27e8f73241e3daa091c0cf085a00243b4877702461b7c31986ff0bfa1ad432982550ca61034207803704b654ac3fb88ab0dc2018c0c48603057a09fa370ce4d081a103ca8e8d3d0c4a014c33782850d2f17843274653850e0a9415394df1a6518ce067842d2a45062601b825b0fee22ac96f4123819e10b4004824f03122b842158037118e096c3fa87fd0fee1eb408d87bd10ae22ac69488eb09ce143c28484f71a9a355c96f86270dc21b9c34b87f10ca6048c024951a82470dec0678e4d07fe342c7898dc11cce0ce41a186331d523b6c3af83b5105e0c8c18f812306c1355e726840d081e180c304827f050a370479183a70022011400c8e8102c601b407a81eb1afd35367268d4d0c123c726a6c6951a7338ec96f4d29801200dc463825b0fee22ac34a840d081e547469480532a5e0a142ec85e10bc63464313866f1a5b0fe43274d299c9a34f4375952a918f00dc215824f081610342078287054e09f413f94df1d5a547400b85e11a5a0b643428d2924ba1fd43d687f10c6a231a570c42d019e2b8412c87f71156033c726842d1dd618249174d1986a634541a64189819e10b4004818909ce3464680c0371a01346621680cf1e1a17f435f825515c30a1c15394df1a7109560678e4d085a3bac304824f081a103c12c87f50ffa1fdc40487ad0f7a22ac31486270cde1e2432785e10c7618f41428eef1cca0114029881d089234e432b84a90052060c0364189819e10b400482551cd6062212ac40d081e102414382a5054e09fca6f8ead1a66355c2ec85e31a7234b41a383b10d8634640c08743023e353428593028313033c21680091c9a062477586090c52189c12a8d3900522b8212ac0cf085a54bc12a4ae1819e10b400482590ffa1ef43fa87ad0f1239347758609009201b422484c90caa060c57081371c092b86786866f1e5a1d0c78087451daa082c109840f1b7607c40e8850115c13cb62fe86c31d93179c3274e05885a3c346dd834704ab1bd475d4189819e10b40048e4d006e096c3fe87fb10ae20fc21d81891e5a3c4c73382551b820d041a4953f1d523b6c79183b50afa15ec1ec425589f23c720c4c0cf085a002401b825b0ffa215c21d86090c4e1414067842d001254ac304803704b61ff442b843b0f7a1fd43d6818904aa3464a9786f51b61095612a952f068e355a12ac66f081a103c12a8053050a17642f0864f07f210342078053050a178c68a834d2a7e13f437a8ec89a2b102c2068bf1825e0cd212acd572a7e353424882bd118d062602495330a66112a0c1c30928a6204c47440099bfe388c2158d1504aa00240c187ad10a254646ce81891c520d1ca9f8df51c3a547c68f84fd11d50626215818929be347c28188ea8313393470282870dd653ba0c1cdff1a2a388c12a80091c9a3814304840f081206246ce80352a3221643eb87bf17e2387428593fd050e189c0c18e2925ba37d4a978d1f1bd60124036953586220c245ea41838cde38746ce840b081a103c2fe8183050a17842f1864f0e8a37ec0e895390281060e1438e1d1b3a3934702820b0426103c02280531a3e54cc03681831bea0d146fd81f11bd607441848ae097e337fc68a8e2304aa00247268e050c1210342078bf11c5217f43a186c30bc6179c13f864f050e19bc3134bf1831236746ff8d151c4609540048e4d1c0a182428792dd1bea54bc68f804908921bac5f853fd881a103c13f95350bc60604a9d4bf18c120ffc206840f081253bc3118c77184e2fc417f87910982035c9fe41899bfe345471182550012393470281891c3a)))) (q (q (ReplayFast.packedGroup 6 0x254007826389ce303a04ac00f082a048c6bd82e11d4600246dd809506ae3aec08f80331daa20fc92e85c90b961b8473283b529a60c8c1318821101a0b1241fcea31b76047c01984e70fea1ff43fb887b0faa22ac09f8181107e0a1c08f84e700123bec34384e10a7201b49138f06907f103420483b10d760d4204ac0091a7a00cc12b811f0fea046c19086871df5003e04a800f058120be2fc868504b61b9e19083ff82361fd2160c2e11af5003e04a841505c2003c6ae404b803a0b62007c1231ae6003c16e8d6c801f047c67c85fb006e10ac282800f1aea0d143738d96801f0024128840b07fe1034207840906ae0a2c6048bb71826096c1dd82e705d60b041fb83f90ffa003c5788c29009608a49ee87ef8f66210a3e0c22908391b9e2fd8037001209449e288bc84cb04a413243d9806e4972132c68709c5025620a809504ca3b5218ece43114509966da80370bf620bc004825b051239e204ac415024600243738d7b1ae6357401b85fb023e49743fa87fd0ff61fdc3ff811b0faa20fc4558351012a0c8c2e7868104ca1b7c6c8828f25bd09962fe93510d86363439281d107b1025608f80950a0a050204ac3b51ada047c215840d081e10240e883d507a236343a18c1f17be0c7400482510816103c13382650fde1eac317809505b11b9e20a81230f8236ec751834b06a21b9c37085fd1cca0ed473d811f0012102c207828905ce534c5a187f50752046c69286c28dcf36ec004840b0416084c20786e10e86399478081f1076a07443738ada8f8300dc2fd925d0ffa215c46387c11b5d231e01b85fb24ba1fd408d8809181e14146a883b5118e0b1416185d5001b003419148c7918e0022607c5fb1a01231e1738daa882b048c6ff8d63082a231c6f88c0f1b3a34443708de89a2337d41a38e290a0637ec68883b50d0a0c8c4128821110220349678e0b1ad215242718e16981f37ec6f8813706a2303c0e38035023e14140a087cf249a046c42a86e11bd20ed419185cb0875309e19188270fdd303e2828c0f0d0e385a607cdfb023e1b846f483b50646209c70b8dfb1106138c60785490e8635a470e854b1c15303e004840b081e10243708de91bd60ed41738bd115b60f5c5e148c785c2358a408c7b30fbe076a3afd3530d4510566b184152a6e37c43af85031c511d7e3708de900120d5c205840d08120d246fd8deb076a104c60344159be200241ab8d630ee2084c20a85cb0bee38a440888c7178e36743af8e170a2a04a470e8555064235a44128e0b1102152c2714bc7823e00d409f92b10641231e3708de900120d5c205840d08120e344638c0690231b846f48811118f0ed41708dfa9023102c2068c0f0d76302220acdf100120d5c6b1840b081a102420a8d9d118e06044088c1318120e346138bc706921ad46fd83d318512f1e6f8800906ae00fc1bd8e29069a1a1435081e91186058c08d811d064120466f884151b3a2f1c7148e170d0a00241ab812910212f1e5e38e10918f231c688c1291c2d231e6ce800906ae38444638e29178e1d7a463c00906ae231a5e3c515092e387249dc3212a4e20923afc40b081a10243af48c78d0a2046190811b118654223afcc1314c230241a481531bf60f4457844159ac604dc1bd816985c20d2a091c4150ebe37fc6b18e17024638a41a0833b067e36746fa8dfb02d213e43708de9102237ac004840b081e1024173841317862f5456e83d50d7e2f7a408cd9d006a071c9ac4123882a1d7c6b18dff024634546ce840b081a0cd408e8e1709ee1a0c40886a1006a231c42a843a918f00d4926887f1037543c09f4811806a13dc9a941239c2e13dc34185e71a5237a409188110d46230c43d84e30a9249f4705809b0c6a231a408ce1709ee179c6948de9065e17ac004840b081e37ac17082e71bf61cac70e88110136382c6b4881b07a60f5c5e3858b15b5206e205840f08122f0c5ea83d50b162b72408c00905ce10ac128840b081e10244088bc307aa2b740f580bd018a36740108035028201143d587ce90230024173841307a60f5c6fa82c3067220446ce87d5006a0502091c00d0246367419c833d1bea37ec2f38d291bd2385c27b868310361a8449d8dea9037232c40d88c3007e34a46f480090ee2084c46386351c1602946b4855503d6031c0768deb052234e2463c8091a5237a400482c705ce37aa3afc4151bfe17cc7114415801210542fd85f91df63c3419d83411d7636ec145803302d2534c3fe87d5039313bc0e444159a9a10543af80091aae3d7c68888c705123a62463c037118d34467af84f9006e00247b9833b1a223b326d8c50501e1369e00a801d018d35fe0c294f29aaf373c6ab8db10676377c27b8dab006e002414495289aaf0024145803704b61ff442b8dcf09d610ea6a8c6e11b4d05a608e8168918f231c12d4d4d8ebe3c1a69ec2891cf5231e34184fb02421fd43fe87fb10f61f5445384e1027e14e4350441580120d0468a85e70bba0ce419e84151af63aec01f828b04b21fd43fc8809103234a47328ed50012231c0768e7b1a730b9c2098312918f39ec6948e651daa0024128876905ce104c40e8d391dde19bc6b480a50c9e4cdc063441586720d0418d88c7082a00dc9e2889e92770024207840908260b9c49d815b17a9105601b80091a22105269cc2e7062934a6205840f2a49) (q (ReplayFast.packedGroup 6 0x252c23a80371c4d252e2fd8e2689b32c7c29b8b2288eb10ec42884391ec610c42d685b10b5e16cc72e8ccb1986326c4a584d91c52178430187f108ea366a72ec1130b5a16c42d785371982397466485610b2e3db272ec1130a6e16c42a08cc70d6a2ad270ec6831cba495a55acab5199b3c2c6ec8f4309163d5255acf55156a36542478e1c956b044c3b385b10eea16bc2d9929d1e8612347b69427199a1bf455a8f631aaa11bc22f8f2b0a4a3704754c541195133360898513030a37722b3c1c70acd2ad608987670b5a16c43ba85af0dfa2ad479b8cdc956b16b42d885af0a72541a253c0552559044e2538113043608346668ea91d5a2ad47854ead88723aa466684a70226086c1068ead033e17f43bc87671ec6146c29287431e56015495685e10cfe193a756ceb319993aa666684a702b63aa47b68ead0a3e3332756d4c71d5a3d8a754cdd91e8612347aa4ccd9ec63aa46ca85ad0b5e3b447bb8683199a3db4a1385970b323c2c39281c703d617dc27b8ddd006a39740a14ccd9da23ddc6ec8f430226152c2798ccc9da337647a185ad0b5e37c47b6854b09d2332c2db8f549be316b42d78df0956b145c55a8f629d6b1d0c2d685af0a2a165a666c5ad0b5e332c3b387750dfa14d46664eb382b6129a756c4a70226086c1068ab5956a067a754cdd91e86123c7aa4e298b6216cc4078e289d43144c2cc4e818ece1dd43824e678b5e16cc72fc0af0c86122255ac52508be3caa2b3c7250b39129e2d784a70b5a2ad43928597022637647a185670d7629ae2d685af14d611bc7334a6b8b5a16cc535475189962a5206ac4ad0ea216e2068c0d101aa1eaa55ac5af0b6637647a18e5f156a11bc54c4e5f9bb23d0c25387430acf044c3b385ad0eea16cc37e856708de29ae5498535152d159e2d685af1562044c3b387750dfa397a253c4a71eda16b42d78a6b153a159c10682151d020d1c0f84e81894e0d142b34e6fa75a1cba253c4a71bba3ddc7b685ad0b5e29ac54e856702be0d0c7738f630e5613cc55244a79eee3db42d685af14d62a740e38567041a085409b850d03e20cdc1f68eb51c4e047c34280330bf204ec3e7924d0faa046c3fd88c90642096c3508355050e129a733cab11cbf14d45594a6b8ace3db43b78767041a085472f874b068e07c45354e5f8e4a0cdc3a283431d6a3ddc6ee8e27023e1a1428685f9006604fc72ed34b0d45365e0af81f08acf3db43b385671b2e1dbc3a583fb1cba16bc2af8577144939762d685af144e15ac5584e4d86ea0ddc1948e3b84ea17b26cbcf6d0b5a365c2af85691575365e7b685ad0b5e2ac42ba8ab48acf3db42d685af0ace29ac54ecd97153a2ac42bc8ab4953b158c2b68aba94d716b42d786bf1ec613a454e8a9f0ac628822b3ced11eda083410a85af0ace07cc0f8815f1ec635a47a184e90a962a722b3c21b0b5a1dd42d783fb067e0fb41ba85671562298c5418ab5070215c455986bb1539159e2d685af14d62aec5428a650ace0e0454f86bb157129ae2b0855d151629ac55283810d7651a2714c5251e550bb606b82ec9b8316c42d785ad19b216cc6e08ca48cf719ec2dc4e17910e214a089c1131bbf1de43b3867e9b3712047a147bf8b5a16c42d987bf13f212fc4f047bf899a16b42d885b309863292089c5ad0b6216cc70b81131eaa132c65284c913f1044e6ef80ed022602346aa85af0b62086c10685b3033e366c785846700564d0c72e804700d61efc42c8e291eda38ec66084eb1ec538ee2738515087617dc7bb4e298b6216bc2d68cd90ade15dc66081551651366e2d885af0b5a33643b38775245a1bf49018cc102aa144c59485771ed9044e2d685b10b66044c6cd8ca49c3b37647a141139c2e132c6ef821b041a02340cf8e170f1e16bc2d98113253a3d0c23780b3026e16c42d9855f1eda07ac58a81af24a9044e0898dde9c2f16b42d885b319c2329c25f8f548227087c10681129c231e3c26892b90cf7227433d4e0b86222dd2089c08d0225377e2d985b1151e16bc5538d9b9bb2366a6e0d29d1b3711bc7a14d77a75a1cc26b8d4bd00e50f666ca83d91b3635c437a83471aed35c67028d711b2a17cc6e088b110ae377c21d4e0589d6362a6b8cd711b29366e6ca85f31b36140c3758e051bbe4d52702c6831b1522be45388ae87b336546b080350be6141421d88590ffe0f646b34df18e86165a6f4c1ed0b3135c66b382a11ae136061aa83209ad736049a18d6a9bbf00dc6b34dd98b5e16cc6e7c63b090137062f985b10b6653bc6c09343244e35aa20ec7850e6d07f62c084cf016a089c3c183d7062207f420e4db58e42070c1e54daf87ae0f545364d9d87ca4bba6cbca252912289a6c8c79d0e09363608f8685027e4ac41914d758dea0a643144d73840a4e226b6ce5f1ca9358e2f8894690371f54440881a9abb05042718d5790f61f3a6a8c32304ca22044124d4d8dd6150a69ec1cd24a2497269cc63b090934a612788bc9a4b17841404d158c86121a688d3eb04b533e62cb81b90b4130a60dc855898130a9c7a84bb78ff6229c4a34af186c60a0a463c6090c5120fea7c84de90431b6ca26480f88ba0154235480d85a206fc1e243ff82520c8c1ff925c900b00cc1da811f0592203c40488230fea0c8c2e5925c8dc309a418b881910090b1601b949c812b0f54351400f882a) (ReplayFast.packedGroup 6 0x3652666cb330c12182c6b082510dd6227c2e385cf0d4223243ea85d7104604846d24b338eea1d9c6b086fd113e174c304860b0c0637a45998137030a360428f85d108be2bc672382b300a62bc2599c60b0c12175c3ba87671ac21bf444f8de904a21bac2e9876f0b5e00946aa8d6b10460d0c0af8dc3156a144c26c8d950e9633342a58b330b0233c26e1c6eb0b8e173c6934d818c12182c6b082510dd6227c2e385cf0d42230c08d85d30c0606142e88dc3156a117c7238eab1b52047c6c04dc38dd6171c2e792929ac318243058d610bad3696019813e9ac3358444f85d30c12182c2e385cf0c06086c10a834706760d144118da5026a00cc0908dc3027e1f3c926811b0ff6096c15385d108be391c7558d811b51370e01984330ef2087c0c285d108be00f47238edd0566014c9c88d3d004235ac05192389ac32ad471788229a7f07ac2cc489f8c12182c69f8251113e175c2758ab49a7f182430584ed0bad227e304860b0bae13bc27480251b2a072c6b545d38c12182c44f80251ad6175c2e984e909d613b46ca8ab5039609422e9c60b0c12175c26a889f10460a946aa80251ad61bd43ba87670e0a171c2e785ad0b5e2b8455a84d9199a34fc12885d31186232c43d87ff04b60014271854b1b2a07ac7504d3f8436083428b8de9154653dc5c84ae1806e2b82693c03726a9227e3058609113e29ae09085d6928f3aac9a18e38913f086c10681370342182430584d5030e1dd43b387050dea16b455c85b1155a14bc2d78ab30b8e173c2d99303156a29ac2af8ccd1b2a4a743a38d6b04a200b4a8189468baf16c42d98e5326863c822e9c5c70b9e30522e8c5b10b6634fc9a18d2689ab16c42d98ec1268638f2001c5af1ad2000c6b083d905be044c12885f10b6216cc26a93431c123c547558e69049e10bc34286350bae22ac74186331e35135608982510be235546f38e4b1c7238c4127842f0c6a394c26a83b506863902001cd6107b2355401281130b5e180c2e985d10c16182441182511ad635a466680031c8e38e4956804500aa359c69380291ea21fd416f8e3101361eac0948e528007044c2d885b326860b7c3048eab0b5e35a466685cf0b9a39a404d83431dba0ed4164800310121fd444f4d6b8b6216cc6b54da985664be26b3c28f054e349a6b0c3391aa9208e2d885b31b850f666aa80250b5e0f646b38d69245a3ad47078e03092238821ecc3d91aaa0d1c74043d987b236a46b08d55022648b42fa8ab51dfe39141a38ebf06823a9c343812906ae0c8440f882310061fec135800104b537c602394be9b5335541ec8da9245a3bfa6d4c5b30b624d0c1ec8da91aaa0094713922d1d7e48b477685af1ad23bcc0898eb51e0a152c2d885af0dea375e2928cdc87b3358408985f51aaa00942d7803707b2096c6b487fd10ae10ec75a84eb1eba124479c4da9868e35526b0cd5502260a8415283471ced355601281131ac236846d485f51aaa36fc01b8dd710b21ffc4488dac9baf16bc6b48dc9087612442738df11bad35562d78d69039635546e64da99bc638a42d780251ac235a46e4842f022636842fa824f1b4a37346d485d7115636b4319c5f5054218ca6d4c5af004a35846b48dc90c6a0b7c6d444898b5e16cc05284889c531a0c6e948af8d4222bc3124e27a45a35f26aacdd7091a372226ac1290d0e309a12fc047246500966ec80251aaa389c01781130bea531c26a8e7f1cc621643ff825e89ab38a4a63802f022617d472b87fd10ae397473184d51dfd398e75a84931e723d1c27b843a9cbb38a42d685af0c96165a714c11309ce1454a63802f0bea38a421d88590ffe395c74f8e930bea1bac34193549caf00bc4484e29805e17d473f8ab51e220a8437593ec89ab39fc059821f041a3be408b867101f616c42d784d49c4f00946aa94c71c06124c70746238c46214a501c60b008e0a6c13444d593e2280c26a89fa9b87182c3048d9b9bce4d0c70447478b5a16bc28887471b3535566e4848f1b9900960128d549b4b16c42d9860b0c1236949a18dc2804b009424a849b1e6933362d885b30c16182472593431e292ad62d885b30c161824458ce4526863bb226dc28f04b909462d885b31cc64d0c79840259e7a2ad404c8ccd02263dc4012851902263dc42f887670eea3d7437e86eb1b2a10bc2d685b10b5e16cc71385251e4a4d0c22f8e571a9e0944023829b0c5222a445887ab0f7a136c79b806e9c4f16c42d785b31bbb33742378ca8804b139c6ca8001000a00c40128f051a9e117c7ae8f250d061494a7e4ccd9e7a33346e0c043268d36562d885b30c16182472b93431e492ad66aa922d156a333424a8ab5956a3cf26aacdd7092a372212fc5f504bd188e4558622999b124c7824ab5893a3bca089c113199913662d785b3253911d62d685af0e861672089c475156a3d8c08985171bba06146aa845f1e5614942888f6d1eaa16dc6e0849b1b2911d655a84751e1618049168441008213626f4cde90b5a16c4663853719a137a62d685b112971504a4544d99b2a252c7738f63022616b42d8820d042a37740f681cd09de13626cdc1cb0b5a083410a85af245a37a24a5c94b1eda2ad423a8f0b1b3648b46ee4d9b88ea3c2c7b181130b5a16c427a81851aaa117c79585251eaa16dc661494b956a16b42d787478e8e165a23acf6309d6))) (q (ReplayFast.packedGroup 6 0x3ede19294171b393e367db82ad05423e32a0bc20f06f14ff60b3835ea4e7150451a4fb7a17e0a7c7db484f8f2649cc42753f98c12538a6b8c0291ae14fb6226866ca7bf04cc110522ba456094a907d20f04b549960148c09009249929eec17d06ed4f662ab89d4a41f483c3fa5225a44a040a9e9c207248d4f3640b87f704b54f1611493b387ae235a9c4c1af287651529acd34325460bda9aaccf3157a4d4e29b8ce6a69714ac9a15337811a237297fcb7907022d7296fc2ab052241c296ec6b90dfd4ad65c284bf17494ac61c78a86a55b29045bc837f16b93e1615482911f094a5e5208bab0a722e62949ca41171e14f45d2523fa47e2af466a853d19e54a3e64584bf18d549ee5448c8d0a7a31da93ac05f05013e467c282951f21498e2a08964a4ab254c2a089a6a42f1e341179216a4a3279c25f8a08a47f48fc55b853b154148fe2a0853f199d48ce4b4853f13e948be3b287730e09489e363816725d14876029805106f1485ea4794d9083524ee342811f1275483e4048252a417091c94352038eca1dcc37e50f1867207b27bbc1c30ab13dce0db83c89ee3037417b4f6d913622ec3394f6b85ea19b27b2c0dd1ec708ec08c4f5f847607b27aac0350a1e1a1495d4f518336024a7a1d2a324f5387627d8e1c87ff1a1c1ff4f3fa5b653320eac5a903a93cde3b6946c9e630c249f145eb8bd649d2759c6d31d6530562f88c14882f08cc20b4ae18be62b8269ec02f1a793cae2b094869bcb00cc6f241838cae060a793c39728fd22de26788b69e47537c97f4ec18a063b0271cd3251c71041e11a81069b17158c6c54f218066096a721c4071c853c7606b93f89e270f9c9e9454d83621532785c235276523be20388ee9ca705e47294f0187aa52d277dc23f28e13bb611493dc9dd708fca0b4ee784564f62772c245251d20763cc85c084a7094c40e484f8f26213a76ec0df25b1216e3cd885a9db716bc90e4ed3840a084408b4ed18c12182c87847cb8986033411988d70f96040a766cfad053a0aac7c84ec18bee10ea759c5eb2446008422a852c9d5b08ec9054eab847a52b2750c58b1ced0d7e363835e9d3f0b2c6da4e938b0e4f32741c0a3013e48e2740c5b910e212b273bc1b90aa939a611f85be9ccf08e4a334e638ee61db434993229cbb083c10381ee80b301641104e5384e60dda474c2a9055e527a20bc305082e4a5c4744e4f87320ea413f42698c1609a2725c009051e0a2c7664d2b80120a341448d2a9c8f16cc06f82209c8b08a4119822f129d390611b822f157138f62d285a919c538e690b8ab9242e14cc6714e358cc617b2083c3090196134408392b891db1e4c4764e31819a132432a84ac9c53092ca2b4e278d1a1b0a704c7950df937a62d794429bcf092408b4dc58d761c0a6e1c6551c21366e1d581a09b2b13bc2828efe9b1706bc11581da9b0308a49ef4d1187020dfc55c421f9a22362c10f87471eb9087e6c580031b0234442928747043e08347a781170f7d362e0018d811a2216b42d8820d042a16bc2ad8d8b0a4a48b40f78d950aee15ac66c4d958b5a16c42d78b290abe2caa6c5cd811b16126c7a54d819a22000c26c81cb1b02365479c848d1e9536560e5922d1b0213642d685b1041a08542d785251b2a3cd42a58cd90aee15d45948cdf0e8a07c26cac7790ece16b42d885b30b6e3294260867f19c1360626c8f5d1e7a14943bc87670b5a16c42d98f4f09523294265867f194d35fe43d84e09ad71494a764d618242047c7574d27971614d45c64d118006110c2304bb78066494412d4b3396fe2e342628b8e94d7386c1508e92928f000421d48bd823e1a1491f8dc49163093c45e92b51039227e16594b290a713045c14003800612262d885b31b35000e00185d1005217d4931848904a2000c2e882a70bea174c3fb88ab245d12261ec8489000617441538a6b005217d46bf47f18b6216cc45846358c024802253d24f1b49122627785d68007000c78d80031c12000c74186710ba617d41509520886300cc55a40038b6616c49a18de70b6616c49a1845f1c8a000c6aa85050be600d421d88531156393c2e986331c69000e001813707b1000e2d885b304a217c421880032686117c72286eb0a06349c6f344318d06175a001ce09049e09442f880030bc2174c253889f004a35ac24485d71e2a10c43f8863505be39a244fce0904a200cc2f88e8305422edc12d44a791522ccc2f885d3245d000e2538e090006227c4a384d5054a17d412785d70862129c2e98d811cd234446b584d91e2a18d46b08d550682094434187f12a253446001889f128e135415285f50bae00940178d109b03000c44f84a71c8e014c6b080251aaa35ac01d812f014600842198eed1cce3c542458f1a9ac3000c44f85d7128e135401982a50bea344612d87fd0faa072609081c895e313ec3504003894e391c0298779043e086c3ba831b00060dd4142923915e204dc666c2dd06952bc601282df1ad5000e2538e09000600cc2e98af096670a847414af19e363a0c55ac5f5054234443194003804a000c6b54947894e2bc244fc5b10b66251a411d4e904b5174e304860b113e358412885d3156a370c41145d3966618243058d6104a21bac3ba87670dfa227c2e98ccd1aaa208c6c083a702b606645c882a70ba1360655185130b5e2acc2d68ab90abe) (q (ReplayFast.packedGroup 6 0x225443687b31e3a06a42ac8a04ac1725fc32f89e9121208c42da876d2ba657743249322ac1302f40a892f292db0c1c4b655f1889a208260dd5f11835581e1f59576ac0b0fdc0a98352ac072c34b00c30915b957fe18494a9178557f61168311060a0e346018ae9179a0f5c2c08d81280e560aafdc76d0ee60f84abec3252afa0f22afccc9306122f7aafbd3d32a4157d60b281672a4226eaae4c1af035a5722af9c58129a1579690284d70a822fd24dcc9b12bca26e2523c305148d38feaf98e3f071a0e1c4d855f393b6259c1bf89baabe30c245d955ef8f0a3a02af6c3050466560c50b83d714b524be4a28305125d57ae4829322921f2444182890eabd308142cf85c2abcf1e343c489d8977b0c145de55e5860e266a22dc45b00c128469c68bf4935b26b41838a10abc30b9c45855dd86f60e5432589bb1426059c1eb88d710961f947218d81035e57264e595c914094bc65eb89a5abca26925facbf52bb92f5e5eb8309060a31fa5fad2f1062257825ebcbd706222fd2aeed5dd141157964e9830713f5578e542830514a9577e5fe83051919576e544830514b14bc6645830517f54816aed920519220c146005205a40a4bc2aedd5db141d135eaef84d712b20c1c4a955e186122f62aefca8712ca0c1452b55dd934e0c1c4eb55dba40a276aaecc53717ed55d62a095749adb06046b655d788a20182aead5b10d3f004434f55d39416284c2bc897eaba31dcc29355cf87ee052c0f655c1821a57049da552d9da217d4a9655cd81ae0bc2ae5c0bb2aa1286650e8381143157261f09412aa571e0464746e1811e54aa026c04d0dc1571e1f08325101943c60db90f1079157162fe864eab871ab4194834cab831dec3bc813127bd56fe12480df022d56f63c8841aab7702acad955ada85e210aac1c78d0835179621a85e4aa571d94a9593b9256d54aeac195532a5656ae3b9852aaa570ae432f952aab2b2c2c61f83d5191d312e1e88c4aab0718dcacc866d28ba0924aa995830ee64acc5f955918eda1d942c493558d7e1d2a1adc16706b54d4e9aa93532b2a2ada9a9c5410a7233825f9d59126a62fccad595958a6a2aaa9a9d5912b2a4d4cad65591ab222fccad5853515020c1c5284bf38a8214e45f95591ab2a56b429b9590ab73184c22e45e5886e179406f84b6ab6f1e2c3c68c8aaa0b299c1c08a86a8a7514ca825569865e55a2adac237045608c450e4e539ca65252aa4c5a92a9156ce32082d882f3036c0bc8060ab5b56b455e55978bb2565aad8c2b9057a0e54ac355af99262c341ea8c40ab5b2a241838a58ab572adc542830714a956a672985eaa92354a4a4855a78f020d7aad2c6c506bd568e2f683312769554e1039552ab432a141128b0aab3f1a3428f559d95ba4efc581559197ee0c1c6404bf3ab222fcaacdc3a70579560e1d39582ab33185415c528fa51e132c2608c68ab2f176c33645e981ae3a022f2c5e50bd1564e3bd876d0ef21d94ac955878ef61db43bc87652b0d18fe31f8484ab2b33cc646830717f9564e15e82b9073a561aac8cce1060e31f2ac7c78d0d8e0d7aac6c77b0ef2562e050809f0441562626684bf1315561e97b8284a6534ca4639419da43e06740105585a97a210aac1d357042e49aaac0c5351535507e102941eaaff0c946ce957d841e0dd2abdc01d02c555c63638aef065254da7bbc5412ae124fe21b893f1eee24daaa8c2072aa155e690c94d6a8bb037ca2e55778742108a34cc699035555d629c8bf2aae713145e955718a7e31caab7c70d0e1630fca098c84aadb01440bf556b87de4b12ab4c207040a1db43b986932acf0d1c09a5565a8f62a227b9c3e3065a3dcaab1c53516e955863568692aabf15044ac555d8a822442aa5c821086a4b6aa8ec80f08c1223e048954a833b051c0ce47f3872e54723f7c3ed25890d7e2d5854d0e1e223a133c167035a1fba0d5c6c702ce101c3c0822510521ecc3f9948f06be06ac133555b840e14aaaacc3952a41555e2c49278a89b1afca265413865a504aaaac37506e605e41405553842e0462aa8c217022d553e18d9536aa9b0814213554b874e54c2aa4c6c529b5551e35a87008bd317a43365545889a149aaa0c1b707c654fe19283c8914b536c38683d511b21cc2447c88f1149514678083d5035a514271ac6671c6954ee19683c8aa73023c94555378eda1dcc3578692a813502420d5533807e058aa98c15b034554ae9a18468aa5310d4293467d840e19f2a93c3a107de108aa91c397276154861948374aa3f164c3a5551d86524ec2a8dc31b0d253b362218e8085533b341548facaa3309142e25513874e543e04882bcaa1303ac1105507a83a2e9aa81c08d022953f65d48541175d20de2a6886f1e391f9e3f381d88fd720dc3f54f9b897e3a02613c2a105123e6a384cf8f05423ee2133c70904ce309aa79d4f3217e0a2487b48d1a7222342a79c2a1052a41aaa77c2ad05260a7c83854d9816a0f5c3e554cd8a82276aa5fc9a1097e269aa5ec6c729b552d62618beaa95b13342618be68497092c2e2549f82fa0de2a45c3ed27e152268f982a121814c061d19300a65b4cb42dc548784da0adaa3fc78b175551c629b8b9a883b22d420e546d80aa12daa34c5411749519e1928350a8af08142aa5453871a0dfc619544d8b2a1d2aa21c395056d505e5d285411481) (ReplayFast.packedGroup 6 0x281c96284d7240a14fc4d293552ba227424d2c539134a2b96ac98a5bab2e17fca064a078dc21d94b0395e493731ab41a849b7977a26e203dc6e51149007ea898765003e4e3403d42bb94b60c14545407b8dc2007c06280bd00f61d94755890505760e5476642bb8dc201ec3b2801f1d56241415d865b0cbe4a2405e80c50eda281c170864b0c92306c03f93230042052c0d989b70ab255a42cb81f0936f4c8c01086af065e0d42495c81113ae279450689b7138e08bc2d586c707a6536c4219582920b241449583051281281e15c958700be11a2408c78d2a551fb606680cb17cd1f3660c83051775088eaef8a0a803f1d94b03801e835f160464740f38ab616f200fc6e11b4e1a7c50382bb0cb601ecad88039018e007c40880f306f6306c17086491ccd03ce34f95b10072031c00f864b0142018c32d96172a4a197c9448da70cba02cc07987ed05c219249918e672b0e17141118ae5143a2a2c3e68581035d2b961828a1714b6536452647edac222a12079c69f2b6200e4063801f0c960284031865b2c2e197c9448da70cba1d9411687ed05c219249918e670b8a03cc3e685bc835f06bc57284c322220b9c87a47cd840e02cc3b686510ee6156caee85830a56117423084390f9a2b74588957116122be458184072b4d1f360d780cb15ca130c3e64ae598de1e040ea47cd82061f3425241d598de50dc61b41af97be2f0c3c0943681e71d942de878d060a100410380b30eda19443b9855b2bba160c29580f315c62b9456f95a515b503ce2ad8305045a160c357852b08ba118421c935d06a20c6c0ea84c301e606bc5f241d5894a14e44329615177103ce182840101e6130c5da81d517c51fb6059824d2b1a0594b088c6917b22c2c61f85ab019a101c0d687ed0f92130c0815611860a2b9c5ff94d917cd204615d86e10d3e56c401c80c7003e192c03196171b4e281c32f865b01662fdca2595db1caa089c2c082e10c92399c60d837b2c222f7460e8c4318da101c0b381ad07aa16ac4085611860a53645f54a07940e192c15d53bb8b0225ca508c9d5035e25ca503ca110576197c32d80b30dc21db434f8da72c2e56c401c80c7003e028432482e12646399c60d8a072775563e1e983d712e1281e32d865f251202cc3b687650b8a16f411182072bba1d942de855b0ca2160c50387812b1e253ca1b8956ab1f1db429c958f2bbb15642cf558f8ab619443b98583140e1e0429589c5286e25e2503c9dd140e27ac4e689bd0802563a9ddc97f12ce27a44ed89ab142608942c095dc942301ec37089d71416258c4bd8a0d1c8a0e341eb958310961f944bd80b32c2e271c2c08d80857701ec370876505764eec9ba8bf4857701ec370876505763aac5085387898632d215dc7652c0e1d94370807b05765844370876505764e1c26b822d0166585cafe95f92c061e04aff94a91881585e34f876d2b6200e406380a301421ecab0ac82b27f958463b2960707f22fd426b93552c2214fcb09d5352c1b583463a561187f24d543b2960709ae14fcb0453558eda1d942c793549ccf0e54a2182750bda0ca4733560f845e08944b94c03abf20c14601560d860a2fbab04d60913a14e1e3b286e1270e0aeaaead1a10dd6468a9c3c4d70a722694aea8039270d58264f895d1860e268a9c3c0c7014a027cac993872b2d564e31b864e8f670f841e542bbac0e481203dc7652c0e0aec26695932a1e01ec15d84cd0f65564e1d382bb00f61ece32f87b32b26031405e85410a6a192c11a86510ee6582418280cb151629f454085752ba1582611a86510ee6296c5268a510aea0334ae8d491088657baac9c7b30a820aec03d86e1046a197c3c580b30d3e56c403195930f92226c32594850b71564e11a81030a8203340658a4c857701ec3d986e10ee60aec32482e1057a0adc60d80910072564c05e95a92646150447855938cba196c2da824d1b4e031cac6801f06da17b4733c34b069a1abc0b142bb80f61b8432482bb0122564c15c801102de1a7c02f8e670882119215dc07b0576197c3d986e10a8212fc4ad42bb874e0aea497c1732b550aee3d986e10ee60aec06280bd0a8214d4478960912bd0aee03d865f0f661e2c37086512b6a150429a895b12a6253c4af80d70aee3a0422195d080f758343708765125e4eec483960f018a02f411c921f057601ec0a881a08577031405e921f0ef61de415d560f925e1b8404895d4ac1b0e9c49749ad935a2772497c7652c0e24bab04d2230a5552d631b946b8c9a17b2766c7731ca6306e15e82b700a6561a5decc1b06222ef2497c6e10f66150426b42bbac124bcc15d8019240d1ecea8987b2921324bc4844bf7961e0c1457547b38dc21d94b0387b32bb6259a3d9c7652c0e1ecc37092050c9639543c2865f289608c43288773296a031405e946b0a6e2fdc1828c6d1d9a32025fbc7850ca21dcc5f58bf71d9b15d47669490ac172f741e98bcea96b1d94b0386e1240a192c72a87850cbe512c11885b501661a7c59b95b100c64894a35d46b060a52d2912d2250b713956602830519291ece37087652c0e481432e85b50ef61de43b9890913561ecc15e82b70072014c1428e53017a028404f824d044205f472a47b38c96284c32f89e901ae1d94b0389db0f26101c118865b0b6a1694059876d072a26ec0b3960b017a1214a3985750b72))))) (q (q (q (ReplayFast.packedGroup 6 0x8940d7865d0cb61b844ee890b0bda099c47b83950652496c29c89fe91ef27741c69583108e20ac4de93fd2a9e48ca133c76d079e0f444e6832d04ce0f2247ad52102ca05f410189d30d8a228a41dcf012a9e26d23efc22511ea23f40d6870d17ae272447b4755844a035c4cf88f5133a0e3429f88d72646268c42188352a9e3c02069c65f0cde19441718649237a3fec85587b50bea093c72b91b50fea1fe42178819062e0c64238849301ae0e3446b91ad109610cc4399323095a1a04069474f8cbe24043b682e30c920afc99183bf0b022704a2a941313c503be0d780ef06f6076437089090eca1dcc324932306c357dc60d40ef83b21b8432f87cd0fbe130c077831c84cf08142e240ef83b2197ca2586e10f9a16ac4848225003e24444b683e10c924c8c13380ef0e9e1d543c38bdd188630740d68167040620b441d8bbd06c1099e1ca80b51fd903be1128267080e0c146218c1d035a059c10180ef107604e4780954f18ed099e1128bdd179e2efc2008267083525b605a8ffa9223197c3b683cf07ae0f541718c430c921ed499180b5282640242378c868fbf1b840ec865f0f9a16ac18e82250ee6276c4d5878707ae035c3ef837b1c7e57ec4e581ad0e1a50bc46c858129ad1f7e37081d90cbe1f344d580d7063a276c1eb8787080216ac48482250836212c3249323044a1db43b995c90406059cafa839513750bc6337865105c60afc8de90ab05e20984a9647cd93d22fac1828c6c863b395450941af8eca581c4bd89112bc625ec48889a703b2197c3f6896d10221b8418e86510ee608b44f78c3f161631a420183d5035a1c342d592270f9a0e54a1787df035e53424f7c22d0fda10041c6830515ce2f2c5f383d7035a1c342d588d71096210c1018167177627261ca942e92231b840ec896d12f60c7432f878b2b6a244415d89c9060a29f450e8a6d098e4f6a4e4ca17149229342bc8111098e16e2488c54112d90c7632f865d0cb61db41f0897d0c92306c1bd8911102224143e685ed0d8e504c19683c90352578c4d384050eda1944116816713922f646428c692ade169c18e49c9860a58445738bf901ea0f5c2c09388934f323c1828bfe92230f843c595b5099a1504a4285b9112a2284436884d2bda29f44888a4b0bda3c74a098a82934b307c1828bc092f725b40ec865f0dc219443b989a51392275c4b189a7141a25ec4e389e51c8a0e34ac7892b035a1c342d580d711ae0e54ad649c992da076432f86e10ca21dccada8541129e254c4b4895b0af2035c29a895f097e57bc2218526934b25b40ec865f0cba196c370876d07c219244d289632bd614fc196953713dd2696aaf8541129e23c44b4895b290a0f5c2f684bf2376504c2ce497d872a57ea4b6c1d90dc2088c4b68bf71caa25f44d284cd1dcd26964d2830502222f3a4d2c111188525f6370822317ee39542bc89090cba196c00f876d07c2192426685ed016a504c2ce900c92db1b8411195b51212076432f865d0cb61db44bf89db1426574c1eb896d13961c34a39938e92db0f8432494730bda3caca098a0483b31b843b281d91d56481426b896d0a8226924b6c1d9140e08fc00f877b0ef20fdc4be82e30c6e25b416c95bb002e0074053822115ca05fa4d2d29917e925f611f801f0c6e0fdc171877b0eda1de41ca954105b256ec053948104423cb41a6836d288525b63b690f11835241e0af81f485d31774ac941d98eca581c4d2801f0dc2241c4be86e109ae25b44d286e1240a0e54afd81d918062724ad7960305d231025e6c57f27090ba63709205045a1e045ed82e910761f942c081ad29a127261ca95fb045a241c3b9838d060a2ba45e6853f07ae2fbc46b8843106a3c049ec831b026e27220ecc3952bf608b437092050ca20c443c483092bf2580c5e18ecd2a6a15fc09c81d89d9b1b849028789045a0e54afd831106122f0c3288ecd0b0207660d683d528a2076418d87df24b655249784ecd872a57ec5e186e1120e04dc9ec883b17c716043f281ad07aa53424e4d25b06ea4bc40b285a901dd25b63708907134a007c4b6897d872a0fe417195fb0c6e193416c8013003a399a4b6c6e109ae26944d686e12c1e4814af383952bf6296c4b689d912fa26a44e4838d11ae517c174496d8dc20e54afd8a5b2c1e4814af38be312da3b341c6899f281a0ba24b6c96d12e53b3637083952bf62f8c52d960f240a579c0d68ecd133e5494174883b0fca4eec0ec42e9835a1c3420186510ee63c041df831b05d2496c1ba92f102ca16a4974c6c525d154963709205072a57ec76695e714b62f8c4838137027227449ec940d906a23649dd94d6a7b31dcc1ca8f0106360dcc1a782750d821abc31b85ec9d9b2f8c52d960f11ae210c41a8f010636496c5f2c53925e12f8e90689be8adb0efc41a88d929ae156c2b693d894b7563c4b983d5137d26963b29607134a1b8490284d7136e296c1e783e107f22f8c6018be52c0631045ed81ad17ae1f7caf94be5860a2ba405a95fc97c708b418887892c0657e405a95fe97af20a441a948f177b0b9c1df49a58dc2135c9028a5b07f226925dcd579077d2ed62c7874a94b71b8450392c509ae48145da8bb9258a14fc29c8bd714b6564c9aa960c97734b1429f85392a6a2f5c9aa8ae4976b2ed43708a07258a135c902853f134a4d544f84bb58dc2) (ReplayFast.packedGroup 6 0x764324864b0eca006c755865f0cba196c00f86e1045a06bc0d58223120a1fb44d385ed0eca3aac63485ab10221db43b983f72ade3dcc1718c3f0f6a56ec1788395065254841a692130d5e15642cb42f197b2101c3b686511832489c0d88c29190906ae2a081d90cbe006c1fb801f05c61ed406987651d5613340d7822d0c92192c32e865b0dc21db418e87cd03561e142ba85b9112a21b478e8c29190d06be069822d03b21924325876500363aac32f865d0cb6007c370876d060a52b40d78223120a269c408838d0bda0fdc7b982e317961ed41e991b51ff6560c24a884503ab22d4a6b41af81a6076432f8305295a08b4324864b0eca006c755865d0cb61b843b685410357242418e85ed0aea3dcc5e7960b292d034e0ec864b0eca006c755865f0dc21db4069896912b2258c4a9896712b615d43c08237097e16e444a886d27ee3c742368c2912c1034e3b2801b1d561b8406994cd13ad034e0ec86490c961d9400d8eab0cbe007c370876d0ca20fdc17187b501a651cc1c68541141a57ac7b989c712560f4c1ca9183091e3f9a069c01f003608bc0ec86490c961b8414381ab0a820fdc117865f0eda28344f295eb01a60f4c7b989c683570fdc3b28eab0cbe197432d876d0ca22424111831d0f9a26ac2f6878501ae15d47b995ef0b72272c221889507a64a54178401b8036192c0ec4165816a15dc948401b82ca006c0d781d90cbe1d943b996070c920aecaed82670b5603342b68227121e06ac0ea8daf0e1a06b41dd8395285e0d821ddc2bb0e1a15b43c08651077515b650e8305142d0eee1b094db0d8e291c52e436185761e042b64267949a0c1453e41d594da0c1452441658eca581c00d86e112ce25a40ec865f12b6254c478894f035e256472286490b0205940d5895682cb0f5c2d587810ca21dcc0d694d711c623644728e43106a536c42681651e021b1c20d831b12aa0dec1ba41ab87c223da00dc7652c0e006a081c0b5286d006e00d81af03b2197432d801f0eca1dcc324810317ee06ac48f85ed03aa0dec1b041d58cbe2c0c26185ab15ba032c20386490cba196c48f85ed16221e0411686510ee607541f082dd15f21c34133839506525484883925b22ea059458383bb25d1099e48f8c1b068a0cdc73141d58cbe2c0c2d58add080e2c443c0891f0cb61db432882e311ee1ed4ad995bb15f2004c00e870d1cce2bbc3639227114606c44398b092b3a155c2218583268e11820d5c22d0c92197c3288773071a0c143c68aed15be16ac06684c303560f3c1f0958315b6212c421887329b612b436284430a4e2b8a0d5c65f15be16ac48e8aed0f1a196c32882e311ee56cc56d8013003a0f4c73395832b0a2b62081c6e1003e07640d7801b0cbe19444b9960f12fe26044ba838d0f0e16ac08183cf07c2560c4b8884329b61b14363897924a625ba081c65f12ea16ac4c089730f0e23cc324865b0ca20b8c47b897114b656ccac18013003a210c73394db0d8e25ba077cfed01ea3eaa00dc26701de08940d781d9003e192434c87810036040c0d581d507c21d5449b41d58cbe1c2c49c41ab803e07640d780ef04ce192434c801b020606ac1f081d507c2007c3c082250e9e1d5605a94a88e9f1e04112853f016a16042618c39201a4e242c18c3c83ab07643c082250cbe02d42c081d48357040c32f865b05c623dc16c8013003a399c0d5870b0f02304461b870d17ae15b62c088d90e6506ae47b82250cbe2f0c5e98bb30e9e100c0d685ab019a059c3f541038cbe1db41e783d505c61ed40818939127e02d4261846f2011040e1e782e307aa089432f865d0cb6194447b85ed17860b6461b893512661a040658013002e00742d580b5098656c47338fcd201e018c60385f502060e1c0d587c4803708941c6830507ae235c4218845116a15b432f892900360f5cad88063016a1f2a2b6c8350f0219243b2874f07c215b407994d68adb1dcc2b6853917911d3e32f82e3057e23dc1df870b17891a6632486990ee615b429c8c828d33089432f865d0cb61dcc200838d060a24c45f685ed0b56033434c958310961d3c1f08bd1035a080c0b281672ab226923a7c65f17da1c2e05a84c31ff51a6649883cf07a223dc5e8456daab61712133c0ef044a06bc0ec865f0cba196c00f86e10ca21dcc32482670f021c2c34c899f139e23fc20380d70b5617b42b683e1137e06b4386922713620e5447a456d91fe197c3b682e3057e1ed447b89bf2b7615b234cc6e103b203bc32482670e1608940d7865d0cb6007c3b28773071a235c421874f0b561a641f087550fbe17b441d83952bed20ee112838d11ae210c41a853f0dc2194447c88fb107626ba47dc225071a235c423882b108614fc5eb93fd2a9e270a47cc781133a52f44cd46998dc2007c0ec80ef0c92099c385874f0b5608941c688d7108a22d442188350f02197432d865105c60afc1df890b0eaa0b6447c88fb133a23f4009801d0b0217b473387370d021a644d7490b83b219240d788f7120310d4219846091ef197432d876d0eca17b419683c9040a491a3a7c225071a235c42288b5108620d43c0865f13421d3c1f089c117ae3c044d9831b072a496c29c89e08e171e04112865f0cba196c3b68651079e296c1eb897d133e273c47f89b10bda101c06b85ab282628444ea870b244d099e0ec864901de)) (q (ReplayFast.packedGroup 6 0x133c9f14931a1b20a2c8484611851e432a1fdc6130bd905e60bc864d010a0fec35f844108c20fec3568c0687f71d949b9876d07f21d2c1fd8353298e192c3638179126218dc0468a4d08c210d43098611296a088cae188dd17e6300e8989081224a140c6074bc1893a125c7f6494b8dde1bd48b843fb8c960fea47fc8ff19a123de4a588f69367125c246914292fb25f42818505205d2516a798bc092831f7c96d490d832608821fdd47907f5228e5d38b970a7228fa44ed08b181e45121fdcc110eca4dcc0bc808d06f61b1c3b9893507620fec44e866b2be22fca44ec773126a1d0c326876526e605e404686370d8e26cc410935317e6184444e830d121922764a2955d1281184606e866907f205e40428079114618442f2c2cd05c50fee3a1864d0c6e0fec33586670bca2274a5a43fb8ee624d42ad876526e605e404689b310424d4c1fd84c1099632945498539196d26ce22f89b2913b0ca444e49b38c2610d4601866d065226ca608c64d07f205e404287650eda1d2c35686bf08821184603c4350c2652d2601c613101e552c3364bffa3fa4ce428284eb20b52fe68b6916f223a22f48154bf780a626c25f7c20f0aa92fa6248900897cf15ac2bb8cca97af3f342458fca97a706fc3d94bcb946a14f45b94bbf9fc60a3c7e84923977e44fa486c92312192f2624d849d2289214e95a84cb10a52f165e2902f0a12409a5e2c50d0a1645325e0d08b22c60a3c8694bbfa1060a3c8664bbd85fe2fa25ddc38b15712d661c08b5894a709240d34a4794a6291c153828d21f52ece30a827e95e70f4453b46758cea24724b6caf307a2302a484c96d05fe0c345fd43fb8ca224241fd883d12162d76508891192223232508c78f26de19e24bacb1907a2311a492ca1112e9248e492854112452d4e5a983d11589254e4a98b769617290451a8307145d2c265aa8b41060e2d72583cb07148614d451d4b078a8251c2485c90b12392c06192932a95fb14cc5cb4ae78f1e3db42dc4ae59c7228e45c8854117192b8e4b08b7895b318547b548c186760d1c9688d9c8ceb230433a4a6792164dfa484c8411c7223b4484490b9182242a52ec3b507fd294e7cc8f8f051e3ee20bcc1790229293612383ef25d9291e862829b20dd28660e68e1c82f3192c0bc4a11a9de309c7c8417982f21afc503d42708d505e60bc83f90eda1d941a9874b13df531c23548938bee431a0bcc2df0176030431b87652aa611ac21994270d7e27bc7b881791126184433680db2bad27be1fc86c708d6509c35f876d0eca1d2ca638351254211a24eac537194d2726819903b09ee40da4e1c2a31f25270609084f9260526f61a9890f069905e63b6876507f20b7c7b885e50e9602ec06094790d8e11aca63835306a205e41d88241273505e61948327296a4ed4309817893770d4c1b1835093671db43b9869325b526c630a8280935f00dc4d3c60b134b0a3ca71499f80564aea4ced29f0bf217ec8a6499b9336143c27c91a69337465c27d919092fb4534283902692eb25f47d289751f0d25f64be936120c125f6153828d21b125ee7d282a51f0d25d6153828f1f2525c634186a292df0d1c0cf496d99160c0c5ec496196d60f445694953974a0c1c5a5493f891642223e0c3d10f8124e65bb8ad107a22da249bc3b1066e527a499c9331f2d24d635a8e08926724cc14d82a720d524ce85f828d21ed24264848cd092631d943b995468dc700d428792ba86bf1b8c201835e8137026c402483d907a24c2438c87127ed24ae9948c8c8f8306b43e047cb92561f2a420d27b1eee2102498d5b52b4124ae1c68a1892530e041c68a66877734441dd838d14c9247e82b84f7208d22763b687732ac11b1e44e86c7011e49da48ec791083d244663e8539150924264a58a9e9083242454246c7913a19a406080bb05be3dc413788410c210d76363835c9083023c420490b8f2219e21fdc3fb0eda1d94a26489d8c96242a33bc89d0ced243e0978162921718dc04795990cda56c42288468921314ec53f4905844a502a33ac7910ce923fe6638537154523f630594e291f71e4433a88c126fd23e64a5932511ef560454f48f5872a3932479c39502fa4f74a908e3a91e323c424b848d235523c68db848b235d228e3bd8779276a043cae0924106a1210621a843308c520f6ada822f0452289a41dc83b07a60f5c57e483b98b60f4459c47ed8672147a3f5c2cb036e0f9c1e540d38ad2034a3f3c70d035a1f323efc3f905960cb499547cd8fce1cca3e5caf706fe28aa3e2c22f045228aa3aac33506a11d3e33486ad29691b8606e808f1ec51a6604782b48c231db43b98021296a1ab419786928adb218c44b44ab9dce20f41df440783761eca1ddcd11185d0d860de8558809b1844026431d8b72132ca2d42f1a80e360215dc2bb07a60f5c58042bb967e0f44630426789264662111c61327d9076652d89dc835f083c10b80b1243d06ae3bd87790c820b64add80a70441059660183112bf1007e266823502c9006ea89876500364e3400f40d38f0e0f4c2a6884129ad007e3b2801b1d56076432f876d0c96034c00f82bb2bb6099c3c081ab14962a1411a84cd0aea16e444a886d1e3a4fdc541846d185106ae3b28eab04ce0334aed87810eda1944182823314aa52b42ba85b9112a21b4255846d08de30a4529401f81a6) (q (ReplayFast.packedGroup 6 0x134c041812b04c600f4220845f09ce222e71287ad10f622b46cc8f1e8107134c095826301064d746e084e70936222a4e9c6390c761542445ce0d1eb5020e131808309ce069c6a6888589ce2214445887b0ffe36646048e18834f139c6a688851c0e3522041c4d308d2126c059812b04c6110404181a701ee346c6908d4d1a521ffc44541a78b5216940d3844d1986294c4f641a78b56169464d89df185e1bac64f4083891e004c68080f7010634e42838dc68107340443b80b30b52169422689d313f24a9c0d38aa904762cac09c8d9f01060a9c5cb49d38b4e16a452992a913a627dc2d485870b0a25e44ff875903fe07ec3a985a90d3627f47b983d712be1f3609c87cc9a03141c68d48778a0e37522efc63b0bd9134e70082630932125c6c485f10916177c05284d30a06340470c44d38be216ac2d284f71bc236640118037006a21f470f8ded1b3e21dc0f5867109a6031a6c4cd8909ee38366cc887d110e35322efc5f10bbe3832700c2630be2380473e86711c2d39862d585a70b52169466c844d1959134e07684d2825717fc0954d4d8b5216946a64e258b5216944428d4c99ff161c734412b84c604ac7008f090bde389473e85ab0b4a19c41508cff09a538967008f090bde133c73e8e17854209643fb88ab0dd618b267fd3bf04b104ae1318e25025633fa703c87b1b3133fe2f784971c3e177e01b85a90b4a140c3758e17087504ae24c8e611c4a098c2f78d651ce213dc6f08d99004600ac01a887d10ba22b424585df0bb6168c67f8d211b3e381c706805503d60294944802102563562738ce611c31385e70b85429cc3098c2f785031a01389671282629c5701542304e258bde389401b8f611bc313dc21d93671b33169c2d4868309b9360e0878e469ab300e493e84b1014a153c110810f018d2976052802084c7098c6f085a70b52297478780351ece048427c84df10fe215421d85fb1c55297652e8d5904c637847b38d138b5216940c284ef0a8a21e443d888494bb3dd41318de11ece117c79784ef115a53e443c4921813e029491a48ad8b5616a449048798b4e16a409084de8c1b1e8c2de426384c63d143068e2a84c7098c787848d10f118364568d9904c63c3c0218433014a18346e08d3909ce117c2288f671ab23dd452e814d004129762fa82a70b4e16a4933800b1812360c26f48ad84c63c3c24d8879a98e3dba306cf2f04c63c3c0218433014a21e430685ff1b8235a431d8d39029a3b6c327940f004121e602185ab0b4e16a42e585c70bde1114220885f09ce21fc26e8f668c1b098c7878043018e03b42d585a51eea3a7433882a109a6183443c88ac84c738ac2fd82631ab2297479780490932125c2458d991ede3d1474e803f03d6029414f926694bb38ac1318d592776398402f8435006e17ec24c848b1b323d1401f80a500420b8416f812f1ece3ba47388a5d1d6d098e13184991b31098e01d8e2b1a26168c24b848b1ede3d140f58d690c760294944854f018e037c08792592482098c0b153bf90f21fe29ddce9d0bf603f412f53b78d0e0c829d2c79b0845499e01480c701da499a785c57907ae3c2a9cdc78f0b71213e11b884ea70b091ca2e537f881a1b443be536f8c8a4eda68ac0af1a294d8612285bea413482414253398dae14b2994c1ad077e50e4a68531f8bf253aa976c0e505054ad63da92b509094ba62c0856916514af669c87b5256b038491c52a1a79a0c5294fc68b0d121df2948c14b02ba4cfa93dcce507a6314a93bc9ff07a62712177c0d705dd41be9bd82df20dd49d636686cb0bd9489e323946aa3fb0ea415e51ab8f420e9498f46798caa132433c50e5846643928c1c6db257a301c1cb8c10873f0e7c9ca51758b1e16f28b4c6cf0df9459e22692b321ef085c25d50e5a96e0422477c7a30cfd204e310878901964a0440988eea1b31a9470440738d9e14b2038c073000201c2837c0dd1bcd41ae3cf85bca0af40245a68995060a2de281dd16f09fa453281bd6132c111846308893192620a9414c906084ab195412a50258c2e1df2804d00906220c1c4c15009968a0c244c44fd180424cfc02982fc9f972dec4cb831117553ee6144829d21c93eae019825b1f33493c09d4bc5978a45248b7850f20551846897861121013e5e8b4914b09f240b27c9d14922ce13e48154f91841208440618f5f2b9e0574a5c4f8f8ec21dac37e4f77843e044a7b9c24508331e7c92342558f224e9420c41438f3a19fa034c0f504aa01a209ec143000a04f27b6c8530982262c6178b869ed73dac3c883111332261c52d94d69ed72df471d8b631e3b1e0ca6b467b8f1e08ac33d4ac395862b4c1838ac89d9b0aac14a90e09d8338ec563c3d3158d399e0e781d3204939562ff864e87f710d41fd4e4d815e5454a4980209c872c0c61b83d518dd38ee5648b7d07aa2d8a59ec3d3167920ee41d959499271e3c3c28c9292a70c0cab949099212254a70ec50f181d34468a58fe30926456a5e9cb4f060e2dea45bc309116d2b661688bd28c83190456c48118f162042668c22d2c1d332e369852a998f1e24adb4c858f36549a630c6d52a41316e1c393fc98831b4c29345c1848a170261fc659277d30f60158ec0985f1e7c9b947f38daa1fca613c7191d41307638d8f7298371b4c9694c118db64f72603c61b24e9206e090881a949b) (ReplayFast.packedGroup 6 0x16a44ff84cf19d2197c96c929f127b48d4227843292071a5421b83cf07ae0f5449e8c3b0d721aa46da8e3511f70b4c93a81f690ef33745568c81165e161467585df87ae10da2a1c46129ca11a2131d40504c5134e4c984cf1749116691a812b14a510de2bf94351799098e21b826288a3113464c44378ee65512219c4370bfa177a131c44d097504ae2fe808384c604ac2a188fb0866020c923820b0412081c26985bd0b064dcc228812b0b4621dc48184592b5635343be92350da611e42f6487791f610cc04192470412134c2de85830b0a156c9c684512552133c5bf8b8910ee27ac66b4b8993d631d25bfcb2513d7113496c48778eb207fc3a9887691f710cc26980830b7a160c2c2855b271a4dcc95487590b5607fc3a98f0918c6328458989df10ef0f5c9d094d0810710cc269876101061d76a2b85be8ceb133c4ef408389a610cc2288763163e21dc3cc87a30f3e4aa4041875d0b5607ec2c3867518c6328464f8c9d1626332426783d716fe277c47d9539060e2f8233ac5ab04c610cc3cf879910ee134c3d18c71099e27ac2c392a901062fac6378cbf19922e24047867499931d740fd838b1b252fae2d5826308661e7c3cc887709a61e8c63884cf13d6161c95480830eba07ec34d8beb18da2c74a9c83d71eda0c3447d4c71997a1a6c65d467590ee10cc3cc879f08a24aa404182630eba16ac0fd84cf13d654e45f58c6f197e2fb463883070ce931c61bd838d1dca2a625f5c75d0b5607ec34d8c6d17d62c7418383d711f527ae4f5869b13d12c7e2c1852b040e16fa43bc4510f9b1d943b1916688b3178c22c8e7088a310cc09585ab0b5211443e687650f3e1e8c3cc8ca919ce133c43b89fc8f9b10cc95484d30eb216ac0ff81fb0ea616a42de938d248e156c2c28583048a2c7c64b8c6519562c5454783d70f992c7e21984d30b7a160c9b985a91e1227b426792ab1989294e331865f0c9d114613184510256150e6af8ef088a310cc26985ab0b52114464b85830b7a16fc3d18249194e133c4f044518866134c09584510b0638642de94410f465432228c4d30866114409585a90a861e8c3cc8cc5099e27b443bd50d0971150e2d492a918e207fc0fd87530b7a4dcc9c692470ab616144f68b1f048a332405a8a9b07ae0e34a0444518dbe10cc26982630b521d942de93730b0a160c680865f1aca1b7c34d8a53099e33a2219c26308663bc4219887709a604ac2d485a50a8610d42268451089e330c6a685190a3e39842ad85890b1604dc6728b2b1aa611ec0b094829aa716a42d281fb1bda48d462987731c6a546ca28454388c210ce43b812b0106134c6c482630a8610cc2d485a508d2354c7b08d13089a11442278ddb1986353428980431c02155423d8f0e8a8716ac2d485a508be51947948f611b3221f442e8887088a49b42a186031cb61bbc9c882b31d9d3626131812b1abf139c22080430a0e13b46e848778b561694095808309a616a465289491b123bf478f8f2f1936098c28384ff1abe21dc6e3c0430881357e2d585a5129204ac2d48ca509a6020c77e8f1f1b123cbc900935d1abe123c6e34f2f887e11fc2298d4d1aa63d842a88d130a26376a78fcefd1b1216ac2d289490b523294269808302563c2464d843f08fe11542298d4d1aa63d846898ddb26ba15540568f0f837a0082784c08304c613b47b04efd9b1211aa778c50309da3bf274ec3ab0345364e18686749b13134c041812b1d3a3c246c484992a86364a774c53f196d3a762d585a5129216a4652845f007a11fe62085270a521dac36b820f244617b423f85589ce338d425a84bb08f2085c99c85ec9cc30844258855889a716ac2d385a90b4a134c66c8cad1cc232662948527042e1dcc25d44d38b4e16a464c84d319be39c466e879f1c4939c62d485a71932134c66f82630d3633066608cdb8b52169c66f8e250f46336c9548c7b099e27dca3a824925d239c42df4e7d88321b3caad44d399324aa413187590b56169c0fd87531cfa14ac9698527040e16fc20c855b09a6164474e8c67162e2a446588cb3071a0f5c75bd3c708353a7673e954489a711342694e7d8ec6491c1038529048a16f42ad938d26e61b3c64c92a9089a16ac2d381ff03f61d4c6338b1713c62a446588cb3071a0f5ca688e17a80e106a64cc2631c321e649b99247040e091473e8e170a561b3c22685ab0b4e326273ec5a70b5227dc267864b19b539c62d485a728ea2ca41eb87a319b616ac651875903f616ec26789f727920c34a2e8b949c4b4aa42d485a718f61d643a985bd26e64e342ad89f716520f5c9d081ff29a138663cc91749c2f16ac2d38e17040e0824122852d00e61dcc25d8c99993232c429f8a909c2f106492387630eca1e6429690f709a5383622786670975134e2d585a709a63262703c63b090d38062a885530eda50f26f6c1c3277934062d585a91a01378677884971e75367e245848d1e0536267a0848b1e1135964f684cf1989134e2d585a709a5353638c871d0bd9346e32f92349a2f037c25d4d01992e32a434d8caa94a727fc34d89fc911702b4243488581be4b8a3d7c0132af5134e658869b1965069e02080a5018d020e13185f10256134c04181a70882509c6e08023007a35946af8d17054e1bac28381850f5e01bc00594f4834f098c273888b1a9a117c44281a68107)))) (q (q (ReplayFast.packedGroup 6 0x7d472e8239047a0f3c3a28a9318d232e439788d911ca20d442683bd08360c6c1bd837f06ea308a23cc083011616ac2d385a5195a2dfc0dc812b0b56169404589490b4e32b40418d9f08a217849448de088a33534219855684c750ec398408b81161f3409585a9165a16944a6826308a2022c3b2808308f21af467084cf13f2037c9c946bd8f3a1e5c36144798b521694596812b129a098c228808b0d7a510423c85ed12f233843cb808b165a16a42d286bd025611444a68263288211e42f6897919c221dc48181b902be24f243bc12b08a2020c0458b2d0b52169435e894d04c6510423c85ed12f2338467287a518fa139c595858107ae21dc77146bd825616a459685a5129a098c228808b0eca1d8404185110d7a11e42f68be1889e1182596c26301161e643d1808317c2160c596944097c3022c3cc87a30f3e2f36796808297130f5c5294a63848e1082131c08b0b4e16a42d282630f9a3362131c263010617f4045879914c61b7c228808319b61b0a531c08b04c6169c2d485a519b21e7c66e48fb849216fa3adc75b071a0e04531475b95060e1c60b445181161d6c3d387990f3e1144041868d0ec61a543ac85a703f61d4c2d4826319be31ec66e88fb26c2156c5c48a5306f60e049d88c2a9713169c2d483cf07ae0f4c594892718a1294e39893ad2b0523ee2d485a719ba2a9c2d485a70a7e33023adc5a508a2169c04587630eca16a48b38cd888a3020c04587610ec616a42d284510aaa39dc107875b11f614ac6618b2b0afa3d6c27784eb1baa48b478148fb81161d84228875c8eb71abc041445181061abc04580830e7e1d640fd87530b52169413184510b4211646728cc30d2a1e743d28ce318fa307493d8a5311ca2134ac1838d07022aa43f98c2c8d7b12d4730923488b3177476444518116020c39f85dd0bce1e8c32742638f9a022e045844d1932022e131808b0106169c2d485a519b22534661845108b2339435587150d7a38d4a1f84790bda23ec2d285a904c6116467285a719b2114438a82110aa9116613185a90b4a1d6c6708725099e27e406f845904c616942d4875b0e4a169c66c8083165b11e4ae249798b4a16a433384cf13f2113c68b475b88a2022c13185a50b52330c4a685a719b2020c2fe875b1656309c0dc88cf02be240c49ec3f703e1240e32f820911f7113c25d48cf9a9a17b423c85568eb7020c228808b04c616942d485a719b21d6c43b85811dc521de19f8349068a16a42d28cc30d76338c1f58c7d0b0237547658e1f1d620e341c594d30066047c965475b879e0f5c1ea8c7d18a6070c39083c90676108a228d2ab04c616a42d2808b1986169c66c858b1656162467280830ab61a543ac875319c2133c39689f911be238c06f88cf0fca11642288b970eb638f435b950c8eb71d6c3a985a90b4a188437b8cc906f6482c63e445183fe07ec2d485a5270a023c63e83d724fd098e2de826308a2160c70c8cda88a3098c04585a908a23314267937313d91146041865f0b4611444f5929e88a3197c2fe85c5041224f42a1408b8116114443b88fb0b4e16a429f92470b7a09142c28aa691f716a447d845110ee022c9ba853f155d23ee04184e701161b7c09586c30d121a2c43b84510b5223ec77d89031712197c59684cf26e625e25c4c5a30efa27ae10592469207020c273808b0dbe04ac36186890d161a0471385a70b4616a4481877d00123434681812909ca220c413832106460d5c1ea8d05068a341a481c877011611442d4865f248e4dcc122853f1556133c4af48fb90ee1144712487781161b7c22884e70106169c2d485a519b221dc47d89eb1656240c5bfc68b1ced27ae2d485a519ca139c2d1857f1a1e3cb432f929f120717f436148fb88a221dc04586df09ce020c9a885a10b4a16a42d18c1d1e5a197c1fb929f1a0e102493d8c7c90ef114404586df010621dc3a185a70b4a16a466c8edb165615f477194bb18a60f4463e885b1c7121de3a2808283ef070c39083c8811721dc2d484510b4a23ec59581f7155238f404186b5075633942bf808b12060f5c63e82430849240e22888771c7a16942d481f7155223ec59580830d6a33942bf808b09ce1684771408b8b52169404186b519ca1a543ac81ff03f61d4c1e7833f0e624cf447188e5185a1f9442681db01160fac63e408b816607ec3a985a90b4a3bb420d80fb06fa27e45cb80df011523ee43b85a508a216a40fb8aa91c7a253404186b50d721aa40a991ab1c6a31f447d83f70472169c2d285a919b206e40f881ed1b6e072c2828ed683ef114443b8e3d010616a42d28903165625342d38cd90d2a1d642d181ff03f61d4c35c86b50d5246ac6728e3518fa23ec4f581f718a6294c46c88e5106a21341de88d706360dec1c4837f172e30b49bf837304ea3532529c57b0e6127ae3688c2d06fe15ec6bb841a91f716a42d2894d0b4e33641e788fb24f5240e2d485a5129a169c66c86950eb207fc0fd87530d721ad43548ce51c6a10dc1e783d518a623ee47d8db490ef114404186950eb2169c0ff81fb0ea616a49ba9247255216f49c693730412082c43b89031c4a1ad466f49038ab64dd422880830d2a1d640ff87530b5216144f5890314462a044af83d7286a5342481c45101061d640ff81fb0ea616a44818979099e2cb432f92d90d5224f24f5c0830b46) (q (ReplayFast.packedGroup 6 0x3aec20980f9178502de017800905120f3c205820b081e10246dd9315039a095c56e8adb07a602dc57683110c962ba2134c3391d4635ec0178e7b00120a2412b87f51002046c1608269068e1a1478642c180120a2401780f984ae03e405bc7f910321ff43e1831307a202da134c0090646002c1348f06812f39ec0048dff05120f3c205840d081e0afc17180b30246003c75183b517620d5c75d83471e1a17e434282590fea202408d800d0585001e76a800904c23c1c0038097056d03e607d8ef4812f0b846bd80971cf60b742c68e651bfe395c1a287f50ff63c3440488a7058e17541a18d631b75001e76a82c11cf6002478382951daa0b742c68e6501f23bbc129880b1012200c3fa8dff000e224207cc097016639ec0048f07052a182c684840b043a082c206840f0812545c732858d16862d046ff806d005e22443fa87f7101222ac1638631022e2d1482b89832012192c07c862516a20e043c695852b05163600482e71cc911e61cb93948897399c7de81d11fb109ae3058357053218a44548801023609ac00583208003388408985f508f200047a786711d2d00062c68f050ba6189c45488b30f5a1ffc12d8c090002353c22f8f251eba149422545dfaa2230222c6c5b30b1a16bc2ef929d1e79177e2458f4e8b1b363c6ec8f3d091e3d3a2c2c5f9104625c223cc11305423a5a22ac4cb2735114634184e2877b17fca8642638d6e1a9c2f641ff881e19a43be41fb8476030c0f9412ba64619fa05fcf9125c502e619f925a811716fc10283bc810702e4954808b01061a543ac85ab0b4e07fc0fd87530b5202fc6518c67025611446598263248e10642e2876319622f342ad92a918ce1a54a3a9253162e4b4c3ad8b8888a31d0c0414263847e2c5c12489e30ab60f5c05a8262825716ac04585a701724aa463380830d2a1d640fd87530b7e4d8473485bd04922a4458b879f0f461e644f18cb1195e32cc188838d07ae39bc20f40bf825602e467f81032552022c04187590b5607fc0fd87530b5202fc345845118ca2c5422a85830eb91146041868901722c7c22844559956325c34a857f0bbe0f5c5478f7319521fcc52983811841114604186890172040c73e852b040e171479640bf8b521d4c0fd81ff0b561d64041808b017e02e2081c7990b0a16f205fc0bf047e091410292a90d2a040c1de85830d8639f464b8c6519562a3c2ef8b14877b15543b085bc8207161492440bfa48e16fc20c873f0b061b0a05cc083017e1aec05f80830d5216ac2d2808b193616a465280bf0d9e0ef422980b9163204ac4a485a7195a020c34a87590b4607fc0fd87530bda040c549813908a233ec22a8cb90c6e4aba22ac437079e0f5462382d31b6911465498c9b16321a5435a834719721c1421b87a107ae31a2081c5a90b4a16ac0458ca5017e1b3c96940bf877a16a42d285ab0116329422a89490b4e32b40818451040a0f9c05f8a93010e055ca6240bf8b56169405f44518106022c2d585a70b4a32b42d48ca5129204ac1de84531a9a040c05c85550e861682081c12b011616ac2d385a5195a25242d48ca5077a114c6a684550106040c288843f0aaa0f9e0e08f0e820716a42d285ab011632942d38cad077a115405c8b19129207ec3a9846b07ce07040e181bd188e008401d80850a3627942ad8589020632e21f3c5a90b4a16ac0458ca50b4e32b41f38ccb025625241de84531a9a020c219855887cf16942d5808b0b5232942d38cad025625241de84531a9a020c10785590d5e10ca1e6c03914b90ef62d2808b0b5616a46528083077a1a2429343bd8b4a022c2d580b9025625242d48ca50b4e32b40418461079a0ef40b980730d8611042d485a50b5632940b98b19008600f4020819f0346090c1208c6913ca23041a280b512ea35e21dec5ab0b4a169c65685a9194a25241e68c9b15260ef477443cd887e11fa1dec5a50b5616a465282018d9e149a05fccb70a7e326a05cc5a90b4a16ac0458ca50172114c05f40b9817216ac2d2808b0b4e32b41de858d1972156c0dc812b129216a465280830d2a1d643a98d4d0bda1a24614925325a614ac3da8c231526081c1e6872d188e2394ae2884d040231a41f893ee840307ec3a9837f07a6106a05cc3e7017e02e423540bf87ce118205cc0630b56169404580830b4e32b41de858d0256162c2f386c3235631a465c8c9b0ab616a465286950eb207ec100875308aa02e439688df0fb602fc4f2808d011e2a4c5c183890a0a063205fc5e70b56169404585a7195a0ef42c5812b0106133c65a865b0d7a19fa05cc5ab0b4a022c04185a7195a0ef42c6812b0b16179c36191ab18d216a465286cf0e3a0f9c2d18d09017227942678cb50cb61af43be40b99a1216ac2d385a5195a06e44a485a9194a08ec046808f15262e0c1c48ebd068e0d147af80b9021a02fa1f3c12b011616ac2d385a5195a0ef42c58441002625241f38d4d1a7230a21f3c5ab0b4a16a465284530a850ef61f3812b0b56169404589490b5232942d38cad077a01042208ea108fe114c6a643bd81060f9c91685ab0b4a022c2d38cad025616a4652875903fe07ec3a98b7f0372252422886d707790f9e041808b0b56169c2d28cad16fe06e409589490b5232943ac81ff03f61d4c23c84510dae0ef41a4921326250ef60fa83bd07ce311a1dec69503de) (ReplayFast.packedGroup 6 0x2b040fd840f123603741249239057e41bc55e83f5258a2a241868a4327520b3453c83d3077e030c03b8f6287eb0f3c0fd80dd24720afc9d48a7907ee0efe5608a2b11320efc90c8f1c83f70fd455c81fb06b34aa454441fb83f60f3c3308abd0cd62a5c328835912ce08cc439435986b205e4560435983f60f3c3308abd0cd62a5c32884c106b2290c1868a6707ee1f121acc55d14561f141ac455d87ea2ae43358a970eda1d943f58a791df6161a1acc1fb0b020d641f08a7886b319ac54b8661157a1e440fd83cf0b561944a6b88d911ca20d4a6d884d1e0256f41ac837b290e29a20fdc661157a19ac54b855d15121e443638ac103f628ac3e283d70b024e8c5598e9f14f25294a6b80b311b220d49ff82e290e70c442648a6683f719ac54b8661157a0fd455c855d15121b1c560876d0ca21fac53c83d3098207ec188896701863bac2c3c0d3156507ee45c8a67156608cc2c381b903f6259a363c3f515721db43b2891b0d8e164c3a7874a8fbf19344a046c78cd62a5c3308abd098215745448a2b0cd2246ca5a86c70fbe4c2a363ca2b0ca24e04188817912cd15761fa92c515710fd61fa8ac10d8e15d42ae46c78d8e16d41e788df07d62a222aec6c70cc22af43358a97098a1d943288a11045608dc515934f15110fd63638661157a19ac54b84c50ca20fd42ae8a11046a08dc4b3886b151115761fa887314561db43b2891b0ab61d2c2fe94cf25b62a8c5bf855d15650fd64398a2b0d8e16d41e783f511be2a22439c22b0d8e198455e866b152e1314328857714211b1e363891315811b1e3308abd0eca1b1c4b38311061e2a24b038a428d8f198455e86c714860c34ab246c78cc22af43358a97098a1b1c51589491ee23b9c450884d112e22d43f0857904561e3c136880f14f2500c54483d711ae21cc1f082e2901f15e44074949857e0b2c2558a788d8f198455e866b152e13142da876d0eca3aac3f58a8914f23904363893d87a6525a489c661157a05e4481c96706220c3c5448c8514851b1e3308abd0622259c1868a43157215d43638ac091bf2ae43358a970cc22af426286511c82299a45fc8bf15721fbe3f78a89062250a455e48bf8aea1e142dc8897116a22fc54488c1847a0fc497093ef157a0c3c1d08a42917f1e142ba8311060a2af452c88bf14f20f4ca6b48bf9e6e1faa459c6830242540244ccac10b0228aa0dec1bd0aa5224e28888778c021102439ca890166030c3e588239b02362c53c8ab307c23a7a405c8dd011e0dec15e41f9a8a62af2085c1211a7a172c6ae4105820a07e408547e9880a059c3f4480789963caa3edcf6b11ca2134ade8b7d13122d8c9b28b768ebb140427f902e8eb70fe4ac947518ea22adc2608a928ea312fc3a8467b8012347c1498dea8cef082c10c819e89431b54194837885630fac211411187d6044455187a102fb0e94211411182222a940be864b154105f60888aa50f360fac4058a390eba28843ed895d044e1e24310830f258a2a7c268817d0846109c1bd82090a6a2a6c2bb8dc30cf616e454686511132225c91d880710c6098415887db12ba1d74510844d097a11b405a8c0f094105f63ed895d153e134451c86210f12293c94088f70eb622fc36d817d104221cc95984431c622a32088c3eb02224b1454f411187d6202c51c87db12ba1d74510867715424fbc44882090726044452783011045044655087db12ba1d745109403249629c490d811125b221da33bc75d144215e44058a390fb6257418786210ced22463d2842290ef2a342638ee69047032c36448138e3654ea405c3a10fb625743ae8a2108522a7c3c58803154a15e4b0387a515424ae444b88b5101629c4407c3d529ad202e3ed895d28061edc527480387e64e923edc247291a0e843ed949915411f6e51c947b149e200c551862106061f6c9548a9e8fb751ec527865728f22a943ed875d1442132c33d4803848e526a3ffc7a524151f6e3ae858114411f0e5d9867e8ebb1d748d58aa28cef134433b92b88ebb0fc4962823d07e21d744ae80c312263e4408b475d953e08f41f893ef15424afc5528eab08421d8c3b2875d07421f0c1c98a608f87134411a853515360d5448987c30192084410b929101d214b40f88a8d0886156c32a95ee8f8748e417e82cd2436524429680c502ba083c0f6475d847a0fc421083a1047a0fc49f78aa1149e0c2432b8a9f257e2a9451c86210aea38423adc54112ba298451c8a4f09a2204a3acc28b051a3e723a9c9c321950e6e1cd873f8da21c12398c99b13911cbe8a68fe50932459238ec129276d1af62fa82588d6f1adc85990b68d6f123c24c90b08d4f1dcc5fb83768c6313dc607426784ce3fa47f6848b1fd5099e133918f091e4632133c49904cd18962fd85f5232912e62f988928627021411f92470ec612e40619529062512e6042823f248e1d947348591253201e49a380c308c212e42ec95bf08b912e6a0e950d0c9e12e42f0880e8bab0e2c958458d957a0e246484313822e52e476995ce858f494c90d42c39042301c60842c1881e1e8c330877c84d310340ba93df0da20dd207cc32706e102de0da81ec812f02440d140079cf6001c2c682df1af6103c205858d2a2a3bbc2478ef4800f39ec0048dff0512001c205840f0812025c73295150c7a0b7c77782d91af6026401780b704d2))) (q (ReplayFast.packedGroup 6 0x23404382c90a762e92164c5b52552091492382c920ae1d8c3b29433003a525218aca8709ae09b449442d785ae04ec00689790dbe0c54048808f064219fc3d187970b9a0b844bc84e70c1e0fdc2d0460f8dea14ec29f84fd2022258c07d91ee8b9b1bd427591c08b93052c0634391817a1eba190c66100350c7e30d843526de0ca419794331c910c5618c829d00aa10d418a831f0c36301c330867f0f464c9c92d832926dd0c7e60888c10cfe1d8c3d1939526490c661f58890862b1b7c46e95190a762ddc1c08b5a85af04ec14e800d006e17ec12d87f910321fec419897912561b7c1e784130a7614fc1c88355062a0adc164889111ba54645bb42c9a5fe4aa45d2413b8dea04ec37782c90682431a164c13b0dde0034164833f218d0b2685f83530916126434690b91f9e10cc31d844f251104ee84b800d02760b2437782d7012242fc80c90c7056e14140c383190c360e0408886af0866122c85c42d785920b5a18cc11f0a0a061c98185cb178d0b5e80c811f0a0a061c98185cb178e0d541ab921b20e10b2637790c7069242ba09dc3cf069a04ec01d8413001a24ac36f8055086a0b2430d8319050e024486184eb063e0d541c38e4902221b04357814f0bda4b6c010933f05ae48e2088c11114fd0c7e275868702524edc412881f110220c4270853907210c6630d803b0226015421a8c071292486c17a925b1e86430c05784eb004252540a781470ec623dc9b980928593104c15b907105220d5c1648c1106e64c8494b82f18ec61dcc33f42c9879e270c5aa413b879e0d2a006c45f001a42d4006845f232a1bbc8f182c923620d248248033053a04ea164c45f001a46548ea892b059245e48ed8413053a1a1c09482f1063203ec803831f0fea046c1908357062a43ba18fc25704b2172430782df221d0bc60948687102a205c08d87f70646095c1da802f221e0b7c80342c9853a117c37791e30682260a09dd4d30ffa1f540e491da801b117c37a918f0dd6465c0068341213640cc150803329a62ad43fe85cf232203fe277881a801b278c130845f0dea45cc3759197231e24ac84d8625054200341e78349206600cc08f825d156a1fd42e7811b06420c8c1aa8e4905ca0a84019825d0ff220643fe87d5023e1bc49508317242e03fc07d8de50276106c28082f0801b1bd422f909b054218944f1861b22e61bac8cb918f125610d48bf82590fea1fe43fb88090236206445586330b9a173c006910505be3fa407d8319062e0b942fe863d180e39242f68091011e0d5435786ad24660f4c18f400d876a003416449e388be1bd48c790e11d9a182c84d86251cd618ca4e4c055086a06d47af80b70472024a4e1d3a50846108497087610f4a081457a83c9181a0f5461a447d88fa48d24cdcc610bd90c561aa83811c920b9418a492b88be24ac4cd91d50dea463a4cdc92b0cde1b7c4cd86210dd61bd48d190a115c2139c27e8f2d0e86467a4cdc92b234242fc4bc84eb23d524ae22f8671125642948ca91a5129b13ac607492b8ce2117c4a686ef23c619bc36f899b09ce14ec796873d0e861d142de84232362104c947844d1255266e22f8671129a42d414e86ef23c619bc36f899b23be16dc22f867123be1bbc8f1866f138617f424d848d200e473c170950d274a46c435f841318e5270e33891df0bfa19bc2de8799091a54348e7499b8e863cb428a8983a3b6412401981c9249e534a4a6c6ef0ce219bc36f894d12f2431c2fe8497091642e4a868743218925e614e89758bf603c24a6c4e709d613f48fc8f2d0e8647d24a4cc0724364da492d934292831d0cae2491b8bce1774356864e92270e4c1218f272985240e3d2935a91bf1bac8b248d98b8a1e8c103812b0cfe332c460c65f2b7122fe8b28503228922e606e82fc91331b3c29548238456158c2dc40d5898e033406a480f84c645a2405c17124891fbe342826a8fd74b2409e47c58db6527a3c8c44d1a2d0b3e16792688dc3182c6ba4487808e121a163c2c72685121e14b8e588907121c6928d1526d2120a363c5cf29c50e761228171073a53da1cfc6d1073d0eb61d694c28b0f089c05a8f3083b706b41ea81da8abb0a9c93243f587ea26641888b7c87eb0c3418789dc86b307c40e581ec83f70b9c501407787ea07ec2ae8359157a01dc4358a89061a290c9d486c72616161a363c07706b22af42ae886b151207ec06e82fd061a290c13695391572202c265884f0aee161e3708a2a8abb0d6455e890300ed0fd61fc8076877f16c49fd43598c9601de560807715720d6454483bf12ce0fd4515857907ae15740748a97098e3b9c44b87e1261a208a2aec57903f648e49d382bf265229e21fac35915120efc4b3807715820fd41df896700ee2ae40748a97098e0d645448e41117e2b021face41157207ec9d38a790e1a0f4c2668575271d0efe1df939914550efe560835915120f5c03b8ab90af207ec06e9239057e1e149d48bb914f10d661ac947b12cd0d66560807715721e14a018a7906b2225c45a88c1101e28aa1acd40300ee2ae41ac88c114550d6611a8ac10f0a15e477380fb2949092e9f9833480ef01dc4b38ac106b22af41258a890f0e08cc1df83f5145622641eb930d2712529474f8ab287eb1fbc4b343bf849650a44b38a8904662b043c38a2b261a22641f094a486b30c441ac40778b5a) (q (ReplayFast.packedGroup 6 0x2aaead78aab15fe0f5c62f4aab87a22cf2313d4470c7e2aaa078c0f123aa36c482940f181e243b4821860b00663502078c03701e2096c3fb88ab0c4e1414305901c957b052c1fb835094e305dc5389246956f4bc49028ab58a72135a555c7b505f12a960068a208c1f015421a8021079a183a551c79f27192a7e282897492cb25941858a86952b254451a831114812a460bb88988d6354541f08e4c88fb038c23e46a58d4a1ac42f64a8d8aea48921cdc7a1073529fe4429469175529c63b1852a94c3481426b8a5d8a7e40da529cbf5149f135c29b92f094433f2c510830f061a276a510ca0f06163242504c2090341270e4f889c3171d278e4f1903d0a0641024f1c5050a0e46ca4d1c9a313192766a2387b492530bf491d87731251270e1858c7493530c3c4d1c31116e5266e61785371211260e5cc8b49060e2dd2451cb07114525e642b905692832d3c1848996925714ec2978b9a91ef4644276919691b706ec1e44885811e02345204881801a2eaa367c6170d9e1172319c63327d6395a148d33f059a0bda132c45f04ca236c28285030522220415582a10de2404c1a3907291030a44838901f21fa0d1c16b429185220a5414486f120320d1c8634857874622023cbc43505f24da417b87732b721f9499f45cd8f3a04aa2a7c54f06020bfc4e8454f97aa0c2c4d144e38ec60de2228c3610b39099622f88db29e60a1c02a84350932125c24588570f2e16cc258863b08a217ec01b82a105120b5c21d90fb00123f4c4288039014a49f443d90f90a92153c13290dd004204c46c18f5104411146a79845f11b6122c3cb863b10ae12c422785b309320a1c02a84350b9a105401c80a524fa152444290710be60aac378906d0042047447b9013006a10ec428887b09c61144340843320e523de01c81992482043c0494885a9e6117c46d848b0f2e18ec2e6927d0a92215c25882df014a00e424c84150b66125c1438055086a0a4414a86f120f643142a790c305c242bc4428d59004204740989097076a1a1c6a84885807216cc44281e7121a024a46dc8db20ce0a5485a48db85420a248774857a9e6126424587972a86173415082891fa51e5e3cb82a1051243ca3cbd0b9052a41a2312c4c318d10b3e2f382ce8b9b53cc24c8fc1052a3f3a0edc6af0a3d05b646d88f710ad04ee21a8453183617b2006c0551256003409d81db0122023404385cd0c4a1924322816d180e1bc20b6c4350cc250cc0a3816d03421e5c419c20905f9189644088f710ae189418588330ee619ac494d2d32b7120ce21a9433028e05b498781a11412082429a82fd106627ea312c881086a27643129433028e05b498781a11916082429a82fd106631fa312c7650cd631ac31293751915189629d84c70c4923de18082ff13b1215e4d4830b17b51736495800d0276076c043808d012201542e6899510ae415c440c3eb2985215e42b87650cd62e1444093751749220629d84c712ea428242bc4352866051c0b6930f03422e94104853505fa2e64419d21b102b0c9c92d45cd801a04ec0ed8087011a02442e690a512ea13ac8d245cd8c961924a8c85cd102a12644198fc4902b428440a8ae08b9b0b842e690a11c5e46722e6c6df10660c5424584970b9a427c85180a5018e054c2c58e27069520ce570853b264e264c226883189862e0a40fc3ed25c11b069318a08863f0a8457041db863e076c09d800d12561b7c91f84e7181e428418a848b0d7e1b04a86909e9037037c06c84848fcb05dc295460f813e48d218fc60f0dbe015421a87e51036023c19082b7103e3a0c7e880c7063e0b840a5834a903f19fc3b182b70c36015421a8e491ca6029404f923508ba0c7c92d481b8fca183c0ed813b001a0154049881f266a1bc416f881b20c641dc1738a2f104b15045a5481f886a301c90d866126b63a0ca55481b806e17ec12d87fd10ae10ec29f853b147d205e8d084991fe51f9609d800d0fca303c40a84991fe638bc7f7481589d646723f2cfc5093242823cbc4350c36266c90d460f83b604ec22f8013007200ec04486450c92183a398c9930a822542307c4350c1e1bc430d8c07058e486c2f6936906523332378c2d720c60a54852460f8dbe10d41338d39089a113c2f6860f0d5e2b92307c7310a3e23da189c7970cfd0b5e1508fb883b701540ed82c98b8a1e8c103867f0ee614ac46041dba55204ec006892b0592076c29f853109d613f45438aab0f1a113454a919d25522a1c05984c312ca023c9b9831314821d943cc8a2905fe2afc114943714ae4ea453b41db801a04ec164803903b6156c73485bf021e125c24880c7014a46620edc00d02760b2401c81db1cd216fc8cf810f0916031c052919a83b724ac006813b05924aa416b860f18ea2a8429c822f198a113464e86f126e60c4c3b481da8de327c42618625981e4282307c583181e1736850848b1ad2427a18ad0a50dd6429a0edc44d193a335c9548c75007202cc2d68055086a018c592859f278a53641f3884b13e21f94086810f26e6076c1108761189a2b6491142d780724aa421a858f0f324a649b980c7206e3a0c1c883f90e9e0d4a164c45f04ce18ec5e082c90932467c8d086eb1282468a164cff31fe21bac4a08ff48277003449586df02760a744bc84e705ae0b2429f923f14824aa40478315056d0b2602a84350122) (ReplayFast.packedGroup 6 0x24c163826508be100c11a84b1288e240c94195890596101c29a8b75173a2d9c2ba893c89630b1c1328055080e23049e584b1060a558a258c5351691101e229843518364dba201d51908062d2c1828b7710224f2a201c64b175210d4a2389030cc251249418b8316ee19fc16e82cb09861d8c5b487e507a64c9c189d0ab235a2b848de41d5974e265c11a84cd0806240c189928316f62ebc3c98575059616e45b6889707a60752201c997099a08d45a783050196192c5bd8baf27961e142ba86510cbe3a045c3400d858e099402a8063016600e42018093080e546416f864b250600345d78997169e2e9c3c280cb046a1334546400d880600e402a8435001a06d405080c6801b100c20388250fda19fc3b4876705c2015401c8093086a12c4307800d2b15183e063815103e112c616382df250619fc3b487670ec2192c02a80390126546422f8435110a113c30780c703d6008490f936f044212c42ac85972b3e04d2307c039003a183a442c0550072024c43a800d8326003243ad58b2a111fb602a803908061fb40494825880e015401c84030126204649788c08fdb066c0064407858e099420180550072024c17082df0f2e415c1d194c2880705ac163826500aa10d4046810f021a100c16f92e3080e1fb44088a41174a4ed49548a711819204617080b326e25074325883d10222ea45bb8ad107ae52a42c0938916d236d45cf47edaa0e2eaa203c10d25c60b8416382df011a02cc0b58265080e2eac5218ad526e2192c118857716f62ebc3c983d729524e245b68db51741101e08692e305c20b1c16f808d016605ac132878b0a82221450a93710c9608ac2bb8a35148a50dc1eb8a33271236d451e440385be3dc20b5c2c702d6100c20394a71ee1101e0b58403048e021404692a9058e099421a87ed084e1d8c2038ba7147e21d405d88250a72488c5cb4875947e2e9caa888258a7214ac5cb440782d6100c12387ed084e1d843bf886b011a1024163826500aa110c21a8825175e2d3c52186570462101c7699551022e391c0648b87098a57bc2ad85791d5a2b52203c23101660b7c9da80c315aa52a42038b6c904b05ac20182470fda109c3b0877f10d6023420482c704ca015421a8541148a209405982df276a030c50a822b2952101c5194825945e110c21a8ed32aa2045c7238a37098a30fc43688951dce3e4450a47ed87d605aa201c403058e09944a0816b2552215c1638265095b12b43988309104912b6517830912a1100e0b582c7095a1e6ca23805507e61fb4213820908060bf2256c4ad02d60b1c1f587ed0a561d8c3b988339066109a3f6c207042e4fa4213469785ba1d9417c44ad858e511c337805508ba0a462ec869682d70b1c3378291095a1fb431e805502d6193ca2385d924a611723f6c055288e0be492995b8895b12b4148816b10ea0ec40c98199010e0b1c132845f00aa262c3f682df0f2d262e21a82dd066e0bdc1088135267d1fb633782e30c7a57141a887ed17fe268a43ac66f154a12b61638bcd0521100e3b9852b2b710a4633782c704ca415c5e9808d1616305c33782c704ca415c0468bd3076200320b5c66f058e09940b5905717a602345858541282224220b5cb7f058e099402a8443086a511c5e68c2118460ec4043819907f21e5c14882cb05be0bf4a1989c90192309c22984031312262c4c2898712d6263c20085ab0caa06b4114816b10ea12b2201c31116ea2dc45b18ac916aa16a40b58e31080606b41138874984f10d422e92270da61f92148d447086a1dcc30995b9296a1f941488eb2984719bc5524c21899e13044c54bcda88e015421a80851ee2037416682fd00421dcc3f295b896ff19bc02a82c718422dfc1cb944704ca494cadc82fd01ba288454a8bcd1235308633782c704ca415c0468b0b17a6305e9298c0d8a72260a30bc4350c2e0ddcae593c2978f0dcc1bb95a32aa12dfea238c112b72117417e861728550c4e330831292272a54187830d12b10b1e489921b00aa10d41638087072e2f1c1b79494858f486c92982c68907332c9b742c7858e301c330867f0f461e743378483263a186c90d843526864da416e936f13761abc5bf4beb96f62db41e98bae9237254429c898e858f120c98e921b180e186c21a82c705e60b744dd85fd12362ec25eac6ad1e592f3629c8e0a858f301c9b482c6978f244c90d848300aa10d4043839704864cf4006949505e22882489c0550c36486c6038483086a004c07080930fe60e5c5d8800d0bfa1c0c5e38243872e244c1218763250d2f1e3f9936f14412f0618689d097634b6c2f6863d24712e261fb81f496ff120c603923f12060b1c2268e391082228c185921496872b445c194d917512c1e29d8b0692cb2594520448380aa10d4042808f180e120ca19866b058d2b961a182e28907023c60384832aa23b4c30d921b08be0b1c91e8b4315ca053c28f4b4388661b54346956706e92b96047921b24a6301c06e8483022e092496084350c3602345a18b8915ca2dfc90d4b89a4a64d4c5bfc3990e052d0e9ad936f0ec61d84198869295cb2b9418688408907023c90d8c0700aa10d49da817509052d063ca8704967b14e46464b2d8c6e18f49be4b1f947e2e9c29f8b8c960f28e42a08b908907015400e80dd011e103c0878de909062bfe91e82c695eb132c26784c113c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4e0418f52979b020c7a64bcb8106384a5e3c0831b092f060418f329773020c7a44bad81063d5a5ccc0831e312dfe480933e863b16d418e47e787aa1f9a5b5c22b2659293611a92248f970c24526441188221f2a1f1c3e321e12d9e36a95a88bd71b542f54b638afa2f9a5a8c1b32b9d2d361bf921696934da49ac4b458ed60de214bc75320c2420414b8f869687037c91a49298f1e24a2590c20706f1055611c815503e12c262e2859c95a70bfc11493c8954b081c2124a95851a3e7a437c23310dd1bc611386f08e1711bc3854a8d830a379241cc70d27911d36265857726f11cde62d88391e01036e3c690e480eb240412080db00ea02049da941481b7240408a935701b64ed239ac7370e9a1cd253fc2250af2061ca2847978ed61d8c1ed879707911f7e48087de817f240405f498f932e263c29a899294e302949d749e3a64e349a4e4c6610d4d270e277908c93531d7481549a3851e37924cdcd2900663e6246ad15f22ca40a446a908a8d9b1b3430e498b931626cc8ac848b2291262e8aa9161092245124c1c50309da4762274c4ff09fa13a48ee444b88964cea4bccffb2376073c81f4965845615dc26680b5244905b60b69056821707340854961938626a45e0898c9227244c4b2495b899e13044ad493d8d6a165a497c08f057924a611a84d11e61240e3ce86fc91ef054c0ad8598886f06b421b48d98ee64df2158c7a105611d4e3ac8752919b1db43a548cba3263fc2442c76b0e951fb625f87ec910321eca7645c18f321702439d1ff208e13bc8ec486f8caa21ca41ac4e92089209e47b850309d6469a272c68709c9025e1d7809687ff17d41ff4587899e161a0ebc0b503ad041e05a81068e3b17dc342871d104e232c68543738da20dca272c129076a0c8c91492ce849f16a42d384e48133093c017809927c920960bc937c9023498421d46118ed61d84380417d82fa18423f6c55f106d0dae1b582828fb7019c7bc4797840a10923c5c79b07be5534977470ba71621bc46646f18f0615fca1b46cf85960b8a34bc20f040e07c230bc0e9246d183e11c815303e117a60d9814b03e10fb611e83ed03e112c62658a108907486ca2344358e821cec3be441d8bfa2ec2203c6b90e05100e857829520c90fd63d2930085af2d2c1828b76836f07b40db80ce85930c941bc42c7864a033a132c55f0aee15bc59041d58af208ac9c7417d85ae4b7c378416b8aea15bc5c9400d82d600343ce82c90cfd05ae006816b0c9a191c49a843524e905ae163826502d605f45e681d507ea2eb20eac2c704ca05ac0be8bcd00aa075454a80870f2e0b1c006826502fa2f340b581d5152a021c02a8435059a487c0108407028e100a203c0551251100e1048d9a83ab015400682c702fa511c367816b179a099422f81810126005401c803b05920be417e82dd042208240f68cd10412106416582dd057e06040ea877f08061c0c1bd8407083a0f5c760441d93c6106c4218845106a22d49e78f6b0622156c291898c880f2de45bb8ac91c7615e43ed4403842e0b2c16e86fb11320ddc95185e3066a0d2a0eac6fd0e0a1a541bd86bb03aa2f2c5bb41d583aa0c4494941d5932607544b542c98ee61d9431b86fd0bfa1aa41fd417d82d60034163826520ae0234585817d0c6e088c4cd898282fb0b1c132816b20ae021402a843502fa08ec06192e31da60364ae7802082fb05ac00682c704ca415c617890902fa1e140468b0b0462110c561857905922de45a2865713362dd42268b71098a17a2164c2c704ca415c0468b0b010a003402a843505920dec1bf8703161217f436883771822185c5e3922108fa1172164c3d720ae30bc4848579109e14dc4c1844d10a507562bc93b307ae1074422417d96a22eb41838b7c82d700340a2c7a107d605f2078c6370c721df2006c2c704ca00340b580f1028a4aa453f4145858e0994078808d02d600345208bab0a722e640a2925307610516006816b058e0994440400d81e25074163800d2aa2023413284351146114c24140d781ae19647cd40f1801a05ac163826500aa110c0a280870076100c16481d500aa051422f82c704ca05ac00680870076100c22180630c961924164840701e208d42588305019649cc9e5948b0ca2197cac48541148a5214af78a36896310d42a088a3145e114c925936f042e332a078c0f1147e12c45bb40f1a796522c32f8ad1170602d42619001201e3f342f980f08963192c182838d1696511c92592831686084410482dd03d9101e02a843512a2150446c8992880729045d589950806415c9549468880715045d28403040a08449f492468807511c5c292a916f21e342018ad3080e082417b82cb05ba25843854407a5522de42df92470ab61d943cc82f9175a0afc16583d717722daa201d38d047e1a5c0f64145801a05ac163826500aa10d404984031756101c5d292a926c209145bc90570ab6491c3c687650f320bf4a2482f9175a084415f82cb05ba2dac1e98bb9028a2b4a203c055058e09940b5800d0126100c2038bab0f16265411a8063088610d429a8b9908a611340b98ccb170a03349138bad0aea57bc91286510cb202d45a68ad3289208e40da95ce880f0b1c132816b0806265402a8093098e2e14a2389788807015404982c704ca110ca8c81d5080654644c984070a6a263a201c64b00aa) (ReplayFast.packedGroup 6 0x1b143b782151a0a20fc7168da11c061afc1a2833b1ac2341c2168abb1bfa0f246f99303008e1f3c3e8878114ea0ed42f987ab01a21c1c0d886f708ee342c04e88d2907f34ac28f454787b200041a385131ed238b4292854689ab046c1ec80010b5a16c426a8aa9030a20fc191c3470a260c8a41fc3d900021eee6d08de30a22303c6df44d582360f6400085b10b66150454784d50a2217ee25f8f5889ab046c26a8d050bf638b419d8e1b085a37cc44087ce8bf71dbc3b385b1041a085428f86bf068a0cec55783c914e617ec1e98427150117ee76c8edf1b7217ec4e044d5868e0c8e7168c0f1e21046e10d820d1e2d025602483d9000216b42d787bb11ee01243dd83390686135410f83d9000216b42d88e3911fe144c0af883f1c3637cc7018dfd025200ac61e92bb0bee214442a811b10f6229c19194ed012a14e429a8a26907f00a408985d30dd60a9ca7147bb89aa087c10d85ad0b6208340cf8e390f7600a42fc883f050e096c3fd88a70d421bac089483f89aa16b410f85b1043608340cf8e390f76228c15381128f7736840138185085a1f544648d630225175e0c28dbf1a0225d226ac5cb134a1a1434187bb1ba606146a087bb1ba6061401485d702260a9c728421f89aa087a3ddc3391d5d087e3b38775043e35541a386fc843f1eec1d483ab030a1d9c3ba81130dfa087c35d85df14711eee3dd8e2d068e386c2778d548f770f6400087bb068e531c03547bb8ece1dd46aa81851a561bf226ac7670eea1a5437e406b80d63c442758f6880d7140c2768efe8093253469a8df9107e00a402487bb249a3b1c09084ef027d0126014812709aa012403580ed1d8a1efc2928ec6929b25346d94d4180520a346f84d2b82263ddc263c4c7181125367638df91a52253475f4d2987b2531c0004d27a462231268fc21b0b5a16c41068d1e89ef356c6a584f71a7534960a985989a3f069447f4d0f87160aea686c5af0b66121c3dd924d039237346e78cfd891637223dcc7bb249a0722374cd3b2576356a2a3cf111ab6094401485472939168e04780910b5a16cc3a894590a721efa2a3d2a5024d131e3dc8126891313ac4ba41278052011c146806e824b33f434183d90b46122468380490a8e1384223854500d61ba40928127019a131c11a935f0b71342e023806b01ee3852684c3d90e8e00024afc96312be14d44b348018b5a16c440089e3125724ac5d34d079c3614942444d059a0a00d40158d1c9a0b36fc0138d3a885b386c2168da09a07149467f94f929d9340614f8dac8fd700d43f54cff8a4a49b2501c02f263d26963418e1a852b0a541478dee8de70e2c379483f830a061c69a48018b5a16c44f18b908bbf09846b3829b1a45152e01989a487db057c1f643d99bb2177c24684911df237642ef8495091a044c1ec80031b0e3c6c22f81131a8e3a3c16f8e6d05ce48ac50143d99bb2177c24a848d02261d9c3ba8d87284e139c1ec8f590dfa1bac7a585b10b5e20021eccf7707b23d2c2a581210a4a20fc93648018a96375a2efc5df100133ee15c88528bbf044c2ef8f350ce23a1a2efcddf0b5a16c42ef8d4308be3cd478a85b719c2149479c45df8226174c70785f5054e177a675c0470092000a400cef3092e3cd20fdc80103f533a63418efe99cf19240954c1b9c96306a552cdaf14360f4c50e40b9868a02e23cbc3930f2e55f41ba8761154909562608254921b004c00b80ab0126066c4864ce580725082671c575109d2c7e35c86a90bd902fe1fb80be960f2c7c5838b9119bf14f45214cdb980e208266ccccd152e14d45474ccd8a6e3aa2664c12109f213823afc5fb006e13dc3af44b18cae12c2661c4cd0aea4de2660c79f2991041e2bb8106997330d40cf48ff91f238e447f405980ba0162390c78f2705070e0e1872107c254fa65ac57508a90fbe3cd86bf07de1d2a0f7c1b503dd2d16aa0832518762d12659c239260e07b2658c0e7004105562c581b902a932be268823526c530562fc82a5182a53a412c46598cb25732656c78328a918b62c1955b0b8512c62ba84b083eb0ff40fa462b8c5a171c3154cab804e38ca480c6132049173648085cc8d6324043584bb192022ec220ec90108391a9648086a499472404a24474f92021d3a167c901059d203e480880e84c7240413143cd92020f3264fc901244d233e48088ce993724046a6447f920211fa1f3c90107cd02de48080b6825724040954c9992023f420dac9010369325e4809274992724049484c8b92024f0a642c90126dd06be48081ae91eb240447a48f3920223ca640c9011ca50676480819c98ff240471a4c7b9202398a63ac9011d5931ce48094ce810324040404c71920250ca634c9012971319e4808f3e98cb2404a4a4151920205420a4c9010291318e48092da98bf2404a114c5392024ed2628c901269131364809322988f24049344c3f9202481a389c9010e2530ee4809220986b240490f4c2d9202488a010c901004117b648085ec98570f5c9e293ad0e69309e76980b0984700cc342931e8dcf047c34286e69837002471182991be91f2e3c187ca930713fc4c14b0187d24f823acc2890eb119ee695867a897317ec25c42c18b5a0b0207cc17501f11b2e36590d88f271e4c64943e587ca2c0223ec66308f9020e0418dca982f020c7464c0d81063bda5f3c0831a89)) (q (ReplayFast.packedGroup 6 0x168e2df85bd040e532a2cdcfdb228a123c8a1456790e23b9a2a3c175026914260a3815716fd0f6e19283db0f2d0b5629a8541154d06fe16a81bf27a113de2ff8bb089e70a5401f8151018d13c634d857f0e69136e02d805701a11366108929b2422198c25d44d5854e25d2243c5f10fdd11de23b848720b61424822448789e213cc8254477923e41721efc71707be1d2a20ec6af083911d605580d080b30e5464040018002016221ac001284110b60008ce48857000448043d9800224321dac00110e903c600080f08647000421a424b8002092a0ffc00103fd09a60008268855300046ac42958002562a128c001253d08860009208843f00049bf421b8002496210ac00127e508360008c5e839300049fa41b180024c620c4c00125ed04fe0008f22824b000461f411b80024902089c0010ef903460008220813b0dec47482a912f502564958b9080d708a41e88e1726610126024806b171a14dc5c5406b8a7a2bf2024ca39147614bc51f40258be2349c35040039b3a1b0a000c003004a126400180491c0a01ac012800309b233f41ec80010b5e16b42738d3e8093012404a406b9bb2000c0358025013a122c7a3409d813a048400184f9006a0f640008475012a071c3d8949c813b009404e800280d70094001806b013b122c6ec8f3880d7000c2fb80350a1e10ec428887b0d0627040358cc8812b0094001848b0b5e16cc6e78e0e80d714e43714049981e000a012c003004a303c70a4027965e15045114025800613ac7a54003804e1d9c2d887750b5e16cc012804908be373c08986fd00063d6478d8f351e961bac2928ddc80071d9c0128775004e1bf408985b30b5e373c3bc85ad0b6219fc04a8853052a29ac00185250f7e02349a9862100d502563b380250eea009c37e85a280d716c42d785b319523374260846f1e690126012806b1e2233a408985d30be21bac35088c5115618a40898e7f0542380a012c3d90002086c2d6820d0b5e34240128d7d009202540d085151a7d025602481811a123bfc01381991c0636fc0908d95006636949268094809334240248e03068e36fc0198d951dfe04840898f770ba617d4147854b04b653d43fa8539067621eca768ea68093342475f80251afa136477983d9000216b42d885af0b66012447f85151b7e061c08986f5152e11bc559404987b200042d685af0d7624f2012c0251a120f6400085151b7e044c7bb85d3013a3afc37a8048813b044c1ec80011a123bfc01285151b7e04842738e030bea34f41a28ed8812b1fec08984db1eed00960128d09004e16b42d881131eee025447f809110020a3c70140959a12044c2e98f770dbe01262a58e02804f0254013811b1a75009e04a80490872009c6ad86ef0139009e0138037012a0124068828b0ba2352c275949d10a2216443d87d71ad6072469883411a39034604a802707b2000408d80d11a75046e1ec80010e8e0254024837b043608340d287670b5a16c43ba8d5b0e02046c47f40d1953e25d468e8eb500d5027604a8d5b1a9613dc3418214812b01241bd8095043608340d2802705460f6400085ad0b6216cc04e84e7031625d40688f110a2604fc55485fb151d03460248027298233ac089409d8eea01241bd8767012a1c0468f409587b200040248027054600a4068809d09ce14444ba8094813b01241bd821b041a06941ec80010b5a16c43ba85af0139025677f80950f7236fa068c04906f6086c10681a507b200042d685b10eea16bc0684095890e06243f8402780920dec1ec8001043616b42d8820d0eea16bc0d280271b420254068c515013b23fc5a08596812b009c6d08d2300920dec10d820d034a0f6400087670b5a16c43ba87011c5a23fc71c89a50dde144c4cf8e02804f348c024818b012a36547018027026e386c2168121138234343e785cb1a0e35fa04acd23004e01240c5837b043608340d283d9000216c470d84ef03921f3c3e887ad10f61c1c4438487024a341c71685111535012602480950362356c068821f1a461b7c0898f77013a174ca71854b006e34746948d3a843f086c2d685b1041a25bc47f41b181a2348c10d85ad0b6208340d88d1d033e141c01988f9043e1a0c6a5421fa63e348a0d8c69501a2352c34184ed036234a410acd231a7600dc37441b187b200046a586831a4616b42d885af11f2054c2cd87250ebe531c69d40d19a46139c068811b181e34ea08dcd230bf2139c1ec80010a2634746a580330d06048408d84e10a4a174408985d30dd6177ca71411b89ce0f6400085ad0b5e220c43d87d71186495c2b3897081a3139c1ec80011ab6144469d8c0f1a45027608985df1eed0256024821f013a139c04a409d87b2000410d85ad0b6208342d788ff1a4a067a04ac049012a0f6400082510646087c08d83d9000216c404e8aad030a1eea04ec21f02360f643b785ad042a16bc2d9813f1a0a13547168da11c061afc1a2833b030a35842158d07085a2b046fe83c91be62a5c5598ab91232011c3e787d10f0a315c53c83b50f56034438381b10e5a11dc685809d11c913562eb883e827f0f6400085111ed238b46f181210a4a00a40c2813e84a3012404a83d90002135429c85470d8a14447b48e2d1bc604842928029027f04fc12887d10e0e049a362c049012a135429c85470b5a046c29a89150b5e2ac42d98a93122e) (q (ReplayFast.packedGroup 6 0x196c4098c85189a1874006845f153d15761f0804c83f72c3c1c28aee809b01342db80c10176030c5b7865b0ffe03b417082df013a4dec56381fb11ba30d493541fba132462488191230aba3ea46048e490fea07ec86f404d8b6e030c5b7865b0ffe19bc07682e105be4deca6e817d158e4cdc88190df22460134006918095db004c0674adb95da2b6a666d55105e2540c3ff8ac908be3b7429684bf199a2a9454c4ac988c2003454f45b78b6e0452563cac9158d16de68586610c8a4cd490d8edd256a4dec16e87ab017e2dbc32d87ff010a4cdc79b8c7108a2295c68685b7093620ec7f34d0d9fe2123c8cd4d0b96de537432d817d2a060bc4aa88bd18a56228a1c1c3831515246648c8a4496df196c3804aed85fe0f5c1e88bd095b70bfc56d83d315d92b2671d83d707a22dba563cad7158e2b22669c57d0b02334a683d41f0795340619683c699fb08a446b4a7595762a1453a870d11af1e1c75b43338f0e39bc46b42d385a60ccc1e4465b9a02196c16f937b19fa341a684c55b0aae2cd2683c4691c920ae2682cc2d0a55340608a8cfd811e196a0dec55b037a2cd25b4c0ab05b1196e32d824184820234aa98b6900e933761ea8bc28a1f4c5c287932f08ed196e32d949907612c462ba85771621098e1318542944733748e68a22809b0b9c02643bf877e044a676c39704f933ae130800911a23cdc0c4473585661cd254ad095217642dc83c84e521550a4e3a990811f120a4c8314759a1062a5486647538ea61d6414f829d1f2904fe3b58887027d33a664b8a6b0e72044a08bd551022e0de406c8327004125be89c910b236a43a485591bf2bc240fa32dc79d0cb619fa467c44f119d0abe38a8112854725bc15790af05463eca157c2a5055e3e2a4b7d18921320a9c7d4465b8cb619744b74ce5802a092a66dc26104fe1f1600481888dcf1b9c92e419f99b61f1202ec46900ba067a66ed1d3239a4012664d0ad1f620a9c8e14ca9a9422b2a647c20f016230ea63ac55f0aee2b3a602c23b18ea531c0f64b1f8aea301237cc6f9163d15768c08fa9213215748c44c83881a30ec01080d102660de2640c17f01a131f67e390ab093642b260fc89308c12f5e1f3888a8d6f1adc5eb8fc896fb0d44a3b833487072df41c18c1e98bf113c76e46e3a036433c37190da98b31e7417892dd0b992c7e0788b1e96b728fc5bb837f16b52a9e5538b7698af2e74522853717511dbe24d848d092e3ffa0d8c1b10edd30fe19295228ae315cc2b88ad68adf30f42bb856f159530f65cf856b15a1027604e8fac980b1604568417782ee14a25fecc410bda232636b88c897af1adc5eb4bf7946e2e1c29c8b80958b19845fb4a9f9fae44a424c91248517422c8a29029153e422c869828b22511bf637e8345245d0e0656a8ac507022b2202ec05d02e611725fdc5f504bd2f3e61d8c3507612eee2ec85e30d8518fe32f863e96eb0e3c1c48b0e96d3051c0cf4b61830a363259ecbbb15092cbe36883990e0928b65528a2c8a97182c2a54afd8d220d32575cced196e316441b8bfc9583166c24c848b1fb92ae617883749567061c0c58f829563221c9d84a09842e2822557c88706f12ab629488a295531f947594aa7946a14dc5ba4a9b80f24eaa52aca552aea2ff2547cb690e1a2ea20cec15703392a0619b8343026929e63bb82190a5929ce0a7802094d7325c37e4a579fda466424a919e9447122c80544ab97fa2bac60284ab179d278e64b890284c7196c131417f802e05fa4d2d345050902564f18094933f136c13e497b910e044a3d5c0170f5505260728149033d25c61bb833706f125be58f920292bf0a84a71492b925625424a6c661081e1e7464b8112927b486c230492b86fe261248fcfcd12ea400248cc37f16c1245e0068460922b53f4522490d83120a0a480c22b044e264a47cc24d07620da406844a9a1424274254909e8a17142c23b450f88ee143c98b48e591ca323a47bc6390e3617b23d5c0110f550efe1df86d70bd923a61a4869291cb2a2c29b8c8291a72cf463e48c988a61872400cc1910023232462c44d11fd230e64d8692910f1b6436a85ec910735b44af488187ce155a438c4cb10e11996334866504c7098c90148758f2a1be40ff86a490e3133492848598dd6061403b483f8c7a17b20bfc01d02fd20061c38a848fe3082c10e81188fdf029c07547d18fa21bd437791c68faf08e40f647d39ff646ec24a91b48fa3462c3759188890f1bb424347cf9ae63d7a3dfc1d115b91ee63dc8ffa8f771bac01247b981f603d47d746198422082464981ec86d718641b547b18c320a1210ac261001208541b780f10bd91d9e478876723591eae00c8c988f2f08443bec20903e11de6ab18b7a84a3094410a83508eeb1e949a6476f82fe03423b3c8f10ecd0cce19985ec8ecf46ec24891b48ebf2fec2a08a568e8f0acc9c8473588d21cb61ca8e488e0f3fe47fb84a91ff51c063ce922f0cfd1bde0c482848dd3364438185fd192d1b1619580208d4304bc0104663809e51b22fdd157229e434468191168bef084410b81348bbf102c19582950041175e61a87d2894f129ca6945d387ce15522e8c20b043a045a2d9cc9b0aa116c6098817e83f3514ca8281f88b5f17e479045ada9d225c2279cc2d0a5106560dd8020831f00fc0c78195052a13cc06381dd0361) (ReplayFast.packedGroup 6 0x22403f80208f8b09843e2479d8b525112217c3d715a5026621780988b9b13ec4594069805201a2164c30d12a5035611a80d4821700cc0854263804e1924164803901260154400879d0b9a19fc2f182628f23079c3c84801804e0b2401c809300a60154028854f018e522c324864510020ec444384a10c7d2006013854f059200e4049805300aa0144063864905e2150c0be947517a11e460f0842c8c7f19246428c4d0c390b2632486450592173464b86a9120518ce59a863322c10b2632480270a9e0b2431f82e327de08143d293cb0256198440995b28c7f0fac164456d9146220c4a2831989861334a39856d15250b2618c86490c8a0ec44438791059200f40138461001a1924322854f03b623bc31f859a85930ec4013854f01262f3c027805324960b220edc54f08c2003402a859b012634e401d844d089e076c47f47918c8a192418c83b1110e1e442e2820712e22b144774791804e0c641d886450c92221c19b921d012600f41a2834307ee0b743c8864b004e153c69c851f26d21c1e2dc8bff009916e62d085b9178a1c06a3e8cd316450c66013854f0e0e117c01e809300a2503c02983190e020bc464588dd02fa1914242852d0c9211043258bd10f46183447785830256224c63d868109ce009c337832d17ee12a440084c3234646842fc8ed10dd622ba400c991130e262406989988fdb200489447078632009c322854f0e0e12143c8c461001a166e560859b22aa124c7ef4707804e1c04a07809300760bc42308ac9089e237464283290e0e555416e93688e0f0ca41a546f3902e46521c7c38f13b5196614e82ab218916e6397902b22923874847454f80264b32285c02105a706ec16943d98c862f5c35843858de6304c1c28c7685df029c1ec41898a122822026c54f009a2dca03ad14d222a42146119026809b26341828b46804f507402680270f3a2cba013c04d004e01d4322864905dd009e0268189018202ec61d802700ea1e44322864905be221c9bd837908e7301c2344471a2c23ed414f90bc883730ec1ba41bd967a342a013c1890176030406180750f220134206810f021a106c9b88c3b107a034432586450c920b7c55c888726f60dec90e8c832722067c01083e717ae09846758c0717a2317c0dd812d16121dfc23084390a1620ec0de8cd9004e18cc239847122fa414488888051529142e41e8a7f0c66288a20dc2e1031105460a887d6831304540c486490c8a013403a82ef910e548a0c4c0750f220134206850b00f20214aa882f10c963cdc1ba83790e8e09845628c0718be06249e5877f08c210e40cf80bf107a0dec76983550836228c3f682e307920afc2dc8a5510760bbc53f8a9314ea126c38345b9907a336425f8a7f0cb234242dc4659912a228494a884d0cb2234c525957517b929fe89c90ab054246f23f6c0bf107a0dec1e782dd07c20d141a1882f06c211443f68a2394aa0bbc54e8a748fdb33640de84bf0fda2fe2469cadb24dd20be0108c69184d106e0cf883d06f611b469c86b12b8e0b8c1e788a3004e29541778a75144e160455d42ef91a6106c17f8843252a0bbc3ffccb70adb14e4652402799b212fc24f8577290a14dc013449f893e15b42dc47eda2fa41448f890bd23de047c01982a1105d1dbe35391e7201a124c8e946a78ede288a285c075009a4dec99a866104f20b340428ed32aa20bc479b8ab9190a326434983470a8d13d627a850b23b912ae28e84408227005c140407580ea01343248645110e0c9c1948c53190a313413d84570c3901d603a8edd009a0ca42278c8480eb0134089832700e9044e32287ed0dd201341948c850c060c9408987ed0c921914443831b2aa202fc09583770c3609e42554633897e3362255c79104c21dfc3ff883d0c96013417182bf0d4e18cc59e8a7f097e2a5c6878b110b72225494a865909560e3c5254a97a37a0aac89c4633809a1e4432587ff05c61ed435381150c6620ec4108cd9199a2d9c25446a79042228a319d1852132462489186331fcd044e08a82dd26f60f3c3f687ff0c92013432288870c960c6c3c8840d00f20214aa88f3706ee1a9c08982610efe3194ae3833f07ee0364613883d08da2dbc6868b3d14fe12fc54b85b9290a0e245884a97897e225444b886d116a4fdc54b8bdf1622535c5e14a9787160e2452c4a7f952e31bc5818c3714fe29f254bc38b07122a5a59ecb3d07120e3c6464d0d8586228a685cb77174e0e3451f4b6f907a0b0c4518b6f14aa244420d82ff108644c489792950dd60bbc65b4d07a14225d48c74b6f99b212fc8508b67a2522d6615091a09003449c2478fd68fdb01341cc87ec85930b2406747ed809a0d8c1b286490c8a221c3c887ed0942321462682e30c3a1ed42298115001a117c4518ac112891fb6026836506c61924322888712e11e460268395009a19143248791018202ec5b38c85110e09d46454791809a510c13a8c852aa2318232dc88706ed16de5418a6d150a292c3f68a7c809b013432d892e87770eec400455d97222d645b9404d8c960132169c2d30795076e0ed85ec826704cc06840818f22228a026c55d009a02042db82df1e6e341a2dbc2e105be3cdc1e383cb026601e46294081822a01342db865b0ffe2dbc46e83e105c60b44040832b028e0d2a37fc79d0dfd16de769855d009a0bc4324936d29ba)))) (q (q (ReplayFast.packedGroup 6 0x117c1d88821008a098c2ff8b6f1a2e3b4c03c85431c6e00f41b583630a8e379c308801d18e21d1c2f08a230c9e0b8c1f180af11464d4c33186b19fbe455424a91608cc717ec3af84c10c4232da308c0990041151e1b18ed30bfe150c01e8c690133053c2a34045806e117c2ff8543007a098c2a78093008a0144029804f01324aa41f58ac10c7a193c30886278ee65644a488e070cc615b2308c4bb17fa15b204cc5ff0762128456e83b11042139c2ff8d390ada3864327863d05c62b9419b8ae10bf6026461092968bf73f8c247915a813317ec04c848f1f8516468c98fe888071644483428988060a8414490ea8b731d5c9e442b1876223cc95b408582160c0a01bc917010a00dc40183eb14c6108c3b282b1085208b2186d23f10820c3458343b3881a25ea163d1bb201a073482841bd907a06f466c88a30caa28442bb8b75145503e63da8d1728ca1db43584085922e021206cca2305ba20bc06c80f918ca23641404085858e098c01b859b0c76206c0428ed31bce4b8c1d98dc50b720fe435a89bc8b7318ecae285a10b7218443d78da287670b1c13180370b3618ec40d92e31bce2a7caa88085266e16340de8c6109963f7c8a28bc90766458427385a126a20fe44de4315862a303c8ca86eb232d08b649d854f04c6179c1a986c100764c7464c817d169e2eac5d7899714862e9c3db822d1969101e31d8a230bba0b741fc83f71a5a10cc9b484070d824e440be862717550b1e48b854f006e098c2cd8a9f0c76381c163871d019e070c46e89190c9a254e64b8b409233101ca86471d858e166c31d8037153e098c51185dd1a5a0fe41fb843327221cbc0be871d0dda101c459c6270b191c768a58fe30932458a313cbaf15aa173e4cb81fd16f50b1e2a7859b1a72098c313848326d24c7416e82c6895b189c5864037922e00da085c4ad282d00de01b839307d62b042e7833b067225f408546e78d96327a03ac7130d2500de48b803700ea0ce41a183990b9f0b8c2cd87b5015e345424185ce80eb098c01b8b3d00ea25f408582e28c4719343ca410b8b360ecc68a90270a92042a03ac263167a1b7c4be833700ea303c80a907f1eaa424a2e7c1f7019d120e24194648b0f191c44383e287ff2a4c53a830d15850b264848853251e0b2425f8bbc87c705e41914037922e00da1e0cc0708c10ece6078fc30932422a01bc0370762254c1d982e300f202141e0859b08c21ed4057844d0042053c47f43c184c60b1e171859b08c21ed4057844f058e179c356843287670d141a183f907ee254c1e041db8f12161a01bc54f07620d5413181db0b9e1b9c01d833907c628dc27380cf0766070c7038d110c4600dc1ff46e78b3634e470382c70206179a2e7c263068a0cdc1a18a2305ba25f44ce854f0b361cbc2308d3900aa11345a48093180e008c37388b3181e173c83f871d2119076e49d854f076224640ed803b1c560082163c9bb06a2511c16341db85c618f42a7859b1a72381c0e180cf288e26ec2fe81da92330d141a183f907ee0f0628f85b8870724641c143b787820edc19a45d58da2319201bc037159116362c68a4115722de22c6c5d50b19317e3a8928f0712214a611ce2b0125257e304895e92832504147902d22e2308c88f494b92962502613d0292116459488c850718452d5e5ab9514961b34540fb951495272a4c5864c01aaa2532c95b4b718ec6045a5abc1f71cbd1b9e4ce914d210a44543739026946f24ec2a7809319321dcc90e437f946e2d5c1bf8b7097f32b1c89c4b6596ca2dcc1e98b9291d3243c474426b8be61a1c1354bdfa24a408c27c912a965f2cbc81d4bc582da318c5df4bc3a15a0a848e14bbf8a9e24ec64c816c96df05e4ac947958f2a33a249ac9350c9d2d9e1688020967b1ad41a285e6965f140c27f91489387270c80a4b27a03613bc86a4afb95f62c9c1e98b0495d31d744d4c9a90a0e45ba570d0d322a24464681915e9297182c147854b29c600bc7de4941a036436c37dcc232191026604c8bbe8df31bec37c46e38dc6452a3afc4c519b10c0e18189408d83252c89786eb22610c3e36083038ebe0c0c18789aa8ebf30041808a0e8d831b04181830f24a91b0636083010ebd25064a08baa95bb31fc25d4adb98c60bf2569cfdb005a409a564c0311f85173e2e786eb0c424534570909295830fac1714abb965a4df40bc864e95730e345d54a9782b231c2549cac305fe2ba253acac306062b721ffcfdb210a00bc1ff47238e461f12511c5d90bc234b2504d369180d1b8e867828f21090f8e1d8854f00761b8c97e80930ed61dcc11f83e30f56033a4c8d4df00a6537406e82fa92e3221c6454953849201e49b987631bce03740428461180e045a2e7c5cf0dd61cba2f3d5c50c7a0b8a04cc5f5051e17ec864901b023e02622eec5e70bba34b249dc01525f5240e603861b169122ce8b8914b205a24ec88f46e3a63a22ca085cfdb210a44cc08591468c4734441ff8c0f120642221ffd085222a0ffc8a345cf8b9e188c86790850a96409a2e7c5cf0c161b8a311c5f30c4610ea481cc0f09263f0a479c3eb0761234e19283c69167153c01d809319160ce490e48af840e07b206cc0d9184d01a614f8068827f1d8c09f484d8ad232b2167c5db059d205e36d88f28e371c6c68048058c76206a0dfc0e1037d0f7e3cd83de9003) (q (ReplayFast.packedGroup 6 0x4cc08d80a3021609a42b68990821700dc01c80530126043c08694df18a604cc08d80a30216264497c921b05b617641a881698d76150a085c3990145036657f8c06814700dc27a810f0146523406c83c101464aa401b84f5021a009c22f8039021602ec15887630eca524425d88a3128a4d4c3a8875f09821ffa085c393014503660518409006e13d4086810f00f200e405d8c5302660364210928705b61d8c20d899081b313d4051839328f65372051c03709ea043408780790782117c01c80d90146314c08581b311ba05a4013840f0ed21dec761937309760b220b4c037021e043408d813302d106ce2068133289d042e01380bb0762208464187630ee64dcc45c8bf2814713d401b810d021e01e4a6f8c530236042c0d980a329b906ce01b810f021a537c6298133023602ec01c841b0ee61b649c8856d26f9036601b84f5021a043c03c80d90a6e0b84629811b08dd036601b84f5021a043c03c83c108be00e408580bb01860ec4410840d004e509c17080d9179e320c01080d109421d8c36c8de903764dcc64f81b3155a248c319883a8c4f458c46f8c26821700dc1e084f5007201e408683b1081a043c1b480d1052a00840968027284e17fc170810b2a7a26ea27ac0370072024c34f83c10c4e098c95480370072024c029854f08be3aac3b1949109e9189e01b80390126013c029862704c605b416f82f68c4f00dc01c80930d3e0f0431382630a6e00dc01c809300a6014422f87911cd2198c46e91290a520112331c82109e9189e01b803901261a7c1e083b104c600dc01c809300a6117c410840d0f2239a427ac8a3008a25121e0c4f500f20f0433186272946237448b8037021a043c73a86108cc70f0401b84f5021a043c03c8627076210243084627878200dc27a810d021e01e420686118236314a1e0c917078111be099834a814700dc086810f0072103c23780a3004204cc2b6c2db06950f0627a83c10ada528a2c8c133004115b627a83c128f2102401b810d021e01e41c992a907d60ac43b08c530266314c061802706a217f4a868451131504ce0988132878300dc27a8079078215b42c888dd224a2f7c60790808b23314c193834a87830ec4206803709ea043c08680790ada314c9298327007202ec5e78de9004e0b7c6b483510bfa2dbc55d8b43078252c422e8c1f131515b617080368a8f23243894537881a237473a452d807207740f184348a1f08cc3e5450d892e423a27ac0370072308a269c6bf06a511de28784770a1a13d2254c79f0e7d12468c988cb0b2212447f5446f93223dc20d9c40d187637a406881b30b3910a6841897522650abe3cd82ae80632b4c01a80311f79101e273897487c7400424a91c88557134c26684cb13290a76155829d217d0c3e8a2908b22ca3874814421f843e2432116c6b30e0506f63658c630f2906ae5ac90a0827f12dc25a94650412085c0d541179a06423207cc7730eca1bf206cc4b7061e12ea04cc75115ea49442a39386808b220c2679352806f00dc22f85ff0a8600f413180451b8a026403c8b6f2aa203e4a5180d907f21afc70c8353029e14a408b40d984c603e404c8045006e17fca51845f16de345c03c85431b8a00f4a86864f0c7a2cb408582e3105e05f406c814f02ee23745fb8bf3252e12a447d84c11126441c81a919921c657848d140f9806e117c13185ff01322dbc68b8ed300f2150c0228dc5007a528c07c817d027e191c1fc86bf1c323014360885317fa2eac0de9128827f528ca86864f0fda18f446e80d905c503e604c8045294600dc22f82630bfe2dbc68b95511da601e42a18dc5007a02fc085864f1a5a04fc35f8e1905c614b436080f90fda4d4c62f81bc8217178459693908133011401b85ff04c6042c40180988217098c01b803d0a9e042c049805308be17fc2a180451b8a2efc0b68bc50ee6564c3ad944715524d542b6410b806e117c2ff8543008a3714131810b100610a41f595930459042e131803708be17fc2a180451b8a00f40498053009e153c08584b70976101c187c3bd2b22381a085c17d0a8634e43f688dd0b1a30444b88c210c22191c8b194750dea22ca022c03708be17fc2a1843904c601141d286bb24063e3c18780791da655446178d1700e60f8c45c86cd0216242416480bf0dce56d43c994f307fe543458585770ab214dc24f8b8108de2e52085c6bb24061b3436f84e70bfe1b9ca86810a8a8f12fc4ea43e3873253741b58b2d12690c3e01b804508be17fc2a186bb24060e9436f84e7007a098c2a78093177e014c02786cd097634e4373810b8c9e18f417183370686309c2fd894b1f86123c8444045806e17fc131810b008a51e404cc64f0c7a2b02022c03708be042c13185ff16de01e4022803d0762208404c88b917e609245b893728133098c022810b006e17fc22f83b110422dbc76980790a8600f42a38de70132045e6388bf281330d8c04c410b808a00dc22f85ff0a8600f4131854f0126014c08b92a907d62b0431e864f0c4e00f404987ab06060c3c08541178126014c02883b109422f12022c0370bfe117c131804516de345c08b839328f651e495494dd2a1a0fac6008610822f00dc22f804504c617fc5b78d1700f200f41d8882107c6045c6f386110c761ed469682e2822f082440281170ec64dcc308c8a326a6198c4a243e3806e) (ReplayFast.packedGroup 6 0x25d480b45378a6e2794260925087830f042a085b693fb2d445be4561948a28f42b08a3e93f3038c65849f5895e373a4f6d1d312ea42f2466c7651199076e0ed8ad0909331d461e41db93262e945a581db174d1f1e3e387c91056212420f8c19191a316c54248858ec622124efce451215275e3e28c9e93ab210429541df83ca077c06849b98e760c8c215866c9323133c67b498393a227c412a89de92ef25dc2cf497b881614b44bd488b923a2a544ba888a92f7001c4ba8dfa92ef36d42964587881a19342c34971816230b24a5c2912a1a0e12465c5f9188a497245cc8b91195250632687130e9524ee5928b0512ee21bc589493598760de2495cc7919ae328443789f4923b42ac60791ac91a714b438088d28a8f1db42a347238e460a0248dcb73171e2b2c0fe898c923331e466b82551941234e664857da15a25d48d7456d8afa15ec56b44e989d2234a27ec919117215b427e84ff23c52466465856d23f6140c8ef491794b627fa46fcca917190ffe13283fe917313f427f91b282e705cc2958763117123661d8925311fd234e4c191e109d647da465d1c50a0646ba2b2c5650afa2cc245cc76b0ee60efa082c0b502091bc605a86f0916736d42cf48af8bfa191c639810a8d571aac39c842b193d222e8869177239213948e84873875600da420c76b0ee61ddc1df48378c76222a41ac397006d20c6a2c852f099e1334667853119c11666703859900f120be5d3853f147d1c7e38f88d28d6715d42af8c89071a33c22aec1e703c20ed21c5c6b319650e1664d855887031a0c01241fb83f60e021bec3850ab907ee0fd838b06fa2bda3dcc7b901f603f47be481b9fb244e407b8f9e900b221c9ca47ff958e46ea359c0c5017a30d49794475814e11d20e4c1c90d651fb672293c88f83468c7fa8499232d1ae605a87c087130e2435c445b925626220bdc17b08b51fae57e874c8e631cc44cb43e387c6275a256c0af09591f2e0f593ae88b7039c22d4411931225ac1eb8998870f10445778a1d070e2c3a3dbc217191d1eae05480d08f431dac30e46c595b21b141e347958d3e0a023c8c7e506691dbe06280bd19151d7e1268753852a031a3a3c74712a10e3e5c58a390a722e421c4c75307120e3a3a9c9590716259a3a8c91b132d14be90a852f13f214c4505453b8a5a20ec29d81688e9b0d345f883528e8f28d41828a2e8e7f052c092471d96f60c145a742ff897e0bfca5f414d807e3a0c063814d18e114be29d852f13f9046eac48831132503ae075811a8e3320ec15d854102d10aee5528a2d15160f4453d4169857605a237ec7830fcd1b9e4cb898d0a7e2542371d2d301291b3656a8b7b0e9a2eaa365c88704f24e5214bc29705261d4c7c240ef9ef603bc89446b992a2265c1c689888d674f9c2f646a795664b5a263d0cb1f3a420496b84c7225d071600b81c509b519e60e687ea81b303642344675823654ca331c679251a38c2319c16114e518c663f8b428c4b0b0c13e8c0704fe05ec99c462198fe12d2174c24b05d20cd2268cba709a2265a290c59d0a4115b65638aab0ada18840b4441f923a107c6638cf282d305a462183d51929188eae381950789153e5ea854e8c2347fc4398501106914b62968afb18f20f5461c456d958e2aac31082ba8a9f17f463186c30c8e042a29bc4cf270d14b657d83d707a2313a286c9ed12ba14e44f944f587c2519a25fc4f5099a12fc4e744f58c4a275a1f1ca0d07a6271a18cc319110501e6353876f00f20f8a276c4c10ce9131626291f909de417a262c4ed0a0e4162237cc291bda1c6419a43ff96c62c8a1e0cc6d17ba321c41b8c42876714fc51d42c98dd6152a158ce4305760ac4516853916290ac61eb8c4a84d7195c32a8ade84d347a488891e709ca45f2131c6470c4508064c68b9316e6330c5c641bb998a2a8429c8cd48367318c191416985762c3a08bc3291371042e39e87390765028e33595b881335714049c7a901e101e624e8be880a3083c457404f81323a2a024c3e70ab100de01b80a3009e043ca4d80a3009e00dc086810f00f2042c024800d185e030c0138c5302d21c0c90194e106f6024c45c8d1702660ffc48482c9040215dc4a28351079e213c55340498146012422f805102d21c0a028c037009e0434087807901460144049c34729c21842028c04908be028c0278c2f006e0434087807902161b7c0b492031a2e538462980c3004e04cc1a883f9184e214c02884e70b422ba2028c94100a101ce0048dab1d32152c6f54049806e013c086810f01461b7c01c80c300923714049804f014601240858dc5185e009c03984608093013c01b810d021e01e40598049068e314c08d8e91000e3a6c31884148093013c0518c2f00f2042c08b8037018606cc35a85a118a62a4402486e3128a47fc607850c836700dc059800f021a043c629813305c20d4208bc6bb0a3d024e0b1890f02363a4400480071d3239cc1358e7480e705f41458049182211345998bdf16b64ab4262837e809f00dc01c8093009e028c3d08eab0d3d01468439061022e41fa027c0370072024c02a80a308c2013c2a78039018e48b4a70852c809f098c01b803901260154051805100e6013c2a7810b0dbe031c551816924062efc25d809922c6434c845854b205105a635c8168821700dc01c80530126043c08694df18a6))) (q (ReplayFast.packedGroup 6 0x10ae860897523ad0fee04485c9100100c6215846b006e0e841ca82b3050e038c1fd82dd05f2147c530830f12fa00c45428af50e5e12648a590850dd623f21fdc45901120b8c1a8851f07f6142c32980ce8a170b44195880087f70b8ca2382fd059a084410481ed07f510ae23580e3006e0a1c15983a101120d0c21582e30c7a0ce41ca806306f6116432785ef095a166c03c84d7240a142c0f28a1114b9142e171813709ae48144db8cd10a72059c978818d089a1f645ab88290d6e01e462d82590fea21ec28584e712ea53b44f891d08a171ebc2cf8ded019d10ae171944705fa328c1668c93042208240a783fb80aa0a4495e845d1a0a1d8c3b592470ab216621dac66b07690f361ec87172a290ed63b6866703e10aa64fc83cd096d07c61718b15096e04fc16989f881c7038c23041bb9b4e0f32071c46b01c621cc1d480e2820701e468a82e281c7151c2358647011a038c3cc92991c32040c2de924726ea1d0c39d82070412082c01b842b0566022415489f50b360b7c06387e50722088c187897d011f143426781ba811b023c046803681c7151c07182e10e9229ea071c64d0c8e038c1fd86130ef61dcc235854700aa0ed401b81930336021c0f8958d018e2aa40da89d92a3907c6235864d0c8e038c2a383b5006e021c17183fb0c261dec3b6805505de07c428595b2876b193432383fb0c261d94328846b00aa0dec159808901220ed405982df0fca088c257898b2aee220c47f87b926a6165449484cf13be24421dac61305c62bfc0f8c77314a1038e2a383f901c63a6474594590a6e1bac2278e9b0d5a327a071c46b0a8e015452a89e7006e06640c9819b010e038c16f829505f2031c0da81f1076a1d0c2ca844d10620c3a071c46b13ce00dc043854714aa0154323864d01c6273c53d49e788d61934323854714aa015404489e7154a273caa1898a94ab0acc41a893c8a8f11ac00682b30a8e1e6400680550c8e19340449299248e16f4103820904160aa452a8af285531d2402a86470c9a273c07182a924691aae39e86aa8a8f0fe4235800d011e024404482b314b20b7c57982f90a8e1024af24af38c261f9400d454785be11ac006808f01220acc323864d05f22bcc2a3879b2bc92bce5f9879b2aed2a96235808f0112113c4908c9f10022c2c0634a5988d60034047809101120acc02a86470c9a0b8c52a80e313ce1ed4204840f160929563b9801b07f629461668aa90145279e17186470c9a038c3da8079139f1cec3a083bf08565472071c2e3089e511c3898b15246a038c4fc82d3019d0ffe1ff82b8935b05944d6408587fe0ae40b688570109245e205867b158d132615d8aab02d20ac429c84c9122d268655584cf0982268249fc975127d26864d089e7060e273a245c975091501ae267806a8fcb0be417b8b490ee61f924f8d1cb091e400a485c16d168e2e3c565898d16e6195c2678227121521c63cc840f15b60c8c43844ed89da27c42618c9c90e308242e1441595e628a2203cda7000e54cc5528bff206e1c04438908e800f02cc003800f082a101ca99481b8ad633ba3dcca550f72294452c47b994aa55d4aec470f8f72206a336c70f05f912be257866c83a707440e98fbe962b5454057850a8efb030c08a44d98c4212ec26c877c961b05b42cd4b0b8d5a0cbc55e4b05abca166a580c15f11fd2bfe33684af0b35276625980d080d32764a8a40479f6a40348b090f5217a011c0344af395e62a1a504c2ab0a6e28244924afd8a722caa17bcb7f05ed237e81f902120624134272904e905f09bc0104579975e2e9c2bc8ad48ae3237c2b8882e95f702ac1714af78f6a0b8a57ad061181e433a577d0ff12ea41d22a3c547077d2ba68b0900d01ea3ed2528c5350a82294256fc107169d2b4e49288a2959302f40628cb895431d0c984495d95aa02d44cb470f8a124e5a385c22f06663154386920c819b1c3c066870a82232a844ae831102212b0e67b8c950622284a55fc53f14e527ce4f98c7706223352434c1eb02be2cbc5b2482d85221e52245c48b21511f7e89991410a0610a20f9c1f325ca2da233ec67d248d1a8e4168869094912e6296842880d7076452d898100d62732251c7df160100d625284a312ea00ac01a8f808947128c25284b912ea10ec42888551012229c12986a320f928ae5158e4895730b7c08a4ab385720ffc2334aaf8c6609424dacc13136a0c44612415199f205442d04aad85ea0ffa553c92501291646130800905e609bc1668590954b0a4437c8f2c952702f4062802095170c9c64f845718a529fe5e78aaf07611cfe39c873d0d5a275a396c26100121cfa2b2d59b19d90ffe3968c0684cb09942b283fe93630b949b485372a8629fc855910b1f5e46f48da80290bea483a438c9752291039e25b84b501ce26c229bc8710a6d01d603a8c9e950b3f0c4ba8fda8fb702d43ed41f58b2a07d253dc49726ee458224bcbc91fb6125c7ef41ed842208240f64a7584c200224b1c96306222a12539ca9912d22a2c4378abe947b2e4c5c68b8f131a2dcc7858aca94773e348459163054e3e82332c66514732dfc91c4a37a11e45b41538fa2829302a469c40e185ee082410b80e1029109ae32a86571c8609ac1eb8bec945b42bc60791b0897b301c13e8bb300ae12f2515d253268528460af89fc941727e425e45b7a086) (q (ReplayFast.packedGroup 6 0x18f414182e3124a0b3c1fb890b02da060409340a3822209540c0801b0bfe110401e8023002a004c008942707020dec1fc835105c6028c0b68565076e24943eb890b024f24944e182570ffa2c9c26287bd134e049c33940a38bfe1104009942707f20ee432384a30882004400a8351066a178c141803d0cda05cc051854284ab044400d85ff088200f4008942707020dec1d884f10c9e0a4431e82e307ee0cdc12a816d05022494485856d135216842cf894b040a083c1bc8763248d0956088801b284e17fc1c084f10c9e18f4171833707ee0f3c1d884f506f617fc327863d26d20d54220803d0046509c2bf8255123224ec48d8983016a1f6c7ea8fbd24be3f922bfc5ff0c9e18f49b4813912c113c61d884f50bfe110400994270c8e0fe408b88871376033c631887111b10446088801b0bfe110401e82b90022509c1c0839504a3006c5c483f705c618f472a873b0e820942088c3a7022112b68f390bd222247c4458905081ef3e8c07b8fe08223006c2ff8441007a0ae413080230022509c1c0837b072a12b432782910c7a0a141719369079e0f8419b811104aa246449d857f0b0213c22bfc4ed184d09563ae8254822317fc327863d26d210e409c8111136a24ac49d89f309da16045a6948f13a202d435141398c4619942bf813889e319cc3c08983044e02d47ea8fbd1fca50dc5b042558cca095427887170e1a33f464886f113b50956539853f197e325412a8cf68273188c33284f100ee334409c87170e1a1f9c67e878319211c5e6248c4318ba21bc4e544f18a7e1a6c2788c2b11c625645f18a6c8ccb184c29f8a1d129e287c4378a288c472afc561461392fe2c3c59d886f1639168e30d8468895b006c1c094270bfe110401e839500220ae41fc82e3002a0d449a082510e821e643b286470a860ffc25688c5256912b62a8923d04ca14dc82891ef1f6a47c442c916084a30fe413080090dee1f1464f82f504a10e0638b815f0e2e056c00d8717095a480c2d18e3704c600dc02183430672053c36f84e70bfe193c148863d248619940b68e4f124a2b1c89f90cd227645043058380895b168c01b801b0e2e010c1d883430672494c25682df0d3e17bc31181a702da036449288a3252e1d4470c84cf17f112b600d87170b460ce41a1803715ca18f40a78043298e17fc32788cd0c2611a470c861b08ae113c65184ad0fde05b431b47179b82006a385c5f91a81139691a8537223245548af84e5220118de91a85370d6118be63882848c27221403a45a38c5e0ce41a183a70752006c309845f056601fc02194c70bfe1104273815f0c66203431b864f08fa2b8429b85a3099244d4866913b1a06444a31bc8cd0c6d184e30984688d6f44fc37591408ce73e9c3758fa48ccf10543c48183149629241e88a168ca7255c4ac83d1129d01ae137806a8c5f18bc03f801b08be0e9c1d494c70bde2adc2d195e48c6f221430e80748c5f0e9c1ca83a90036010c15c86130c5e2adc2798527002e1ec2317c26f0bdd184e15c83ff00be17be1a1801b0086531c2ff844100d6053446695928bcb1164a8686210a6d172650f8a1b143a034c5124547815e2b92290c02105de0bda27cc2f905fa0b7c0f644d7875221ca25cc9f90975012e31e850b00960cd2259c1bb1b4e282a257d14b12ea4242203c2e3061e02bc0978800861f12b4171401b80361182071cbe509ad00c6814915f09f2451200dc46b011a11ac018876501c6006c0cc937501220034203844d0c6e571429b830e880f11ac00d8091001a021c018876526ea066c0c9819903021dec02a80e32b7212cc06881b507ce18dcae285212406101c46a422387ce0e1200dc46b006e022415980310c6e1dcc00d8223011e0074682408f8112200416682f680d70d0c2f28632803700c407186372b8a480c23580370112184c3b680550146006c257859b05be0b8404784e7050e1f7c1bd83a10d8a227428f813702be01aa047c0e3006211ac01b86372b8a480c02a80a30036184c257859b08d600dc047848b87220fea018c46b011a00c2173c3f713f900c623582e70062021c0cd81930332015407183450676571431e82e30166003c14a8021018e06d409a42e785ce00c2203c537089a20c2173c46b012200340cc8181072e486c0c6c97d133a2bd42038c0f202a2704846403188d600dc1d4803081371ee4441830926a500c6235803707420acc14380e306f60224018834506760d1c2f38f2d09ce0b7c17c85fd2b8a5434317818d15de2274214893f210a450c813809b22290636ae292430bfa543426b92050a822fd4a3a80c7124226b4273818d0ece296c55589a106220c242db87bf13d906364d684e70d2a160c44589a1145a122c38586712212439c1738bda806311ac01b82b300620b7c17c82e101c6063428f808e880f452c8a690850592409a135c4a5181e430437590be811f0b84235803706a202cc00783a1050e01545ff9037061e1f7c13580bd100204c4047844d2a8615744c5426b88d600dc1d0903705c20b7c0448287018e12e44bb892d0b7a101a0c6c03705660be41d08395050e018c1bd813706720fec05e80a512420e4440684e7031a1f7c44e806b82d22aac3c489b300d5063609b84d7240a26dc6688167031a1f7445d84e704d628b448e86eb091646ca135c9a1155609ac3c486730dd6) (ReplayFast.packedGroup 6 0xa4402e8e4f01e20cdc49286df184e0aac20c8209246a30845c284c3132903c601a94e12406098c148801b0bfe0ea41cc805d1c9e193c31e83bd01aa135c1c082e3240611a40ba8e7d08322a8c104869f29fd035600d85ff006a0ea41cc816d00ba191c20781bc80bb193c1488459059e4bb45d840539fb244dc24a913c806b006c02e82d308be014c1708035070217fc1cb83f91a5a17745118337077a4be431082cf02da0354313405d80a60b7416980350702006c2ff839707f2288c3ad8337077a4e5c91c816d04fe249491a86270556091402e40d584a217ec3758126814708445eb84b680a7006c2ff80a3007a110401a819b0326014c2e0937528ea193c3b4863d0ea60b8a029c381006a0e5c00d85ff014600f4220807d05a6117c0c0805301aa0b8c46a851d0a6e17942ca8da70551035616f863d0c9e235428e85370e76120c1da83d90969014e1c08351003617fc051803d0882139c01a807d05a6117c029818102da103c16794470a42193c29b811d02ee0cbc3928945188e0b7c01680d503a6129c4c780b51f99038688c916321a645947d086850c160a6c3dd40a3814600d402982d30702006c2ff8677272e4b4423480f105be03840b681750b8209141de95930522531400094fe81e311a4968892505c61f5c31e864f0276170415580f10b8205b4251898f0e1e24e457183110ef10cc65688ad50a6a2b32029c035072e0b4c051826100120e0419880531b520dac30a829106461472198c39728310c7690d861709790b4e1d3803481cf48f460380e6859327e463f923484db3ff424791b680af12d425b80572b0d09ae08b82310a72094612884cf098632ea128ca0f098227a2118c231099e130c653423193f613044f0411794e6256c53b8a290b022a1c38687ec81e340a48b28fa12116434c2fc81851a81024e81f84ef237100d601a801b0702028c1d88117046205b401b8469180e024c19b8925033e04243a884cf252d024e051801b070200d408b83b1046205b401b8469180e024ca3a843f003617fc327863d0e3e05b41de840d07020d44171892506ca0d9c3a98ac701e216ec4b79137091a44f2049c3b1081a0d542ff809306ce1b6c1284231887e17fc327863d0522564c17c923906c60da4108813518a1045e08b803507f20ec401b80a3070238641184251a6a6220c267902922ca458c45e9118846326ec0bac9250556042208bc01b006a0ec4051838102da17fc1fc843f1376045c1a88c63064e328a01ac3950069049e8ae848f1fc9042681491652116458c16490d2806b042401a80a30702006c2ff82b9007a117c03f8127077a193c22c86210c7218f40ba82e106a21b1419a851d0262369ca3a855d0bca57947454175803617fc093864f0c7a042415c845f077a00d414380a309ce0e04171833702ea07d455b86270bf60944135860b04da4484118916a84db00943418685223509ae86d901b0df64182128c6eb224245ac86d82319a06454a0fac5270a521d8c9e941758bca579431341278036042415c807f08be00f401a80a307020fe470c8351024e0b7caf281750bc606cc2ca851c8367031c6d380a1066a4d043d941759c32327c1978c410a3a55b415485950ebe04fe29b8e8a824f38641fc864700fe07d4171824d0a160f3402582d916d204fc1978c41014e14dc5f98e8b036104261ca81088127024c3274109856600d47248468806b028c1c0801b0bfe103c01a826d05720b3c047864f110e05d41bc83310366147201ac01b0bfe0a1c05184e707020dec01a82b9059e511c031845f011e193c6968177023a1c9470c83510a6e0c6c197851d15b6311c2ad859501920b7c41e802d01aa049c9a98883021232bc3e3402d846200b40198fcc8463405c0178fbe81ab074c0a0924d0ff6095c06a90c10be242fa0e9d055202e16148274127a6a6220c18880b512221e3c52640d581aa09647e6802d202d035612b90ab1f9a405c85d8a19218100d600d85ff05ca028c1c08271006a035416f82e100824da4aa182310a6e44048149165211622c48aa40d584de09c405180d5003617fc0e982e281ab0e0400d85ff04de09c420782dd0c7a0b3417a864f0bda0354557403584de09c400d85ff014600d409382e1008208c611895931d0651d406342318f321c4c5da41278146006c2ff812703a717743ad8bb1042e084421f8a8118e1049e20782e30c7a0b3417a864f0bda1e6455740d58e82147203bc1d312f100d613782710566098400d85ff081e0a1c05184e7070210e41bd843f024e0d4418d825101660b7c4d893690a6e00d4ac9864f08b21ea463892390c7203c46d382d304121b742f481770ab6110c03b80d50f2608c42a0831d112e218c25240d5894a2194415835b181630641e98c3080ef14dc03b826b10ca2184433882b10da226c1ae895514be0354532403585be4da4aa18537136202cc1a8831b05ca139c2ff87250946327c340832f044631c40108651119a02f42ad883d04aa0d7c2a0803510ca219c415889b06b61154619435f806a2194415835b12da306212ac83d0a6e01dc3298415198e258c1888ae714da2a0c1af8a7c84a309bc1c08251049a0442093c01b0bfe17743ad8bb118e2084410b8a8082230d442c882e2814709541cb82550222006c2ff8441007a008c008942707020dec051864f0522))))) (q (q (q (ReplayFast.packedGroup 6 0x133c33388ca837f059400380d5037a02a4003805b02ca055c06a834d065206fc054800700b605940ab80d5069a0ca409782cf02c208820abc0d5069a0c94194815b1b820abc0ab81bc855f168427e87010a5a461a0b2c0a901aa016c00382af02ca0b0c186c03706130274451416581aa0d3402d8329025e05942ff804304f1059600382af01aa0d3402d8329025e05940b082cf037f00dc0df42cf8c9a09e66318a9682cb02a406a834d064a001c13c8164855f02a406a834d00b60c94194800702b637040b286470c9a327c40281b38c3611820b2c5a109fa28f4380852d215a0a9451641578c8e19343658c9e80b7001c06a81570366016c0b68037210244c47ce8c0302ca17e40148dc10e4a497427385ad2255016e0d980a901aa001c15785ff26ba0174021834d025e22144668037194631c402d809d17a10abe0d98157000e0abc27380d518060c5451042af800e02a406a8221861a300a0d9c157000e03540ad8dc1036606f60b68c0282af02a406a834d025e001c46e815702b637041be81bd02da2cbc2d087410e76336c1108ad9004201f42354221869a1d3434792d3126202520dec00711ba06ce06a8509081e056c6e08157069a04bc1aa846a834b23dc1e541838d3e16c43af40078152001c06a84591a320d4c1a6812f2a26093417e8161019a09543af82bd05c611d440040cd88b204bc19a80cd057a142c17140cd88b204bc148869f275e069415b4007819a001a0a6c7b926a6060c44140cd8c9a03541a9935d110a191c1a680cd015203541a98dc102b60934273864d26ba23340218725069a04bc14393410e961da40a682e3036606f4af2908122623f5c895802f0b0906f62c88ca283670eec71f8387099a045c2bb900c829b37040ad824d00861a7c9d782df0ebe05340d980a102fe178c620822128c5011602281bc800f193432380d5069a001c44380cd84aa23d2003c00705c602a406a8353055e139ca89834d025e033460182bd10020b34af240cd850e0eec71f8117099a247a003c0a901aa0d4c15781612a260d340978287275e29c4003875f019a09561b682b6819b028416f92e7000e02a43af84e70c8e03541a6934102fe06cc2ac86d30a4e1464226855b0e820c8c29b89b90ca20c4c44e82551a0e0eec1c384130a820332157d51301aa0bf210dc88711e903c6166882e81534b1405480d506a502a610d82af01e20354054803702ca0d3404e8325158e1f445108baf28362b520b2c0d508b20a440df874d0bfe193c47b863d15b2059210dc0f1015200dca6382af01e202a406a8459037f0d3404e81bf064a2b1c3e88a210fbd06fe09788dd066a300c0b681bf059605969d782e281e3035405482af08b20a440b2808900fe26f431984e701aa0d3409782b7034a521c19280f10fa2481489f90832246450460a8683227503c60ec816915561b041888309135a337407841a5866a06fc142416f8f6e0dc20b2c0d50579045e71f80b5070d038e071920504a244e2071c0e304622ad429c811681c7038c89c4147828e23c448e414783b22aac4c582cf02ca03c42c089ec81534aa406a8353055e05bc06a93750ed20674043807d048a063c0ad81471b8200840d283e7043602a45bf8b0c834b167c2df419d834611aca988dc082df09140b787a7084d05be157845901aa091404881a502de068c1ce888f0e9a067449682d111664c12157c79925861e649ba82ae86ab01f40c7821b15f60082066cc431922321c63680cd13b50abe70c83550c8e193406a82af01aa0d4c6e08c03104e25821aac6470c9a03541578e1911ba09e63268647110e55fc1a995c3137a1ebc64f803f019e19a413c942c855f1e641a9834d025e0abc17ec353137a00ec15e42af903a2ed4103876b11ea4d020d7d30f0346021c0d7401981aa55ac00c406180c22e6c2998a4280c314c41d9401980ea006406a839300361e6c4a085e307be17fc1318350803301d41a8873b01aa0e4c1d0879b0812006c2ff84270412018400e8019065e369c195890d15b6033a030c647003617fc06a879b084e081c4ea8209040a0e8c1d08037055e11042c4807506a21cec17e94b305a20cb40108c9f08ae1f1403042fd81aa109c10383a3074200dc03a835107261024125833506aa19ac17e8dcf01b20bda1aac5e307460e8401b839304fe2b4a17ec773006e0bd44928bd0855f03541d1879b0c8e006c2ff843f084e081c4ea88fe80eb006c2ff8dc702be03541f580748537160440d40e188a6149a03ac01b0bfe371c27380d5298e38a40218409055e0b7c34f80c7034e027c1d083a307260ce42f7803705f601d4327847d124a11a429b808501c101d6a638e290bfe191c44288cd0f3601d4213829b040e14dc4ea82fd013644e217ec09b09c90abe00d85ff1b8e0354a638e29008610241d083a3029e2b0401b863d0c9e2214466879b055e0fbc2138d150e22082416486370a6e11a406c8f8d05fa0212169c97f0d3626020ecc1d914b627341e88980859f133c2618cbd16360f5c6354015802a010c3aa41d3a07e3ebc0c281d28553415437590528537113c25a4263866a005425541d3a1563ebc8df870b21d106f641e93530f72195c4ef8b5c82eb3a0c91c8797018d049e34f82230b3903c6188960081ab035401a84d707320ea41c0801b0bfe480ca708263077a) (ReplayFast.packedGroup 6 0x1ed42d0801504da1f4a132c05b0a55067e15c8d151a360bc49a5846881430c8c32286490622099419c82ad05be0e749d7869f0142027c9b583ad07621c64206819f071623e444187b906021d621d6c2df013e10249f78393040e0bec49288a32626332c642439d807e0ce4a45872d017a29fa156c26506460c4415683b124a62364441815f06ed0e2e92988a2855b0e4c9f78209040e08143d293f105c6191432489d501eb23fc4518883124a486c23592d90a261ed42a980f506ca095454e8b3515f903d651b80f50e1109961888265076226ec14fd25315a509961c983230c924fbc3d28645040e275418888a32832249207ac29f055a03d47e7401586a2156c28e82650e0215545ff8691002a11021c3c62511910e0628e88fe85af0e045bb8ba9151e0b5c9e44381909e1de21bec30b06022c445ec43778e321c3a068c36d01a10dd6296857c815b15542e98551015a503c242437185b22da40538c8086df28044f28a0d01a6271a1b5c7b50ab10da650289db1426272c06989e886cf2e845bd8baf170e034c5b64365966e2cfc2bb8cf486c71294399886711c10c5618a913c846b08d424f435f860a0f0448840d799b208d406b435d8aee2ea207bd4ad060a12fa054cae9015203da18ac3151f610c9679b82f104c200243d188ef05821bdc92988c086470c44000431581ea3ff2188c3110627192432289e286231c0c0a280d486071b44aaa841b003a28e217ec2f30fdd0bde3248645192e1bfa174c9db1396284c4d5897f0e1a10ba173c58b120d0b3e2a783b080ef295c03b81fa858f17fc6e08441010e068a0e4d59303920ba2100cb6504010b0e64b8704855f113c56e415782ae14a214dc5f5176d0a3623482c908b90a26288935084f30aec296853d107509de3de800b00dd058e3058e8481d71ebc075816284e70a2449141bb8d3e06ea12ac5770535015e30b8056847b0e642ea40e18dae0382110c395106907ce202879c83c709a48dd41df931a264c29e895083bb2e842b18ba6837b188425b832f13f106de0ab931282f7221c0bd417f9f1a1cc42b88ae882cb500c1814157841e085c4b840fd829e05841719517015e18cc40082b501e209cc1db84da81cf45840e8913880ef01dc16340a981fa03ec7bf40758f6e0dd2003c00702fe381a022cfe912ea3f12003c8370f56381a000c0070002006c06a807507460e841c985ff008a0b7c1a892a91d5600dc95f87630ec20a4422c805d28de09fc19a892502622f42022c00100ea001c06a823d07260b9c95f84588003001cb02800700024b1c0ab804511ba02a416f80c506a6057c0a58dc10e5a07ac17b816d210244948968943181d02a600092c702ae011446e800706a602a43a687eb08b21e64a8f40a985c64b1c11f82cb25ca05b40b2404582ae00049638007008a0b7c0628353069a00dc0af814b1b821cb40f5832505ee0a5c3b7816d0fbe22144344045800e000411f8353069a0574171863d0152164c02281f2815300040038eeb02ae0d4c1718d15080637040ae823f16a20a4405480e7059a06f454b40e79dd634549638b0c8153039c171834d06520c941b6864106de2a5c0544157800e000411f8353029606fc0db929905c611640ab82d10e9906de171863d069a10341929487019e2da4053825501a104962f186d52aa9005e5bf8c6324710006003835302be06dc1a6800106a6001c0a5815d024a178c1948c1d037e0b8c00b82cd01e2200415a41bf8e5a02f41fd82b4802f033c00b8285056d04961a6814b193e346415e82b704ea09c4092804b05c505ee3db88f482b30eec2668e3e8003001c40f8459000e0d4c0a5815d1a320004171817b059a0b2c010874d02b209dc0dec773191505ee003835302be05ec0dbc037013a2c1a0bdc17b000e0d4c22c8d1900020b8c1a6815f1b82052c15e8157056e012c053836d03be01e2000c15f1b82052c0ae81e3017a077410680210002119a0bdc4591a320d341a9800702be37040a5863b02f60b8ca8a80af064a055c46e81bc82f748440a5815d0e5a078c05e9289056e10d4010817b1601050654a88df0066534c3fe87d50282048408f917a80cf08e40334165a98e300a0abc8010579053635992ea82274c540db406787164c5404385d680b71d8c4204059814e0b8a00cc46108d6015498d4007803211640038059003601d41c985ff06a2193c31c863d1582369c34f80410d8a0cd202cc05b00b2001c42b80190842108c10387630ec2019c171863d0c9e17fc066c03708d502a63a680cf02260dda033c35308b21a7c16f882d007e1b141bb874c8033001c00c880280b701640038857006e02a402d801b00320e4c2ff805c80b7500c42b8423274a0d4c1a6876508b204bc3a6809d152e05845834059800e0e8400384230ec60d4c9d283ad05fa05841a680cd00b210841039487064a0a443b2877f041202a402d82e30c7a545432785ff246a019a02dc29100b617fc490806680b70ddc13084e70522193c02d82bd0d82516444e845f0a4e053202dc2bd08fa019c22f805a80cf14aca8e405b8a4e026a022c32706520b3a014c0292ba9001e06a800706a500a637786f523e5001e00380a901aa0d34097805b06520c940b28157037e17fc021925304f205b401b9123210244c4022912b1f3a228c9a988830e561a0c014828d00ce)) (q (ReplayFast.packedGroup 6 0xd3435080591e6e2b6202cc04d0646014415b826100120d4c00a807f01120d3435088910c8a19241788f3700d201642e287a30582081c10d86f680d30adc3228649037e057c1718dc10a860b3405780a70c36392468d88172a3901661a6835300fe0224350812f012209344878059049a098400480490b3a146422f81bd0a4e01a4171818306da1d7a034c26100120b3417e80ab01a202da02cc0910112243c0dd80fc80a300540268089012201fc1918649074201a419c80e900b2102c028880d05962004319812d02960f241268761255603aa074c339011f31ec477405980d20ce402680150112024403f832300b22af40da815f100237041c885471e6e15642cb810280b301a419c804d07420054159808900fe0c8c143808f00b102deab68371052a0b8a02cc05908be0bc479b80a18d2618fa02cc0a10a3213a402c40a18b3a0f9c79b8558811f06ec2034069809a0054044807f06460d44034850b01e101a602683a1002a0acc0488323050e0c4403487a30b8a23bc9c692ab05e2081c190852b0212023c89f86b7219a058c841408f83b2130c1584069802a0884026835107420acc19182870c9202dc330808f250613e4197806901423214131845108be1e8205bc015009a0d441d082b30112024403f8323050e192418880b701d2117c22082f11e6e149c28e858b0c7e156c2f1832f100202f40f888830f720c641af810881d30c8c00a804d050e01fc04483a104420d4405b82b301221924188851f01d22e2405e8801065e321462688c911fd03a603f859701d202cc05e800f10020cbc0988c8517c21572074c2e3019e545400e846e816f192408880a18a3e2ffc2d080598e020dd2026c01506460c4401b9519010e01f4026834d06a604bc350815b00b21ddc60d86e280b3021c0c7805906a9013600a803700fa021c0cd819903260d4402685df06562d9c171404d802a088401b819906a2066c1bd807d010e0c8c3ba95190302018c322864906220134207866118e204cc0b9811d065e032407480a1038e02dc27c85e90166156c49e84410256139c0aa877f0202057425f811b28e61adc18580d381a614d41b740d3938a27dc4ff80d313c104060ae84bf023651cc0c8830b046652dc080419187c614d493b415d91aa06441b382a902ba129c8604191a91205741b48a4d061632320aec2a90dd6266c85f40a1806e1914324840f02e6064c0cc819b0eea1d4c17182f302ba2ffc28f852d04e60252026c221006e06641a8819b0eea0604a6e80a1262a0084197804d02bb117c178863e809b06345ff851f0099028601b87750c920284088c4411e6e14742ce83e70ab206ec1ec82e281eb00dc03e808701e33cdc36240c783124daa050cbff0a3e0134380852d0b4244f204fc477009901461e2880d03290056191801500a20af447784690cc20ffa028c323002a183402889ef06a5014619180150f464e34a8c92c506220ec402882e30d3e494c035c8ef118211a2028c649258a54641d885c5040e1e8c477812b08d22ab42504015802a0af400a8353069a04bc1918649062201441968c85189a027404f82df007e005c1c3806b1145027e17182cb070e01ac184405186a60144035c15b00d501461a9813711220274028815f00d737042354051907a2b1c3e8891515aa15e45bd8b6d0f0e1f9a00ac323062200542058051074e0e5c05082df0e3636d4642933300d6065c01f819102a61d4a035d397013e1a7c03582fb124902860288397074e0054191831105c60b44050833902b6054c0fb8dc10b310286171835125a24e5c19683c30fae32149999419124a01ac050844f06d5028696c836a80d7167428e809480a300541918051057201ac16f871b0b463212035c051002a1b3c0784051802a0c8c3228649062201440358339007e0e7440680c680d70c8c00a805105be1c6c6428db5062213d41d893ef27e2081c2ce93130701014600a832306220b8c1688051067201aca45815d183a2af41d88021190a09ec5a2406b802a0144191831100d61b3c239829e80d70b8c1d893ef040a081c1048813190a4c4c07a4051802a0b8c19186490d9e102c322831106a213d419683c3076231343d283bf19b62b4a00ac3230c920c440288775074e0e5c00a806b032e00fc0ad819102a611042d087530cf6245c770856d12f501ae16f86450c920d449688677272e05cc035809f84722b22035cda70d3e0cd417d85e3124a025428e851f0b3a069c1c2401580a20e5c1d382e3002a056c0a985a11b82118c90d806900f1005619187750c8a192418892d10cee4e5c3eb801502e601ac2d0852f0a760c52035c32306a214742ce941905c601a49258559019e1d843b6801d0495014619180a105720e5402882df00d600fc39680c7013e4dac078c3ff08d101ae19182b900d6281c06280bd06a20984004851d03ce078426d802108d20cbc30d8c8480d70d4419186491b4e0cd423585e3284e01040d381270a39014605083a106461914324831105c60144078824d00d61c642d08dc11172234a078c339057205740af8abd088203c4559406b85720984004839500d60ffc1b8805b0a4d014617180a1064619143248311022201440f6819f05ce099447f411181420e5417183a106460ae43248311049a1c6423582f108d20ddc1ff8883022214ac226843f041e) (q (ReplayFast.packedGroup 6 0x26401c80bd018a079c235806310020c9c09986dd019213cc2268537123a00c42db8d07082607e40c383bb1c7e2a243c48a4c80730b8c00a80010bfa5434ac982910046369c34f8127012a022415a4019800200e4916815b003100e600080150bfa1abc148883f05c6193c31c950d2b26008c01c8511087e01549b094750b7e16f401b8da70d3e081c3b1852b0519015600085fd0d5e0054148883f05c6008c35d95932a1a193c31c8039087e14440ba89d30696015440f806702da00dc3538469013a28242b0916080ab0a4441f82e30c9e18e4a868da70d3e20b402882c90d8a05f429b8335012645846088243013500e61a582e308d6118401b803900aa019c3628da705920cd451c91832a39021655b80850851025610a824b03924f5414240858d4e0aea026c81f08421674102894a8047005400d80010046509c2f3402380020cec1a3801500360ef42fe84e70a2210fc35d86af0522564c327883f24860b8c0ba8023050e0e9c1d0873528c61884026947503ea2adc57080598992038a026c64f13a617940a095e504aa4582011c015003610fc00083470bfa1abc148883f0a22564c17181750d76139c19d83bd004600dc9c8845f26c2215c2f2816d15c1008e27380d908d2249401192c526c216fc2de83b1040e138a011ca09010a237c0738140802b013400a80230c8a00042fe82bd056e01fc04482610882002437486c31c4e1a2c1a58461064a0164056810300d302442454059802a008c2d08cf9029601a40f2820c809b00540118645000217f437486c31776389c344804908d600dc03e95190fe64b4c141804b82fa0252024cdc1069500560118001002a191437485110c1a10fc91684e7112217f43578c85189a03840248287111e0af415b834b00c601fc22f826104e209d479b8ce70012012c2d880ad0efe0b8c36280b30ebe49f419a81c709b204740268e3f077605643dc8cd9019652bc52682d50299013618c90a123420a6c81a404980021abc64286030bfa313401180150c8a1ba4288860d087e48b444880490346019c22f807d05e23cdc0568051009a016416f84b30d8a02da02cc34b00a20b8c68a81bd00b230fc05bc0930cb244f48b680af8dea05a202cc07703f6046c32c844a809b46a4896919f214610c481c4049800200543578c8501c2008c32286e90a2218341864015802a008c00082b70d5e06cc642401580461914374800108d600dc03e80872a32060427388910d5e056c642806705e23cdc230861b089e003423c801500920b7c6d3834b01ea0cd2024c44b03f6013200ac59d002a0122026d129225e448c81191251fae046ca39861f0cf1008e0008347009a0ea4057804d050e191433780010bfa0cec36183a707421a24345854300b2183405b8441284e117c0118b8907fe0b94473837703b231f412b87f910320c5c89e913909363f6205bc60d050e11ac03f8089015a02dc5c48697036a02f409a8800816f014447f86111a0a15f4406827880b3000405786450bfa02dc3d185c5271a4aac102859f002a016205bc0af000201341d385fd0a861b0c34586450b42165c61488c5002900c6018889c815f01341bd8645000217f419d83a9074e0e843578c85189a23bc1788f3719ce02bc15c88c90c7e018c22f80550112110c22780150a361dfc2ad80490b3a13e449383190f72220c06b80aa815f0acc2d140ab8f72032c4888aeb060a036a053c3051221013600083470099014e58f835d15ad0136000833b009a00dc043807d0336064c02981b5262a04d40104053809a00dc04395190302088400084d7067619142fe8f3700a62eec22085a10a864be4056800d00a245b47c9908f223a40ac4d190d680a73cdc02680370326066c03e80870eea5464110800109ae0cec32285fd0d5e04ac3b4875305c60bbc01088db006e01f40438021023a0b8c16c8483002a11441b080510126139c0294093958e046c8dd405381262f0c029409383b205a441d84cd23de42f4828900d0c3e34f2026c001067619142fe804d0f464b14a8c88ef05e204ac32f86610d5e1aa400a83b1012608fc7498c1d262a044c05380c51269024e79b87a3012607dcaf483c88127546496283b111de197433087a30256024c2cf860c814f301c391950b08c9024e1c2820f038212843ca80ce809b000419d85fd009a024c60e89270255024e026948b000219142fe8f37012611ac22094270022004c5c480cf02a2253446c4093838e000419d864509ce1aec3578469190a113c30d8015124a046c2358289120e0b7c0a0405997760e12026c001067601340fb880d0b3a381c0288f37078e0f2447382df040a084405493ef1a3601640538411131a046c04940a788e20bfc51b405980021aec3578469190a186c2298925131d014612a8b35167215a4598404d809a0bc40288397075601649699419154d016679b8645000217f4357846925a24e5c2358c85243604ec1578289124a005408d8559158e46ec12a833080a301340288059124a2b1c23581df284e1c3a02cc46924360e6446c405180021aec3578c8508d2186c2298ad2809b000419d86450bfa4fbc0a2839307461e9410293cb0256197c330865d0d5e00543e183850b4224942b7811b2376458413482df02fd00569448af680030c4400a864b000100561918015009a01fc044805106a6) (ReplayFast.packedGroup 6 0xbdc00c834f2a32068c02380c7010e01f4178818129ba4b4c4c7804908be110431f851d065e1674010804b0bc6088c23d811a80972354014871c8093147c3834047818e54641a781a3010e01f4178818102fa2b14603827d0cfe1184793832718ca1dfc1028209097202c4236804700920df43608364809310e402486c128e62352024c30b060203dc11a8bd8808f011cae982e8808f1b0417f80288033004417b800107d60b8401b809d00320cf41788f37002a1a4c00140198022000401b809d05ee0f841f5864b05c20d3c18d82f11e6e005400188ef05820ca45d988dd003203bc3a3896b1332261c4cb87371309005601b873101de0e2c46e4011800200541fb8010802b192c023401180020d1400a8001068a012400082dd002219141898f372a320f841a1839700aa066c02c804b05ca1984941936b26d24ad498882110aae0144256811b28e612fc069830b22da1bac8b7404b80b2004402a808700020e5c1a180490c92060428e8441009501660088055010e01f40c9819b00020cdc1cb834305ba54642ce83e7026a0164562952f1472267a02cc01100020cdc1a18f3705e2060402c8461001a063202cc45f01410156008839700020d0c02482e10c9219141898f3705e2546423492d1272e486c492805500b202a42aa805080b304ec4c7405580020b749b5833707c2004418995190c8a19241bd83cf0ab604ec3498331131e3214157890102360b5a025d4dd013e0632024c3eb0001005600a8000808f0fcc3a280d4802b0fac06a4011800200441f5834501a900460088001068a0c4a009c98911ae2662008c00107ee0044306800107ee0044325803705c2004c48a8b1f01521cc2009c00111e600dc16e892508d2494c4814011819a17fc322800111e6221c325801308821684008800311de178c3308281006e0fac49b806a8027000447980cd24a614442ff803705ba0cdc63d88ef08d2240c56940038f46339a000c001002a004c0338001002a004c2fe86470e721cf40018049008e012c550864b274a1d0c39f86ad0e9e511c56d8c47256a14dc108850905be183c03b40498d4a325c0ff4047806e005400180010c96011c2a7803700020054001804700264e9446e840f0e7a191c3a185fd0e7e1ab43a784a3288e311c95a82df092211046728048808f000c207801500021aac234401380260e9c00080150e72192c00180131542060400d922d0e8617f419d86bf0e7e1d3ca138441288e0c3c27c803d0a6e1544492856f008d004e00a80010c96006c001805d0e72191c43a864b00361cf42fe80130216221c457833b009a0b3c17a8b21084d004e39c864710ea1cf41d8873f0e9e20ca001c0150c8e00042fe800312a6000400a80550006012c033801280971cf439c86470bfa2ac4402868d13ad004e02a801500021ab464f933300261cf439c8cdb00062a84025401380021afc00a400380aa0eac00a80550002192c00d922d0bfa0cec35f86ad284e1104009803d019e4b4400140558002005432385fd00b2254c02c801500020154033c73f056d015600a8059274a000439e87390c8e192c2fe816d019a48b402a803711ba336c26340598002005435a80150002192c00d805900bb17f435f873f0882022415c4059802a192c00d80010c8e17f402c8055910e17f435f873f1f6e015202cc64b003617f41d8833b0d7e1e2c02ad42715da110201cc6d100e9008e13882b6803300dc46e9081219644bc7ce80ef17f5005600c8015000217f422c82911e5a20fc026803905c6008c03491fc8047006400085fd002a1164148883f009a00e4171803f0c9e0d049218f2d028a564c011830300ba05b413f805502a601640c78c1b158e39e202cc6df052e2b1c899913f210626bc86640558002005401180191e5a05142fe8459052220fc02680392b260b8c01f8341060601740b6950d07221f2c4c5404da84e0b8a01cc019002a000479681450bfa193c31c8459052220fc01182e3069602cc007803923fa025c15b807f01121b14230804d066a39245488b48809b12a41b6823d017a1d7a01cc015000217f4327863900323cb422c8291107e0b8c059800f004600e45d8821104120624216846a80730b8c059834b028a00e474e806700fa021c9c88da70d8a0e7c19a4039806e027401b816d0d4e29145178a3512a2143c520401980021abc27380150bfa0a44ac9950d0c9e20fc00c8287007248b428a834102c2057c0a7888b248628e41648537258a051a01cc019111e00042fe86af002a0a4441f82e30c9e18e4a8695930d76008c01c8511087e05d402692c528ea16fc2de8da70d3e081c3b182c90d8a14ac02c8ab722c644e40579128809b00042fe86af002a0a4441f82e300721444ac9843f02ea193c4e980230696006444786392a1a1aec02680bd057a01fc40082b7064e0a12026cda70d3e014416486c50a6e0cd48b09253013500e600085fd0d5e0054148883f05c600e4a3a869f1b4e008c1a580190c9e18e4a86804d01120b24362833524a65472026c0010bfa1abc00a8291107e0b8c01c94750d3e369c96280b3001e008c1a58019111e0a1c32795930d76118c15a80950ec60134a4393d70f222d22026c4e7050a1c7c92980848073146c00085fd0d5e0054148883f05c602cc00780230696006444782870d76139c2ad804d0f52)))) (q (q (ReplayFast.packedGroup 6 0x13b41c285bf0022156c118853914e6256c2e48c5519fa2a1a011d1a300020fac006828705ba441c85091990bf209643fa880904a60b940149204802b001c006950f002a001c001800d050e000417086c10e5e125c1f583e107ee011c02585070045012e54284af09324214501802f0d8d011e45f889c802b0034a89800107d6001c001800d05c2011c00a87c1003a0116a439253156d0056023800300020fac003800d008a0054a43801d104d011600083eb000e000c006828705c2011400e94870dde4812022c04501f61bcc33886eb141d011e0068287008e475c21584eb23d9011e00083f707c20fac0038003001a0b8416e83cf008e00549b494870272045c2819000808f00041fb83eb001a0a1c1708d07123e1bbc08b9487240900d622c950d0c41008e01189911425008e01184cf19222cec62e87870d71008e4b38a0f05a6272c66886fc803b07e42678e3e802b26b434d9204800f000c003800080230984004843f08fe05dc0e2862e800f0fac1a280348007003400082dd07ee012c15e809101120bc479b80030cc24dac0118a390422085c64294d5029e23a2001c00d00023cdc178804b056e0af4044809100fe0fdc1f083eb0c8a192414382e1079e001c220801111de1e8c00186510cbe0c84ac3832918c223a440b8207069e170c34a855b0062305c54f8015098600747cb80470466015465f8839189101561c6878d0dca29bc50f88a51531011e6378b0318da30dc53e870d0f02089421b401d950a02d458940158a1a3e5c00a8e45003a0e345098839139500764b4883912ad00564ed89bf13ba25cc3c0807a8023003402582bd0c92001c04882b70c8a150c724881711fd001e006804b057a01fc15b800711de000c2e280112b0d001e273800d00023cdc178804b057a0224048807f056e0fdc1f586450c920a1c17082dd049a011c00a865f25561f340038c6500c2007402884b908be27b43dc8883099a029c53d400784c200247248057014615540034015808e0034000804b057a022415b86450c920b8416e805d001a000402582b70c8a28ac02382bd01220fac1fb824d1e6e0bc41308009011201fc03183e105c20b741e78285002a2f5c2938054802b22040db80510632005408b900c808f0034000804b057a02441f583f7049a20f479b82f1056e0984044807f00c60f84322864905c20b741e7855b16120f9c02c92ab0efe1f340308e4900ae118460f92d908da10e406480670f72220c02384cd1222105c18287570d824f2467a4047808e44a2033c3bb02b208d471f406198ca11ec0bd40599456118460f8527298e156402c834e80bb086c13a817b041e321493c848080b30984004814901a201560a48485003a06c2025c001001a0b7419b834505e23cdc025928304e20152025c001068a0cdc324808f001a000439a82b901120bc41a28337074e0fdc322864905c2012c2a185a1088223fc229844d00f2321446184808097003400087350572018c79b82f1068a0cdc1d3834307ee0f841f583cf009601563498c84802b220c3dc80cb00a20c64055884f0029012e27382f10cba232430e87b91106518c22780cb0632148c44e855b008f0c1400ac83d11ca244400a870d0f0a259457c401591ca4e3c488401380c20e3a008c20718c1003600083f900aa00540238001002600dc7b982ab0022371402582c70019015600880470002004c01b922f25aa53c403e801505ba05f410f879f00920a4429b936927210126024829d035501268b1908b054a44a2023c001002600dc02393750ec60914793876507ee0fac00a801105c20b7422c829125f205f417c8049069210cc0d7404780020fdc1f58013006e005400882dd079e1164025817d055600342ff845f058e311c273816d008e0cfc570400d88c20034145889d069222fa025c015052211640008013006e01f400882dd10160a049b4818909ee48e4ad5951c809305b43608baf132e2eac56a88b7169d011e0b681db0d821b32009c01300220672009c00107ee0044000809d002a0b8416e83cf07f20fac1f080470d2a0cfc1a4846908d6110c4a483bd0092004c07c837305f24ab41c1845b02da1e0c3538663146a28cc50a8a2f14620dfc7228f0b035a1c3432b80cb03e633042268b96809303bc0244013877a004400082e105ba0f3c7968013087e05bc46e404992d626644c3898904521c34199404780020f841f583f9002a004417083cf0e060274009858d0712011c26786c112ba3f7a009c0ef12d626644c38989045216043868012808f288448986f50dde062c7dd401580020fdc00a401986022f7200ac6450c961924008800105ba0fac1f08019067e0d2400a951915623cdc0d1807d010e031ca6e817d008e1abc2d082c70a86174c00680511f260802023c01102fa0bc4642863f089e117c006811b051500560008019067e0fac00882e1006e02741788f37008e005400182c10d5e049446e80ef0dcd011e3548c58803300041f083eb0c8a192c324801100325464023833d02b62ac46e085a108d624f42a1817d001a2cbc10040478032546400882f700020f841f586450c96192417082dd069e0bc40d1807d010e031c023804902e22014793832718ca27246038205041202c425c846d023600a45c38ad5174e2d3c2b38bae8093000416e82e10022192432583eb07c2) (q (ReplayFast.packedGroup 6 0x3e01a8e75009e3a6c1a2804f1d36003c6f5806d1d3217d40178dab006a39d419d8e73023e39e403c853f176e34f40e8807280f339e40278e9b001e37ac0178dab006a39d419d8e7300663a6412e87fd0faa17d408f8fab00f202ac039ce95039635ba036c02f00e5013e74c8deb005e36ac2fc803300120a3c12e807b1d2100be027802f1d35013e01a807e805f37ac0278e99005e35ba01ace9906f6003c00482610432102c105821308120a640368e73013602bc19f82b71cf20d6456386b5034200d2057c06d1ce6026c6d58e9100120a643058e9b0dda1a0c27d80248137013c19e809b000501b61bd94f1016202bc004831b05320dec13082b7006a0d240a9806c816300242438e9a815f00241ab8dab06f608643b4820b081a1ddc38281a10dea061c534402f80121bac01740ab815636aa007c0b1001e02cc05740b1809e02be2e88002815b07347ef40ab839a39e2054c0290035029e06183f70f9d028e01985af29ea09dc3fe407b8ff6229c3fe80330d0603fc03d409f804e027a043c08711a1005e3248016814349bc20f409f81322aea04dc2e30133023455c4097802e193a048c08d022a192c048801a812b012c0014093811a507a048c2df07f2013400186bf004101de143803680b3063c027c2e100b2013c01480b3024601da027c04f0482024c048876926e9024e0a9804f809e024c10e820b008d024e047804f005201643b8840b0ed2103c204816d006e3a6c04881eb03d23a5473c874b09fe19ec0af8b64812300a42078409009e05b43bd93af124204fa047c76913d5013e04780290ef608743b4820b081e1024049808d0122117c9238a790976579402740938fe2000a047c05929c101fe1a38e7480b30164001406d8012102c20684091ce639e41ab8b5316a90166047824100fe00d435d83470eee2d041a48c1b01da0024205840901862b1c02c922d1bf601b469b407f8692023c1208347183603b420584091d72030c563922d0d7e016403f408f868e002413082b680b3043c086867514ea0162044c5e10bb2000c013864e810f037402340858abe15a45d4407f801237d4699806d80da097a010c2e1004221ac03f88cd110a02341209553002a0b7c9be8e0908d20ec460384a115160de2010c24100ae023415e807f05be030405d805d0c9a191c116886b1c32507caa994b3010a0d4c010865b0e9902164668241004e555c6b48b4310a6212463088dd233d01fe042807f0b12023408a8d69057a0362042c08d002a021a03fc741010a022432686470586023403f4089810a021e326864728f21d041208a6b0b0e0ec2042c08d002a1a6203fc1790e921d0403f873b0b1e0904323864d0b0e23740428293114502164ea8219077d01fe1238424805f00bc4d3407da802239a03dc68315e1019600580651f5501e628081d1027901de00d834c80eb03b4001406b822a000a034c03700cf090400140618e1a0f540ea405d817e0ff40004059856e00da02bc287006e027202ac055089a1f34a0284ba80ab11343b2867c809709049e080370229011e1208037023100e61a192c500710116022878f28fd01165d28789174d00e600380450072053c6349270808b0e941208b068073009c021801a806b102420688dc805b160c31685c30ed6515a014c0270005008e11381d6802b045400a803f004e02ec00d82b91b8200860a7800d08d10076124939e802b005415c87350572045401380dd04de314c1978c67002f17fc00d4015a7720d42008c1dd15a9003602f8020800f066401b400380020fe4006800105c20b7400186df000e004415e946100fe022438192d5245e224c0a1906b077a220400a92390412224c2ff922d0bca00b40f7805122c242f48f7895f23c90056000800d000e0044a308003245e050c1de8703057a0224449807f20d60adc04885ff05c20a442f282850736208452986b0800f0034001800105ba001c2fe801500360a44ac982bd0112118400b8b49152228e200bc007000600542fe800d0002006c15b82bd0112543414882e105ba269419f8038802b000c32286e9002300341d48002800f000c003801b0e05001e1898003801a000c0088017002200041fb83e107d60034003801d28c2000c1de80150bfa0b8416e83cf08b23cb401a8289087e055c13586b0803b004400080150bfa000c170950d0b35005600680150022000c00bc88f1e5900560088001067e0d241f5800d000e0054a308003077a0b8416e845905223cb421f8157156e17f420e85f7002d005600a80110bfa001c001950d00020fac00682e104ce0074a4380b9156d005600083f707d600442fe80070006003414382e11e5a54342738267123e011408b401180020b840068287000e0054a3080110046000c2ff80350d820942011d08b1fbe459489491510bf200bc377825b0fee22ac46391628023001c00a8011001a223c163401180020fac0068007002a5184001801100460074a438821156d008e0088003002a17fc006800728c200d421c802900020fdc1f083eb000e000c00683cf158648143098717290e1604386811703f21e0c1b14011800600542ff8001001a001ca3083eb077a008c2f2801103ea2ada008c003002a17fc000800d000e518401a83bd004609442f29593052211641fb83e107d60b741e7948709ee311c09c82110412) (ReplayFast.packedGroup 6 0x51e4120837b0062237201dc03515aa00ec5c8857316da06b43258bab0456115444b87e1007e25744828d811486216c5bd403f80762e441208cde80772db42da864b175600fc5bd947909a2265c01a8ad5020e15dc5a78721112a200c446839300762e849ce854d08da2e1c18e9446807f00d456a81ad0b6a192c0228bab07a2132c2bb8b6b109e04dc1bd83f909a500ee38a858907dd00d601a8079132d00d601d8b7b007e01745d78043169e00d4661404380762dec11b803f00522eac02e84b1175d00fe01480390077000c40f83f10482030c033403997562dec510830704822d3c01b8f64806b0f3c5f580351e260cac0728a930c31004e5d78ad5007e00ec5d58b7b011a004c183928b169d004e120803b17562ebc5bd8ad507ae08a40098581007100fe2e78baa80272dec00981fd132d004e5bd83d71dda211445a88fb109a13045d08b870b060154009403b97562b545bd8baf174e3c2c4cb824107ae08a4265880719c601845d088dd03862db201cc5b9270100be1a9802f137900ce046807a80630fe4ae1957f0db2327a00dd4c7003500be01d803f00d500963688c8a801f01f4005c047004e33ea003c2eb001500160079163000e45940029029211617d4017802509ce457c090833b009253d2007c00f000a40a40c08185010d00960039165005e0cec012803108be45440029029211600cc8b1912900921bd49fc4031a2c63e840029029030a28ec017908b0bea001c8b280250c020cfc90091391fbe01bc6b881cd00c900be0029029223200c401784ef22bd00c688c8031000e4594a73802480630014814908b023e003c01284e722be00bc22f803722a206046b58d571b4900be8459163000a40a47d08a3b1519003e8b18025000a40a4143802f21a6422c15c803308be4544018911904ba152c3fa87ad24da14e40074031800e4594475802f80620a1c8b1800722ca009430080052052422c01985f5005e3e8401c8185227209743fe87bd195601c40329201015900be002902900660a1c8b1802508be0acc01791290dea538a01cc00722ca0d1415e4031806200148148fa1030a457c09084e7050e458ca7d908a80630014814802522be0484273828722c6117c01c908b056617d401891288073001c8b2915f22a2149400290290242139c8b190d315c233fc42f87ad10fe22a427085cb0dc20cec8944031830e53d2012c0050061001e0029029211600cc0039129030e17e43778024800f00e40038fa08073001401c86950566042201cd08b0bf200148148033000e3e8401b916303021bac012c5cd22bd001e00290292116458c0c2850700b100168b180050dea1bac894834722c9001602194c722c2001c01c908b22c617d4744922d22ca457c0028683181200947d0845f005d00163fd87f7114e22ac34e862b0c521ca43938004808700e48a2908b12ea001e1438a3b000e012201cc039228a13ac8af403989ce010ca63916109fe21dc8b240058c0a181c002401b8006009c04c808d00961164148801b245a17fc1de809701860b8400a86310b66013c47d8639283e02141e5846900fe00e456388532375023e1e78d9681170234235402d8b0600b2043c0371f4101be019844900dd021601e8051008e08ec043403d810a00f45d1408382d62ea42bd8b8c80ff0a1c6038a4680fb000c013808d26e6504412487630eca11a423583bd1caa2d0c2f0808d022a2a6c02080bb1a0a117203dd27908d611a421e88ce80ef17642ed880e80d30a243a1845880b702649be40598be20a9c051403d8aea2e7a00cc71d06160062002c0050fc500ae00287e88017080c002cbcb00160014282802b17a500160028b99181a002c22f809a8017020c047808317a62f2c005803d177201dc244403d801600f4120805880570c7c60b400b80f6002c6a484eb1a420b14428887b00fe0d04697400b8be616a42d2802b001610ec42a88890a8a062c26a807b068e37da005c4eb177100165dc800500b6139c27780690015016e02d887d10ba22b45e94069800a023a02dc00510f201fc02d808300f6145c1a08ea480b701ec0058341245a3a92005c03d00f618d46de40058b56169c2d484eb00b6137c26e80050015016e2d585a910fa21fc42e8855088a111c2e389468017002c2e58811088d00b6016876300b500f65e3803d00f617f4034874309262f04014950c80d300f421c807c80b71d84034403d811e303404180af01562f1c5e681cf0b56169c01e805b01162c5a02dcbc7179a073c2d385a900aa022c594403d839e01ec30085ab0b4e16a42d28b1916622cac24a844d178218ec02d9431144e11fc01e818517cd02ae03d80ab010502be03d8083171202ae449803d01372f9c6898bb8811f01ec9168c0c80ff1a1c094824e80f701ec04a407d978e2f3424e8c0c80f7305c0018bd317962eb417082df0182030c120802905421af43fa887b00f6013400d89bc80f7139c6cc8bb880f3090401b877c80e70264412400980121aaa036c0090df101a65f7852a80cf00dc01c87ce809f318c9be4047924a0a1c034403585960f14108807c805f458c3049150801f14c46f24009808e019c007800904c2103c204808f006a00a415c808d17ea00bcaf240478012098415b8035843a082c0238002805f0864207840911320ebc527400f801237ac007828f1d31))) (q (ReplayFast.packedGroup 5 0x26412081a5012a030c02b8ac70e060a8c3e880048023009c2ff83bd0c61003e04693b9048201740068095004200ba006c08d08d202a4048801b011a003400a8091002e009cac9805b180e02a41de8b43001e0034046802727720d4405380150122005cac9805b180e1164148864f03a624cca0f9425158e4adc94283930ec61e42006c08d013200343a280a9009a0024234400d8bfa023400682b9013e1cd2006c027015200340348347011a029c1de833b068a17f40468099004e01f423480110d5e193cac9863113a6016c028807f10a6078a008c0271e590036044806c800300041208011010600f40068ba9148a150462b80051d4203843b0807719350036008803d010600042ad857503720fb40468027174a090451f81b916ee0034117803310a62e0c32a8a671eca2422008c55b11f5003611d808e8003004c00080530ab6003456b856900222b3a006c013000216042b5800d1745004e000856d159616045c9400d8002014c2ad800d00234d8450a906b0a92004c008400d80021604029855b26c21524006855b148a41ac009c539000900061fc80130ab6212400080932491004e3cc80f280232b340168ace801b2e8c0168b9c800f023415e846b08d2045402080bb0022017c30d800d000e205422e4011822a010404e824118220094645876326e6228a003c08d0482037c706846908d6017c02080071eca48f49b480a50c860b6ca30921b0bd617b4300843d005d001e0468469125e301a002c007174e4aa40148bab16f600141838b4f144200e40398012800b00140038ba700522eac26784c1132e2e1c046801c800f00645d584cb006a2b540038baf002201845b64019806a2b540088b6d035a001c5d783d50f0a009c00f89968023000c0088019000e00d40138013006e008c06492708047001c01a802700260f7412384270ec22ebc56a822b175632d400880191142290c1ed8b5f005606a404c87b280332d3c0038baf006a2b541208997020e032c5d586c907ea0062008c007006a500c009802700ea265a003c03515aa16d43258bab008a00ec1f48007132e1344018803f16f6010c44f8e9f059606a4102820f1742004441188ed112e226c1bd87e10f920f9446e81050046018c97a40438c96001c5d58997006a2b7c56a403f800e265c01d864b175600d456a940315bd00c60b28a20800f00ec3258bab28f22dec003830709462d3a003d47916f6192c01a8ad5045616d401d80310142210c94a817927522d3c01f817927522d3c423882b109600c4a3c8b7b0802090452183e9057e52cc99583e503520c6c5af835b02ce001a01fc17904820bb40408b868063) (q (ReplayFast.packedGroup 1 0x13404a941f08d21444061800911f6001c15e80570522116490d8001034a004400587fe800b0234a0f800d011a009c04593b914c6003c15e85ff0522) (ReplayFast.packedGroup 0 0x1808b004e00142fe800d011a026412093b914c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38715 : (runProg 6 (evenMask 217) (s38715,get4 s38715 0) p38715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h44 h81 h82 h86 h88 h90 h100 h102 h104 h105 h108 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z6994 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),Z4894,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5506,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6195 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z178,Z3704,(R (R Z7203 u82 82) u88 88),Z178⟩,⟨(R Z966 u81 81),Z5006,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1918 u102 102),Z5741,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R Z6366 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z374,Z4020,(R (R Z7404 u88 88) u104 104),Z374⟩,⟨Z1188,Z5136,Z1188,Z1188⟩,⟨(R u44 Z2149 44),Z5891,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3120 u108 108),Z6554,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z565,Z4767,Z7634,Z565⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨(R u38 Z2368 38),Z6068,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3265 63),(R Z6731 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3557,(R Z7075 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z757 79),Z4914,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),Z5626,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2665,(R Z6220 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R (R Z7231 u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z983,Z5039,Z983,Z983⟩,⟨(R u38 Z1946 38),Z5822,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2989 u26 26),Z6402,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4212,(R Z7500 u88 88),(R u1 Z415 1)⟩,⟨(R Z1259 u26 26),Z5173,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2187 u105 105),(R Z5963 u82 82),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨(R u127 Z3166 127),(R Z6580 u105 105),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4805,(R (R Z7670 u104 104) u116 116),(R Z614 u108 108)⟩,⟨(R u90 Z1431 90),Z5305,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2400 u102 102),(R Z6104 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3297 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7127,(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z4934,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1763 u102 102),Z5660,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2739 113),Z6252,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3832,(R (R Z7277 u82 82) u104 104),(R u86 Z285 86)⟩,⟨Z1037,Z5056,Z1037,Z1037⟩,⟨(R u38 Z2033 38),Z5838,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3011 90),Z6460,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4540,(R Z7521 u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),Z5209,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2261 44),Z5998,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u118 Z3217 118),(R Z6619 u116 116),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4841,(R (R Z7720 u105 105) u116 116),(R u79 Z659 79)⟩,⟨Z1490,Z5442,Z1490,Z1490⟩,⟨(R Z2503 u108 108),Z6134,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3370,(R Z6901 u82 82),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z139,Z3671,(R (R Z7174 u82 82) u88 88),Z139⟩,⟨Z917,Z4984,Z917,Z917⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5707,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2841 127),Z6291,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3877,Z7333,(R u79 Z340 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5095,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2107,Z5857,Z2107,Z2107⟩,⟨Z3073,Z6518,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z505 90),Z4746,(R (R Z7548 u88 88) u104 104),(R u90 Z505 90)⟩,⟨Z1366,Z5246,Z1366,Z1366⟩,⟨Z2351,Z6032,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R (R Z6663 u105 105) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,Z4877,Z7765,Z706⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5481,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2530 113),Z6167,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z6955 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7009 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),Z4898,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5591,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6200 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3729,(R (R Z7207 u82 82) u88 88),(R u100 Z183 100)⟩,⟨Z971,Z5010,Z971,Z971⟩,⟨Z1923,Z5746,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z378,Z4044,Z7434,Z378⟩,⟨Z1192,Z5143,Z1192,Z1192⟩,⟨Z2153,Z5915,Z2153,Z2153⟩,⟨(R u63 Z3126 63),(R Z6559 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z582,Z4773,(R Z7640 u116 116),Z582⟩,⟨Z1411,Z5291,Z1411,Z1411⟩,⟨Z2380,(R Z6079 u105 105),Z2380,Z2380⟩,⟨(R u63 Z3269 63),(R Z6752 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7088 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4918,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),Z5637,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),(R Z6230 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7240 u82 82),(R u65 Z233 65)⟩,⟨Z987,Z5043,Z987,Z987⟩,⟨Z1978,Z5826,Z1978,Z1978⟩,⟨(R u90 Z2995 90),Z6414,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4340,(R (R Z7505 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),Z5178,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2237 u105 105) u108 108),Z5970,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3189,(R Z6591 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z618,Z4810,(R Z7682 u116 116),Z618⟩,⟨(R u90 Z1435 90),Z5309,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3316,Z6818,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7134 u116 116),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4954,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1788 u36 36),Z5685,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6262,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z300,Z3848,(R Z7307 u88 88),Z300⟩,⟨(R Z1048 u22 22),Z5062,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,Z5842,Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z489,Z4636,(R Z7527 u88 88),Z489⟩,⟨(R u90 Z1333 90),Z5216,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,(R Z6007 u105 105),Z2295,Z2295⟩,⟨(R u118 Z3223 118),(R (R Z6631 u104 104) u105 105),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z677,Z4846,(R Z7741 u104 104),Z677⟩,⟨Z1496,Z5448,Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6140,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R Z6907 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z162,Z3677,(R Z7180 u82 82),Z162⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5728,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2850 127),Z6316,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R Z7346 u104 104),(R u79 Z346 79)⟩,⟨Z1132,Z5099,Z1132,Z1132⟩,⟨(R u44 Z2137 44),Z5861,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3083 44),Z6531,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4750,(R (R (R Z7554 u88 88) u105 105) u116 116),(R u15 Z519 15)⟩,⟨Z1375,Z5254,Z1375,Z1375⟩,⟨(R u38 Z2356 38),Z6038,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),(R Z6672 u105 105),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,Z4881,(R (R Z7819 u104 104) u105 105),Z714⟩,⟨(R u86 Z1535 86),Z5485,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2535 113),(R Z6174 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z6972,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7031 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4902,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3739,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u100 Z187 100)⟩,⟨Z975,Z5031,Z975,Z975⟩,⟨(R u38 Z1929 38),Z5750,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),(R (R Z6378 u88 88) u105 105),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4080,(R Z7470 u104 104),(R Z400 u88 88)⟩,⟨Z1202,Z5147,Z1202,Z1202⟩,⟨Z2179,(R Z5943 u116 116),Z2179,Z2179⟩,⟨(R u127 Z3151 127),Z6568,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z594,Z4779,(R Z7646 u105 105),Z594⟩,⟨(R Z1415 u26 26),Z5296,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2387,(R Z6090 u116 116),Z2387,Z2387⟩,⟨(R u63 Z3273 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R Z7100 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4924,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5649,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),Z6236,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z244,Z3799,(R Z7249 u82 82),Z244⟩,⟨Z992,Z5047,Z992,Z992⟩,⟨Z2016,Z5830,Z2016,Z2016⟩,⟨Z3002,Z6435,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R Z7511 u88 88),(R u65 Z446 65)⟩,⟨Z1277,Z5183,Z1277,Z1277⟩,⟨(R u44 Z2245 44),Z5980,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3200,Z6600,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4827,(R Z7694 u116 116),(R u15 Z634 15)⟩,⟨Z1445,Z5431,Z1445,Z1445⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6122,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6835,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7154 u104 104),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4960,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),Z5693,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R Z6270 u105 105),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R Z7312 u88 88),(R u15 Z315 15)⟩,⟨(R u86 Z1057 86),Z5069,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2050,Z5848,Z2050,Z2050⟩,⟨(R u127 Z3051 127),(R Z6484 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z496,Z4734,(R (R Z7532 u88 88) u104 104),Z496⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5221,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2342 u105 105),(R Z6018 u116 116),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u63 Z3234 63),(R (R Z6642 u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,Z4852,(R (R Z7748 u104 104) u105 105),Z690⟩,⟨Z1503,Z5453,Z1503,Z1503⟩,⟨(R u49 Z2516 49),(R Z6147 u105 105),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3413,(R Z6918 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3684,(R (R Z7185 u82 82) u116 116),(R Z166 u36 36)⟩,⟨Z950,Z4995,Z950,Z950⟩,⟨(R u38 Z1874 38),Z5732,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2878,Z6347,Z2878,Z2878⟩⟩,⟨⟨Z359,Z3976,(R Z7363 u104 104),Z359⟩,⟨Z1155,Z5120,Z1155,Z1155⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨(R u44 Z3088 44),Z6539,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4756,(R (R Z7565 u88 88) u116 116),(R u79 Z544 79)⟩,⟨Z1388,Z5260,Z1388,Z1388⟩,⟨Z2360,(R Z6048 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z6700,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4886,(R Z7829 u104 104),Z720⟩,⟨(R u86 Z1540 86),Z5492,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z6978,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R (R Z7050 u82 82) u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4908,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1628,Z5604,Z1628,Z1628⟩,⟨(R u113 Z2635 113),(R (R Z6211 u82 82) u105 105),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R Z7227 u82 82),(R u1 Z201 1)⟩,⟨Z979,Z5035,Z979,Z979⟩,⟨(R u38 Z1937 38),Z5818,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2976,(R (R Z6390 u88 88) u116 116),Z2976,Z2976⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4113,(R (R Z7494 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1208 u22 22),Z5168,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R Z2183 u105 105) u108 108),Z5958,(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,⟨(R u127 Z3162 127),(R Z6575 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z605,Z4783,(R Z7660 u104 104),Z605⟩,⟨(R u90 Z1424 90),Z5300,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2396 u102 102),Z6099,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3293 127),Z6775,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z7114,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z4930,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6244,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z275,Z3827,(R (R Z7269 u82 82) u116 116),Z275⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5052,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3006 90),Z6450,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z472,Z4524,(R (R Z7515 u88 88) u104 104),Z472⟩,⟨(R u90 Z1317 90),Z5189,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2252 44),Z5990,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u118 Z3208 118),(R Z6608 u105 105),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4835,(R (R Z7712 u104 104) u105 105),(R u79 Z648 79)⟩,⟨Z1456,Z5437,Z1456,Z1456⟩,⟨Z2478,Z6128,Z2478,Z2478⟩,⟨Z3352,(R Z6878 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7160 u105 105) u116 116),(R u65 Z127 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4964,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1808,Z5703,Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z6282 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R (R Z7317 u88 88) u116 116),(R u79 Z328 79)⟩,⟨(R Z1075 u81 81),Z5089,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2095,Z5853,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z6496,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z500,Z4740,(R Z7542 u88 88),Z500⟩,⟨Z1345,Z5240,Z1345,Z1345⟩,⟨(R Z2347 u105 105),Z6027,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u63 Z3239 63),(R Z6652 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,Z4856,(R Z7755 u105 105),Z694⟩,⟨(R (R Z1525 u22 22) u26 26),Z5460,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6158 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R Z6948 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3691,(R (R Z7195 u82 82) u104 104),(R u100 Z174 100)⟩,⟨Z961,Z5000,Z961,Z961⟩,⟨Z1911,Z5737,Z1911,Z1911⟩,⟨(R Z2883 u54 54),(R Z6358 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z367,Z4001,(R (R Z7385 u105 105) u116 116),Z367⟩,⟨(R Z1177 u88 88),Z5127,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z5879,Z2145,Z2145⟩,⟨Z3101,(R Z6544 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4762,(R Z7594 u116 116),(R u79 Z555 79)⟩,⟨Z1393,Z5265,Z1393,Z1393⟩,⟨Z2364,Z6059,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z6717 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4890,(R (R Z7841 u105 105) u116 116),(R u15 Z728 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5499,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2550 49),(R Z6188 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,Z6984,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z6995 u105 105),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4895,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5507,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6196 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z179,Z3706,(R (R Z7204 u82 82) u88 88),Z179⟩,⟨(R Z967 u81 81),Z5007,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1919 u102 102),Z5742,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6368 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,Z4024,Z7423,Z375⟩,⟨Z1189,Z5140,Z1189,Z1189⟩,⟨(R u44 Z2150 44),Z5903,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6555,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z579,Z4769,Z7635,Z579⟩,⟨Z1402,Z5288,Z1402,Z1402⟩,⟨Z2375,Z6070,Z2375,Z2375⟩,⟨(R u63 Z3266 63),(R Z6734 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R Z7083 u88 88),Z35⟩,⟨Z758,Z4915,Z758,Z758⟩,⟨(R Z1654 u88 88),Z5628,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2668 u36 36),(R (R Z6222 u82 82) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z7234 u82 82),(R u65 Z226 65)⟩,⟨Z984,Z5040,Z984,Z984⟩,⟨(R (R u38 Z1948 38) u54 54),Z5823,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R Z2990 u26 26),Z6410,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),Z4240,(R Z7501 u88 88),(R u1 Z420 1)⟩,⟨(R Z1260 u26 26),Z5174,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2188 u108 108),(R Z5964 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3175,Z6586,Z3175,Z3175⟩⟩,⟨⟨(R Z615 u108 108),Z4806,(R Z7672 u104 104),(R Z615 u108 108)⟩,⟨(R u90 Z1432 90),Z5306,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R Z6802 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7130 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z790 79),Z4935,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3842,(R (R (R Z7280 u82 82) u105 105) u116 116),(R u86 Z287 86)⟩,⟨(R Z1044 u22 22),Z5058,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2034 38),Z5839,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3012,(R Z6466 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z485 u26 26),Z4544,(R Z7523 u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1326 90),Z5210,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6000,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u118 Z3220 118),(R Z6620 u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4842,(R Z7727 u116 116),(R u79 Z660 79)⟩,⟨Z1491,Z5443,Z1491,Z1491⟩,⟨(R Z2504 u104 104),Z6136,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3378,(R (R Z6903 u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7176 u82 82),Z141⟩,⟨Z922,Z4986,Z922,Z922⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5725,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R Z7336 u104 104),(R u79 Z341 79)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5096,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2108,Z5858,Z2108,Z2108⟩,⟨(R u44 Z3079 44),Z6519,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z507,Z4747,(R (R (R Z7549 u88 88) u104 104) u116 116),Z507⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨Z2352,(R Z6034 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R (R Z6664 u105 105) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4878,(R Z7767 u116 116),Z708⟩,⟨(R u90 Z1532 90),Z5482,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R (R Z6956 u88 88) u116 116),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,Z7012,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4899,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5594,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6202 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z184,Z3732,(R (R (R Z7208 u82 82) u88 88) u104 104),Z184⟩,⟨Z972,Z5011,Z972,Z972⟩,⟨(R u38 Z1925 38),Z5747,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2943 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z379,Z4048,(R Z7437 u104 104),Z379⟩,⟨Z1199,Z5144,Z1199,Z1199⟩,⟨Z2154,Z5919,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R Z6560 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4776,Z7642,(R u44 Z585 44)⟩,⟨Z1412,Z5292,Z1412,Z1412⟩,⟨Z2381,(R Z6080 u105 105),Z2381,Z2381⟩,⟨(R u63 Z3270 63),(R Z6753 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7091 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4919,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6231 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R (R Z7241 u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z988,Z5044,Z988,Z988⟩,⟨Z2001,Z5827,Z2001,Z2001⟩,⟨Z2997,Z6416,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R (R Z7506 u88 88) u105 105),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),Z5179,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z5974 u88 88),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨Z3196,(R Z6592 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z619 15),Z4811,Z7689,(R u15 Z619 15)⟩,⟨(R u90 Z1436 90),Z5310,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z6822 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7136,(R u1 Z102 1)⟩,⟨(R u79 Z794 79),Z4955,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),Z5686,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6264,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R Z7308 u88 88),(R u15 Z308 15)⟩,⟨(R u86 Z1051 86),Z5066,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2044 38),Z5843,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3045 127),Z6479,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4657,(R (R Z7528 u88 88) u116 116),(R u90 Z491 90)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5218,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2300,(R Z6008 u105 105),Z2300,Z2300⟩,⟨Z3226,(R (R Z6632 u104 104) u105 105),Z3226,Z3226⟩⟩,⟨⟨Z683,Z4847,(R Z7742 u105 105),Z683⟩,⟨Z1497,Z5450,Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6143 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R Z6909 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3679,(R (R Z7181 u82 82) u104 104),(R Z163 u36 36)⟩,⟨Z941,Z4990,Z941,Z941⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5729,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),Z6318,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3882,(R Z7350 u116 116),Z349⟩,⟨Z1141,Z5100,Z1141,Z1141⟩,⟨(R u44 Z2138 44),Z5862,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3085 44),Z6534,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4751,(R (R Z7556 u88 88) u105 105),(R u15 Z531 15)⟩,⟨Z1376,Z5255,Z1376,Z1376⟩,⟨(R u38 Z2357 38),Z6040,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R Z6690 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,Z4882,(R (R (R Z7820 u104 104) u105 105) u116 116),Z715⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5486,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2537 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z6974,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R Z7037 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4903,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1617,Z5601,Z1617,Z1617⟩,⟨(R u113 Z2632 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z188,Z3756,(R (R Z7214 u82 82) u88 88),Z188⟩,⟨Z976,Z5032,Z976,Z976⟩,⟨(R u38 Z1931 38),Z5751,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2961 u105 105),(R (R Z6380 u88 88) u105 105),(R Z2961 u105 105),(R Z2961 u105 105)⟩⟩,⟨⟨(R Z401 u104 104),Z4096,(R Z7490 u88 88),(R Z401 u104 104)⟩,⟨(R Z1203 u22 22),Z5165,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2180,Z5951,Z2180,Z2180⟩,⟨(R u127 Z3152 127),Z6570,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z599,Z4780,Z7648,Z599⟩,⟨(R u90 Z1421 90),Z5297,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2390,(R Z6091 u116 116),Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R Z6765 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7108,(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4925,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5650,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2718 49),(R Z6238 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z247,Z3800,(R (R Z7250 u82 82) u104 104),Z247⟩,⟨Z1004,Z5049,Z1004,Z1004⟩,⟨Z2022,Z5831,Z2022,Z2022⟩,⟨Z3003,(R Z6438 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z449 65),Z4469,(R Z7512 u88 88),(R u65 Z449 65)⟩,⟨Z1280,Z5185,Z1280,Z1280⟩,⟨(R u44 Z2246 44),Z5982,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3201 u54 54),(R Z6603 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),Z4830,Z7696,(R u79 Z645 79)⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6124,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z6836 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7155 u104 104) u116 116),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4961,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),Z5694,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2808 63),(R Z6272 u105 105),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3864,(R (R Z7313 u88 88) u104 104),(R u15 Z317 15)⟩,⟨(R u86 Z1058 86),Z5070,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2055 u36 36),Z5849,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3056 127),Z6490,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4736,(R Z7538 u88 88),(R u90 Z497 90)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5235,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2343 u105 105),(R Z6019 u116 116),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u63 Z3235 63),(R (R Z6643 u104 104) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4853,(R Z7750 u104 104),Z691⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨(R u49 Z2517 49),(R Z6148 u105 105),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3417,(R Z6929 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3686,(R Z7187 u82 82),(R Z167 u36 36)⟩,⟨Z951,Z4996,Z951,Z951⟩,⟨(R u38 Z1875 38),Z5734,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2880 u54 54),(R Z6350 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z363,Z3980,(R Z7374 u116 116),Z363⟩,⟨Z1167,Z5123,Z1167,Z1167⟩,⟨Z2142,Z5869,Z2142,Z2142⟩,⟨Z3089,Z6540,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z545 79),Z4757,Z7568,(R u79 Z545 79)⟩,⟨Z1389,Z5261,Z1389,Z1389⟩,⟨Z2361,Z6050,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z6706 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4887,(R (R Z7831 u104 104) u116 116),Z721⟩,⟨(R u86 Z1541 86),Z5495,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2544 49),(R Z6184 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z6979 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R Z7054 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z753 79),Z4909,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,Z5605,Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R (R Z6212 u82 82) u105 105),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R Z7228 u82 82),(R u1 Z213 1)⟩,⟨Z980,Z5036,Z980,Z980⟩,⟨(R u38 Z1939 38),Z5819,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2977,(R Z6398 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4116,(R (R Z7495 u88 88) u105 105),(R (R Z405 u88 88) u104 104)⟩,⟨Z1235,Z5169,Z1235,Z1235⟩,⟨(R (R Z2184 u105 105) u108 108),Z5959,(R (R Z2184 u105 105) u108 108),(R (R Z2184 u105 105) u108 108)⟩,⟨(R u127 Z3163 127),(R Z6576 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z608,Z4800,Z7663,Z608⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨Z2397,Z6100,Z2397,Z2397⟩,⟨(R u127 Z3294 127),(R Z6776 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z7117,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4931,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),Z5657,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6246,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3829,(R (R (R Z7272 u82 82) u104 104) u105 105),(R u86 Z276 86)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5053,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2028 u104 104),Z5835,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3007 90),Z6454,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4527,(R (R Z7516 u88 88) u105 105),(R Z480 u26 26)⟩,⟨(R u90 Z1318 90),Z5190,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2254 44),Z5992,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u118 Z3211 118),Z6615,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4836,(R Z7714 u104 104),(R u79 Z656 79)⟩,⟨Z1464,Z5439,Z1464,Z1464⟩,⟨Z2496,Z6130,Z2496,Z2496⟩,⟨Z3355,(R Z6882 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R Z7162 u105 105),(R u65 Z128 65)⟩,⟨(R Z887 u22 22),Z4965,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1809,Z5704,Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R Z6283 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R Z7319 u88 88),(R u79 Z331 79)⟩,⟨(R u86 Z1110 86),Z5090,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2096,Z5854,Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z6498,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4743,(R (R Z7543 u88 88) u116 116),(R u90 Z501 90)⟩,⟨Z1362,Z5243,Z1362,Z1362⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨(R u63 Z3242 63),(R Z6659 u105 105),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,Z4857,(R (R Z7756 u105 105) u116 116),Z695⟩,⟨(R u90 Z1527 90),Z5461,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),(R Z6159 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R Z6949 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z175,Z3697,(R (R Z7199 u82 82) u116 116),Z175⟩,⟨Z963,Z5001,Z963,Z963⟩,⟨Z1912,Z5738,Z1912,Z1912⟩,⟨Z2884,(R Z6362 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z369,Z4003,(R Z7392 u116 116),Z369⟩,⟨(R Z1179 u88 88),Z5131,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z5883,Z2146,Z2146⟩,⟨Z3110,(R Z6546 u105 105),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),Z4764,(R (R Z7612 u104 104) u105 105),(R u79 Z556 79)⟩,⟨Z1394,Z5266,Z1394,Z1394⟩,⟨(R u38 Z2365 38),Z6062,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3261 127),Z6719,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4891,(R Z7850 u116 116),(R u15 Z730 15)⟩,⟨(R u90 Z1545 90),Z5503,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2551 49),(R Z6190 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z6985 u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z6997,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4896,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5508,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6198 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3725,(R (R Z7205 u82 82) u88 88),(R u100 Z180 100)⟩,⟨(R Z969 u81 81),Z5008,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1920 u102 102),Z5743,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6370 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z376,Z4036,Z7424,Z376⟩,⟨Z1190,Z5141,Z1190,Z1190⟩,⟨(R u44 Z2151 44),Z5907,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6556,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z580 44),Z4771,(R Z7636 u104 104),(R u44 Z580 44)⟩,⟨Z1403,Z5289,Z1403,Z1403⟩,⟨Z2377,(R Z6075 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R Z6748 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R Z7084 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4916,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1655,Z5635,Z1655,Z1655⟩,⟨Z2669,(R (R Z6223 u82 82) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R (R Z7235 u82 82) u116 116),(R u65 Z227 65)⟩,⟨Z985,Z5041,Z985,Z985⟩,⟨(R (R u38 Z1950 38) u54 54),Z5824,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2992,Z6411,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z421 1),Z4248,(R Z7502 u88 88),(R u1 Z421 1)⟩,⟨(R u90 Z1262 90),Z5175,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2191 44),Z5966,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3177,Z6588,Z3177,Z3177⟩⟩,⟨⟨(R Z616 u108 108),Z4807,(R (R Z7675 u105 105) u116 116),(R Z616 u108 108)⟩,⟨(R u90 Z1433 90),Z5307,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7131 u105 105),Z88⟩,⟨(R u79 Z791 79),Z4936,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1786 u36 36),Z5662,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6256,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3843,(R (R Z7287 u82 82) u116 116),(R u86 Z290 86)⟩,⟨(R Z1045 u22 22),Z5060,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2038,Z5840,Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z6468 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z4548,(R (R Z7524 u88 88) u104 104),Z486⟩,⟨(R u90 Z1327 90),Z5211,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6003 u104 104),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u118 Z3221 118),Z6627,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z669,Z4843,Z7729,Z669⟩,⟨Z1494,Z5446,Z1494,Z1494⟩,⟨(R (R Z2505 u104 104) u108 108),Z6138,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3392,(R Z6905 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3674,(R Z7177 u82 82),Z146⟩,⟨Z934,Z4987,Z934,Z934⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5726,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6310,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R Z7340 u116 116),(R u79 Z343 79)⟩,⟨Z1129,Z5097,Z1129,Z1129⟩,⟨Z2109,Z5859,Z2109,Z2109⟩,⟨Z3080,(R Z6522 u116 116),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4748,(R (R Z7551 u88 88) u104 104),Z512⟩,⟨Z1370,Z5251,Z1370,Z1370⟩,⟨(R u38 Z2353 38),(R Z6035 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3250 127),(R Z6670 u105 105),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4879,(R Z7778 u104 104),Z710⟩,⟨(R u90 Z1533 90),Z5483,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2532 113),(R Z6170 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z6958 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R Z7018 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4900,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5595,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),(R Z6203 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3733,(R (R (R Z7209 u82 82) u88 88) u105 105),(R u100 Z185 100)⟩,⟨Z973,Z5029,Z973,Z973⟩,⟨(R u38 Z1926 38),Z5748,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2947 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z380,Z4056,(R Z7446 u104 104),Z380⟩,⟨Z1200,Z5145,Z1200,Z1200⟩,⟨Z2155,(R Z5931 u105 105),Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z6566,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4777,Z7644,Z586⟩,⟨Z1413,Z5294,Z1413,Z1413⟩,⟨Z2384,Z6086,Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R (R Z7092 u88 88) u116 116),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4920,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5639,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6232 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R Z7244 u82 82),(R u65 Z238 65)⟩,⟨Z989,Z5045,Z989,Z989⟩,⟨Z2002,Z5828,Z2002,Z2002⟩,⟨(R u90 Z2998 90),Z6418,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R Z7508 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),Z5180,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),Z5978,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3198 u54 54),Z6598,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4812,(R Z7690 u104 104),(R u15 Z621 15)⟩,⟨Z1437,Z5311,Z1437,Z1437⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6116 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z6826 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7145 u104 104),(R u1 Z104 1)⟩,⟨Z810,Z4958,Z810,Z810⟩,⟨(R u100 Z1796 100),Z5690,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6266 u104 104),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R Z7309 u88 88),(R u15 Z309 15)⟩,⟨(R u86 Z1052 86),Z5067,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2045 38),Z5845,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3049 127),(R Z6482 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z492,Z4680,(R Z7530 u88 88),Z492⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5219,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2319,Z6014,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z6639 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,Z4848,Z7744,Z688⟩,⟨Z1499,Z5451,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6144 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R (R Z6910 u82 82) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3680,(R (R Z7182 u82 82) u105 105),(R Z164 u36 36)⟩,⟨Z948,Z4991,Z948,Z948⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2855,(R Z6324 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z353,Z3885,(R Z7355 u104 104),Z353⟩,⟨Z1153,Z5101,Z1153,Z1153⟩,⟨(R u44 Z2139 44),Z5864,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3086,Z6536,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z539 79),Z4753,(R (R Z7561 u88 88) u116 116),(R u79 Z539 79)⟩,⟨Z1381,Z5256,Z1381,Z1381⟩,⟨Z2358,Z6042,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6692 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,Z4883,(R (R Z7822 u104 104) u105 105),Z718⟩,⟨(R u90 Z1538 90),Z5487,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6179 u82 82) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3463,(R Z6975 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R (R Z7039 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4904,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1621,Z5602,Z1621,Z1621⟩,⟨(R u113 Z2633 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3758,(R (R Z7220 u82 82) u104 104),Z194⟩,⟨Z977,Z5033,Z977,Z977⟩,⟨(R u38 Z1933 38),Z5752,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2965,(R Z6386 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4105,(R Z7491 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1204 u22 22),Z5166,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2181,Z5954,Z2181,Z2181⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z602,Z4781,(R Z7649 u116 116),Z602⟩,⟨(R u90 Z1422 90),Z5298,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2393,(R Z6092 u116 116),Z2393,Z2393⟩,⟨(R u127 Z3291 127),Z6767,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7111 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4926,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5651,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6240 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3823,(R (R Z7254 u82 82) u116 116),(R u38 Z262 38)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5050,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3004 90),(R Z6440 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z455 u105 105),Z4471,(R Z7513 u88 88),(R Z455 u105 105)⟩,⟨(R Z1287 u81 81),Z5186,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2248 44),Z5984,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3202 u54 54),(R Z6604 u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),Z4831,(R Z7705 u104 104),(R u79 Z646 79)⟩,⟨Z1452,Z5435,Z1452,Z1452⟩,⟨Z2454,Z6126,Z2454,Z2454⟩,⟨Z3326,(R Z6865 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7157 u104 104),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4962,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z5699,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),Z6278,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,(R (R Z7314 u88 88) u105 105),(R u15 Z318 15)⟩,⟨Z1063,Z5071,Z1063,Z1063⟩,⟨Z2084,Z5850,Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z6494,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z498,Z4738,(R (R Z7539 u88 88) u104 104),Z498⟩,⟨Z1341,Z5236,Z1341,Z1341⟩,⟨(R Z2344 u105 105),(R Z6020 u116 116),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u63 Z3236 63),(R (R Z6644 u104 104) u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z692,Z4854,(R (R Z7751 u104 104) u116 116),Z692⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6155,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z6946 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z172,Z3688,(R (R Z7188 u82 82) u88 88),Z172⟩,⟨Z952,Z4998,Z952,Z952⟩,⟨Z1885,Z5735,Z1885,Z1885⟩,⟨(R Z2881 u54 54),(R Z6354 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z365,Z3992,(R Z7379 u104 104),Z365⟩,⟨Z1168,Z5124,Z1168,Z1168⟩,⟨Z2143,Z5871,Z2143,Z2143⟩,⟨(R u44 Z3091 44),(R Z6542 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4760,(R Z7571 u104 104),(R u79 Z550 79)⟩,⟨Z1390,Z5262,Z1390,Z1390⟩,⟨(R u38 Z2362 38),Z6054,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3258 127),(R Z6707 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,Z4888,(R (R Z7837 u105 105) u116 116),Z722⟩,⟨Z1542,Z5496,Z1542,Z1542⟩,⟨(R u49 Z2545 49),(R Z6186 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z6981,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7061 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),Z4910,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1630,Z5606,Z1630,Z1630⟩,⟨(R Z2645 u116 116),(R Z6218 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z218,Z3762,(R Z7229 u82 82),Z218⟩,⟨Z981,Z5037,Z981,Z981⟩,⟨(R u38 Z1942 38),Z5820,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2986,(R Z6399 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z406,Z4132,(R Z7497 u88 88),Z406⟩,⟨Z1248,Z5170,Z1248,Z1248⟩,⟨(R (R Z2185 u105 105) u108 108),Z5960,(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,⟨(R u127 Z3164 127),(R Z6578 u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z612,Z4801,(R (R Z7667 u104 104) u105 105),Z612⟩,⟨Z1428,Z5302,Z1428,Z1428⟩,⟨(R Z2398 u102 102),(R Z6102 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3295 127),(R Z6794 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7118,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z4932,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1752 100),Z5658,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6248,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3830,(R (R Z7274 u82 82) u104 104),(R u86 Z281 86)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5054,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2029,Z5836,Z2029,Z2029⟩,⟨Z3008,Z6455,Z3008,Z3008⟩⟩,⟨⟨(R Z482 u26 26),Z4532,(R Z7518 u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1320 90),Z5191,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2255 44),Z5994,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u118 Z3214 118),Z6616,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4837,(R (R Z7715 u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1470,Z5440,Z1470,Z1470⟩,⟨(R (R Z2501 u104 104) u108 108),Z6131,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3357,(R Z6887 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7169,(R u65 Z129 65)⟩,⟨(R Z888 u26 26),Z4980,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1817,Z5705,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z6284 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R Z7329 u116 116),(R u79 Z334 79)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5091,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2104,Z5855,Z2104,Z2104⟩,⟨Z3068,Z6500,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z502 90),Z4744,(R Z7545 u88 88),(R u90 Z502 90)⟩,⟨Z1363,Z5244,Z1363,Z1363⟩,⟨Z2349,Z6030,Z2349,Z2349⟩,⟨(R u63 Z3244 63),(R Z6660 u105 105),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z702,Z4858,(R Z7758 u105 105),Z702⟩,⟨(R u86 Z1528 86),Z5462,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R Z6160 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R Z6951 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3699,(R Z7201 u82 82),(R u100 Z176 100)⟩,⟨(R Z964 u81 81),Z5004,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1913,Z5739,Z1913,Z1913⟩,⟨(R Z2885 u54 54),(R Z6363 u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z372,Z4004,(R Z7396 u116 116),Z372⟩,⟨(R Z1180 u88 88),Z5134,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),(R Z5886 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6547 u105 105),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4765,(R Z7614 u104 104),(R u79 Z557 79)⟩,⟨Z1399,Z5267,Z1399,Z1399⟩,⟨(R u38 Z2366 38),Z6064,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3263 127),Z6720,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4892,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),Z5504,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6192 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R Z6998 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4897,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5587,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6199 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3726,(R (R Z7206 u82 82) u88 88),(R u100 Z182 100)⟩,⟨Z970,Z5009,Z970,Z970⟩,⟨(R Z1922 u102 102),Z5745,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6372 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z377,Z4040,(R Z7427 u104 104),Z377⟩,⟨Z1191,Z5142,Z1191,Z1191⟩,⟨(R u44 Z2152 44),Z5911,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6558 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z581 44),Z4772,Z7639,(R u44 Z581 44)⟩,⟨Z1404,Z5290,Z1404,Z1404⟩,⟨Z2378,(R Z6076 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3268 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R Z7085 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4917,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),Z5636,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),(R (R Z6224 u82 82) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7237 u82 82),(R u65 Z232 65)⟩,⟨Z986,Z5042,Z986,Z986⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨Z2994,Z6412,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z424 1),Z4328,(R Z7504 u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1264 90),Z5177,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2236 u105 105) u108 108),Z5968,(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨Z3183,(R Z6590 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R Z617 u108 108),Z4809,(R Z7677 u105 105),(R Z617 u108 108)⟩,⟨(R u90 Z1434 90),Z5308,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6110,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6805 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7133,(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4953,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),Z5683,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6260,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3847,(R (R Z7291 u82 82) u116 116),(R Z295 u102 102)⟩,⟨(R Z1046 u22 22),Z5061,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z5841,Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R Z6472 u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4551,(R (R Z7525 u88 88) u105 105),(R u90 Z488 90)⟩,⟨(R u90 Z1330 90),Z5215,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6004 u104 104),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3222,Z6628,Z3222,Z3222⟩⟩,⟨⟨Z671,Z4845,(R Z7731 u116 116),Z671⟩,⟨Z1495,Z5447,Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6139,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R Z6906 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3675,(R Z7178 u82 82),Z158⟩,⟨Z935,Z4988,Z935,Z935⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5727,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),Z6314,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,Z7343,(R u79 Z344 79)⟩,⟨Z1130,Z5098,Z1130,Z1130⟩,⟨Z2136,Z5860,Z2136,Z2136⟩,⟨Z3082,(R Z6524 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z518 15),Z4749,(R (R Z7553 u88 88) u105 105),(R u15 Z518 15)⟩,⟨Z1371,Z5252,Z1371,Z1371⟩,⟨Z2354,(R Z6036 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z6671 u105 105),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,Z4880,(R Z7799 u104 104),Z712⟩,⟨(R u86 Z1534 86),Z5484,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),(R Z6172 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R (R Z7019 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4901,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5596,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6204 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3735,(R (R Z7211 u82 82) u88 88),(R u100 Z186 100)⟩,⟨Z974,Z5030,Z974,Z974⟩,⟨(R u38 Z1928 38),Z5749,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2953 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,Z4064,(R Z7450 u116 116),Z390⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨Z2156,Z5939,Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z6567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z593,Z4778,(R Z7645 u104 104),Z593⟩,⟨Z1414,Z5295,Z1414,Z1414⟩,⟨Z2386,Z6088,Z2386,Z2386⟩,⟨(R u63 Z3272 63),(R Z6760 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7094 u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4922,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6234,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R (R Z7245 u82 82) u116 116),(R u65 Z239 65)⟩,⟨Z990,Z5046,Z990,Z990⟩,⟨Z2015,Z5829,Z2015,Z2015⟩,⟨(R u90 Z3001 90),(R Z6428 u105 105),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R (R Z7509 u88 88) u116 116),(R u65 Z440 65)⟩,⟨(R u90 Z1271 90),Z5181,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2243 44),Z5979,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3199 u54 54),Z6599,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z622 15),Z4826,Z7693,(R u15 Z622 15)⟩,⟨Z1440,Z5312,Z1440,Z1440⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z6832 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7152 u104 104) u105 105),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4959,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),Z5692,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6268 u104 104),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R Z7310 u88 88),(R u15 Z314 15)⟩,⟨(R u86 Z1053 86),Z5068,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2046 38),Z5847,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3050 127),(R Z6483 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4733,(R Z7531 u88 88),(R u90 Z495 90)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5220,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2330,Z6016,Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R Z6640 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4851,(R Z7745 u116 116),Z689⟩,⟨Z1500,Z5452,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6146 u105 105),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R Z6914 u82 82) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3682,(R Z7184 u82 82),(R Z165 u36 36)⟩,⟨Z949,Z4994,Z949,Z949⟩,⟨(R u38 Z1873 38),Z5731,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,(R Z6338 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z356,Z3886,(R Z7359 u116 116),Z356⟩,⟨Z1154,Z5116,Z1154,Z1154⟩,⟨(R u44 Z2140 44),Z5865,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3087 44),Z6538,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4755,(R Z7563 u88 88),(R u79 Z543 79)⟩,⟨Z1382,Z5257,Z1382,Z1382⟩,⟨(R u38 Z2359 38),(R Z6046 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3255 127),Z6699,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,Z4885,(R (R Z7827 u104 104) u116 116),Z719⟩,⟨(R u90 Z1539 90),Z5491,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,(R (R Z6180 u82 82) u88 88),Z2541,Z2541⟩,⟨Z3464,(R Z6976 u105 105),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R (R Z7046 u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4906,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1627,Z5603,Z1627,Z1627⟩,⟨(R u113 Z2634 113),(R (R Z6210 u82 82) u105 105),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R (R Z7224 u82 82) u116 116),(R u1 Z200 1)⟩,⟨Z978,Z5034,Z978,Z978⟩,⟨(R u38 Z1935 38),Z5817,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2968,(R Z6388 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4107,(R Z7493 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1205 u22 22),Z5167,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2182,Z5955,Z2182,Z2182⟩,⟨(R u127 Z3154 127),(R Z6574 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z603,Z4782,Z7651,Z603⟩,⟨(R u90 Z1423 90),Z5299,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2395 u102 102),Z6098,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3292 127),(R Z6772 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7112 u105 105),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4929,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5655,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6242,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3826,(R (R Z7265 u82 82) u104 104),(R Z268 u22 22)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5051,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3005,Z6447,Z3005,Z3005⟩⟩,⟨⟨Z459,Z4472,(R Z7514 u88 88),Z459⟩,⟨(R u90 Z1315 90),Z5188,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2249 44),Z5986,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3203 u54 54),(R Z6606 u105 105),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z4834,Z7708,(R u79 Z647 79)⟩,⟨Z1455,Z5436,Z1455,Z1455⟩,⟨(R u44 Z2465 44),Z6127,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3335,(R (R Z6866 u104 104) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R Z7159 u105 105),(R u65 Z126 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4963,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u100 Z1801 100),Z5700,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2815 63),Z6280,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R Z7316 u88 88),(R u15 Z320 15)⟩,⟨Z1065,Z5072,Z1065,Z1065⟩,⟨Z2087,Z5851,Z2087,Z2087⟩,⟨(R u127 Z3061 127),Z6495,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4739,(R (R Z7540 u88 88) u105 105),(R u90 Z499 90)⟩,⟨Z1343,Z5239,Z1343,Z1343⟩,⟨Z2345,Z6026,Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z6651 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4855,(R Z7753 u104 104),Z693⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z6947 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z173,Z3690,(R Z7190 u82 82),Z173⟩,⟨Z960,Z4999,Z960,Z960⟩,⟨Z1886,Z5736,Z1886,Z1886⟩,⟨(R Z2882 u54 54),(R Z6356 u88 88),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z366,Z4000,(R (R Z7380 u104 104) u116 116),Z366⟩,⟨(R Z1176 u88 88),Z5125,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z5872,Z2144,Z2144⟩,⟨Z3093,(R Z6543 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),Z4761,(R Z7590 u104 104),(R u79 Z551 79)⟩,⟨Z1392,Z5264,Z1392,Z1392⟩,⟨(R u38 Z2363 38),Z6056,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),(R Z6708 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,Z4889,(R Z7839 u105 105),Z723⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5497,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2549 49),(R Z6187 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,Z6983,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7065 u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),Z4913,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1631,Z5607,Z1631,Z1631⟩,⟨Z2662,(R Z6219 u82 82),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7230 u82 82),(R u65 Z221 65)⟩,⟨Z982,Z5038,Z982,Z982⟩,⟨(R (R u38 Z1945 38) u54 54),Z5821,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R Z2987 u26 26),(R Z6400 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4148,(R (R Z7498 u88 88) u116 116),(R u1 Z414 1)⟩,⟨(R Z1257 u26 26),Z5172,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2186 u105 105) u108 108),(R Z5962 u82 82),(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,⟨(R u127 Z3165 127),(R Z6579 u105 105),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4802,(R Z7669 u104 104),(R Z613 u108 108)⟩,⟨Z1430,Z5303,Z1430,Z1430⟩,⟨(R Z2399 u102 102),(R Z6103 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3296 127),(R Z6795 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R Z7121 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z4933,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1753 100),Z5659,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2738 113),Z6250,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3831,(R (R (R Z7275 u82 82) u104 104) u116 116),Z284⟩,⟨Z1023,Z5055,Z1023,Z1023⟩,⟨(R u38 Z2032 38),Z5837,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u90 Z3010 90),Z6456,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4536,(R (R Z7519 u88 88) u116 116),(R Z483 u26 26)⟩,⟨(R u90 Z1321 90),Z5192,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2258 44),Z5996,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3215,(R Z6618 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z658 79),Z4838,(R Z7717 u104 104),(R u79 Z658 79)⟩,⟨Z1471,Z5441,Z1471,Z1471⟩,⟨(R (R Z2502 u104 104) u108 108),Z6132,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3359,(R Z6894 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R Z7171 u116 116),(R u65 Z130 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4983,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u100 Z1848 100),Z5706,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2840 127),Z6290,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,Z7332,(R u79 Z335 79)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5094,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2105,Z5856,Z2105,Z2105⟩,⟨Z3071,(R Z6512 u105 105),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z504 90),Z4745,(R (R (R Z7546 u88 88) u104 104) u105 105),(R u90 Z504 90)⟩,⟨Z1364,Z5245,Z1364,Z1364⟩,⟨(R u38 Z2350 38),Z6031,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3247 63),(R (R Z6662 u105 105) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,Z4876,(R Z7763 u116 116),Z704⟩,⟨Z1530,Z5463,Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6166,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R (R Z6952 u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3703,(R (R Z7202 u82 82) u88 88),(R u100 Z177 100)⟩,⟨(R Z965 u81 81),Z5005,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1917,Z5740,Z1917,Z1917⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6364 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z373,Z4008,(R Z7401 u88 88),Z373⟩,⟨Z1187,Z5135,Z1187,Z1187⟩,⟨(R u44 Z2148 44),(R Z5887 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3119 u116 116),(R Z6548 u105 105),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z562,Z4766,Z7633,Z562⟩,⟨Z1400,Z5285,Z1400,Z1400⟩,⟨Z2367,Z6066,Z2367,Z2367⟩,⟨Z3264,Z6727,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z4893,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1553,Z5505,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6194 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3496,Z6993,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38715 ok38715)
