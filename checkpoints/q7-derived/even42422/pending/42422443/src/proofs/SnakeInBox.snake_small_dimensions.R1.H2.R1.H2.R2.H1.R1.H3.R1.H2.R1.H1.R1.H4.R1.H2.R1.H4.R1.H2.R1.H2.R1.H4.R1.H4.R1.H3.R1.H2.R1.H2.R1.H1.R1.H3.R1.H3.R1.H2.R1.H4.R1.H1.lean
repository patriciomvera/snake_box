import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s28419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265520676922) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 14362001436) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 909818390569893926) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1044942872669356068) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652990688889487364) (lf 981891932425502760) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 1062972119552196658) (lf 53332555800609) (lf 53332555800609)) (node (lf 909407) (lf 129754318340146) (lf 909407) (lf 909407))) (node (node (lf 1946378259) (lf 13087801408) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198956) (lf 117660629778496) (lf 138551150198956) (lf 138551150198956)) (node (lf 15503777959) (lf 1062964968028889170) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 9003056040948131495986) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 981863889643995152) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772246155) (lf 860288693024784392) (lf 15772246155) (lf 15772246155)) (node (lf 7584211023) (lf 107761535320076) (lf 7584211023) (lf 7584211023)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 927848735286345744) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 131949449314332) (lf 131403384938639) (lf 131403384938639)) (node (lf 189122443157590) (lf 1004418177033715754) (lf 189122443157590) (lf 189122443157590)) (node (lf 8389615675) (lf 107763280150566) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 13087637548) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 7084369475098456277038) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 882810542942093372) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 118759872987196) (lf 1827007) (lf 1827007))) (node (node (lf 10478164998020239958028) (lf 15033983072) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 106115557171361) (lf 138552290541646) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108541542568) (lf 828737101985251336) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391789) (lf 9002983986652628320312) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174537) (lf 95667175669776) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 1098983321566609416) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 8707709956493916209164) (lf 62129856946281) (lf 62129856946281)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 107213926793244) (lf 13355901063) (lf 13355901063)) (node (lf 4094107699) (lf 7896026211044618059816) (lf 4094107699) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 13154115652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 9002857875967457067046) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88520417976457) (lf 864791194952532022) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029098) (lf 11677925422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 945863680263340100) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 127556637229126) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564823) (lf 1008919579315667022) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 8043744299713359953998) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 108860778528776) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 9002983993249698086980) (lf 3440961) (lf 3440961))) (node (node (lf 127555698237576) (lf 9298140877041540218896) (lf 127555698237576) (lf 127555698237576)) (node (lf 1974479) (lf 1099000914021089292) (lf 1974479) (lf 1974479)) (node (lf 8255348851) (lf 882798990016725028) (lf 8255348851) (lf 8255348851)) (lf 3285391))) (node (node (node (lf 5033517067) (lf 131954482479132) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258007) (lf 927833890268758056) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353243) (lf 15838576735) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 6936777505910978658346) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 13087752250) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 131953610063926) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 1062972120894373958) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 129757136912476) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 123156242038880) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 9298240000213807661152) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 9002893888271801679880) (lf 16980484331) (lf 16980484331)) (lf 3342663)) (node (node (lf 8633913991695749628042) (lf 981879282806915100) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 115455096930340) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131123) (lf 1044932977064558628) (lf 8121131123) (lf 8121131123)) (lf 3506553)))) (node (node (node (node (lf 155655) (lf 107212047613968) (lf 155655) (lf 155655)) (node (lf 129753983303820) (lf 983068) (lf 129753983303820) (lf 129753983303820)) (node (lf 65426780905495) (lf 1004423674323501094) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393817) (lf 1062964968028782628) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731940491) (lf 1080971124227833896) (lf 9731940491) (lf 9731940491)) (node (lf 35737953558569) (lf 117659287601196) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450662432) (lf 1004410481391730744) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 108863999754296) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 1008913531800387648) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 12885884992) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 1062972122102333528) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 8707709980683172020280) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 1134986279256293392) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663173) (lf 882780300131205128) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 118756651761676) (lf 7449731119) (lf 7449731119)) (lf 3391835))) (node (node (node (lf 1105927) (lf 981891930814890000) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 6862963506918730334248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777879) (lf 1062942977796333610) (lf 1777879) (lf 1777879)) (node (lf 8255135803) (lf 129753513033766) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 981891932693938220) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 102266258800686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1004413780195098684) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 134153036005436) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 14362280022) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976939) (lf 1044909887320260616) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 8707908139066776682552) (lf 3375413) (lf 3375413))) (node (node (lf 57728185999397) (lf 864770301345923088) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435743043599) (lf 860280996711710732) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 9003001976861882023948) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260771))) (node (node (node (lf 22541129293829) (lf 107214866432028) (lf 22541129293829) (lf 22541129293829)) (node (lf 7852236851) (lf 8043618178033072422952) (lf 7852236851) (lf 7852236851)) (node (lf 1810525) (lf 14966931530) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 9003056034351061729318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720655664502898824) (lf 981884785264377910) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548349) (lf 1008901982096457774) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 990899676537126980) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 118760812511306) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 1135020368882270286) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 1008919574282502222) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 120955406614536) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8117540281008563880010) (lf 3547567) (lf 3547567))) (node (node (lf 90068884532266470469812234) (lf 1134986279257047056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843345) (lf 778276) (lf 1843345) (lf 1843345)) (node (lf 7718199347) (lf 13153894436) (lf 7718199347) (lf 7718199347)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 138551552344092) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 1008898683561574440) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 16376389748) (lf 2072797) (lf 2072797)) (node (lf 139104127525053) (lf 9002857878166480322602) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1515671) (lf 981886984287633466) (lf 1515671) (lf 1515671)) (node (lf 4094009373) (lf 981884782378696758) (lf 4094009373) (lf 4094009373)) (node (lf 7449927751) (lf 1004418179181199434) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 134156257230956) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 131952335061104) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 122608163479612) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 828739301008506892) (lf 16175177957) (lf 16175177957)) (lf 3260747)) (node (node (lf 59926403964965) (lf 927837185984806940) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810643) (lf 122610311200804) (lf 1810643) (lf 1810643)) (node (lf 16980549875) (lf 945857082320945188) (lf 16980549875) (lf 16980549875)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 878296495001272336) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 1008923970718318620) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 860285396771553322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 1098997064119549988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 1135014319756378152) (lf 3154255887) (lf 3154255887)) (node (lf 8120705081) (lf 11543707692) (lf 8120705081) (lf 8120705081)) (node (lf 843877) (lf 1004418177973239864) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 120958627840056) (lf 2056431) (lf 2056431))) (node (node (lf 119859250946186) (lf 1135012670153392192) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564855) (lf 1008911877701107776) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 1099008066416705644) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326245) (lf 7969903268128231079992) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707362447522) (lf 92368640737296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13624713357) (lf 1004413776705437704) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 134149814779916) (lf 16175194287) (lf 16175194287)) (lf 3277149))) (node (node (node (lf 4765048839) (lf 1080971122617221136) (lf 4765048839) (lf 4765048839)) (node (lf 3691405331) (lf 8043555127638289121320) (lf 3691405331) (lf 3691405331)) (node (lf 51133398278219) (lf 14966734898) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 6936804525309719674918) (lf 16980598971) (lf 16980598971))) (node (node (lf 9346855575561) (lf 1080971124496269356) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393267) (lf 105564793733166) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 1004423675799896124) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 118760409858116) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 1597560) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 14630715482) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 6936723444023752441864) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 9002893916859104002108) (lf 3424567) (lf 3424567))) (node (node (lf 128105521160359) (lf 119856431841296) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893198023) (lf 1004403881369075724) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 828753594659684388) (lf 16175194345) (lf 16175194345)) (lf 3260777))) (node (node (node (lf 1188972292462395396) (lf 1597468) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7852204069) (lf 864783495485456424) (lf 7852204069) (lf 7852204069)) (node (lf 68725987057693) (lf 14967046232) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 107763548586026) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 1135002771931463726) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1062972120760156228) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 134153975529546) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 1008926174237950042) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 8855446079352376918102) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824881924623630630956) (lf 6789203534629336137736) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 9003056064037875679324) (lf 3260741) (lf 3260741))) (node (node (lf 129205167038635) (lf 864783491727163420) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618214931) (lf 122607894986788) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 14496235556) (lf 16443662515) (lf 16443662515)) (lf 3195253))) (node (node (node (lf 13624369291) (lf 878301994170105896) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 101167015591986) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1515681) (lf 1080966176089964602) (lf 1515681) (lf 1515681)) (node (lf 106115557187757) (lf 105565599039546) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040927463) (lf 1004423676739420234) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 7231970451485188653106) (lf 3490065) (lf 3490065))) (node (node (lf 3020234789) (lf 138549404860536) (lf 3020234789) (lf 3020234789)) (node (lf 12175328513094792527882) (lf 74773166325768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 990868890009763852) (lf 16175177901) (lf 16175177901)) (lf 3408207)) (node (node (lf 33538124849165) (lf 12214255644) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810649) (lf 12819152934) (lf 1810649) (lf 1810649)) (node (lf 8121147479) (lf 1062950674377408548) (lf 8121147479) (lf 8121147479)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 878304191582781456) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1080983764853276700) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 891817740988891178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 6936741474914936373286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 864785697394393132) (lf 5301985295) (lf 5301985295)) (node (lf 12953526455) (lf 9298140892434703007788) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 1062950674377728056) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 107764756545596) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962124) (lf 14362894422) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11806492703664705601592) (lf 119860592590926) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789388457) (lf 7231754255613330292744) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 8707809059874974351416) (lf 3162411) (lf 3162411))) (node (node (lf 1384489) (lf 6862963493724590800912) (lf 1384489) (lf 1384489)) (node (lf 1613965) (lf 1044909887320743944) (lf 1613965) (lf 1613965)) (node (lf 16040911023) (lf 8117396131735627300876) (lf 16040911023) (lf 16040911023)) (lf 3440993))) (node (node (node (lf 13355786375) (lf 1135014318145765392) (lf 13355786375) (lf 13355786375)) (node (lf 102266796662946) (lf 9297933724652820332584) (lf 102266796662946) (lf 102266796662946)) (node (lf 104576584825608357357961242) (lf 12819333180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 8707691956389057855526) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 1135014320024813612) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816351084699) (lf 117659421818926) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 891820491177246788) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 134153572876356) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 16913031292) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 97865662087176) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 8560262131081817030716) (lf 3506491) (lf 3506491))) (node (node (lf 127555698237606) (lf 138548129792016) (lf 127555698237606) (lf 127555698237606)) (node (lf 16040714383) (lf 1004418175020449804) (lf 16040714383) (lf 16040714383)) (node (lf 17248952553) (lf 1062940778772611108) (lf 17248952553) (lf 17248952553)) (lf 3178861))) (node (node (node (lf 11342585993) (lf 119859854393372) (lf 11342585993) (lf 11342585993)) (node (lf 1387172460931514404) (lf 123156577386536) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 15101305051) (lf 15570108479) (lf 15101305051) (lf 15101305051)) (node (lf 139105067049149) (lf 120957688315946) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 864791192066850870) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 1004413780866187334) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 127557845188696) (lf 3326211) (lf 3326211))) (node (node (lf 1581217) (lf 119859854639194) (lf 1581217) (lf 1581217)) (node (lf 12027736550504384708614) (lf 9298167939321234718810) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314358828) (lf 8560117987306438590472) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211591)) (node (node (lf 6862972516324592599178) (lf 92367030124572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470512453668770955282) (lf 108858027065380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315699) (lf 16375513124) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 15944059559947) (lf 11275624488) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 819749698234925100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1004421476105519154) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 115460666966066) (lf 1056879) (lf 1056879))) (node (node (lf 1777849) (lf 1135014320964337722) (lf 1777849) (lf 1777849)) (node (lf 105565801365676) (lf 138550948364346) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040911047) (lf 1099000918181838922) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 8117450195821876772914) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 819734300642738192) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 12818907144) (lf 15772278987) (lf 15772278987)) (node (lf 16980484269) (lf 6936741460621285212172) (lf 16980484269) (lf 16980484269)) (lf 3162451)) (node (node (lf 11068316684945203691532) (lf 963875879145439260) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1810629) (lf 1004406082137194534) (lf 1810629) (lf 1810629)) (node (lf 7986667575) (lf 1062952873400696868) (lf 7986667575) (lf 7986667575)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 113260637044803) (lf 90117) (lf 90117)) (node (lf 130304812884109) (lf 14630469660) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106587207) (lf 1004413778718703654) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1062957271447273508) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652997286160605194) (lf 1008898686447255592) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362543159) (lf 864785694508711980) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695256) (lf 1098983324385181746) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138689183988937637950) (lf 134152364916786) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 981890282822516800) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550124) (lf 119859653066816) (lf 138551351550124) (lf 138551351550124)) (node (lf 1908841) (lf 1062972121699680338) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 7231970454783723536440) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 1008885487810871312) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 1004403881100640264) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 108861046964236) (lf 7584210991) (lf 7584210991)) (lf 3211609))) (node (node (node (lf 2483134469) (lf 963859940119330832) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 1135039055815114780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 189124053770326) (lf 1004421475568648234) (lf 189124053770326) (lf 189124053770326)) (node (lf 8255332443) (lf 118758396592166) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222795) (lf 927848737165393964) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 8264961095818015064110) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1004410481660166204) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 120958896275516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 16107044899) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 119861129461846) (lf 141300197728441) (lf 141300197728441)) (node (lf 131957033582760) (lf 846751500763168776) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359023) (lf 8560280143281303289912) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999399) (lf 783705508053106704) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970471896088716) (lf 1099000913752653832) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 8560262104693537964044) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 100066497314844) (lf 13356032135) (lf 13356032135)) (node (lf 3825623077) (lf 8264961092519480180776) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675162) (lf 14966882372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 9002893904764476096550) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731940489) (lf 12215148598) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 138550143057966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 1004418178778546244) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 129755660517446) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 178127595151426) (lf 8265105228598277226574) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250155) (lf 111059801817096) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 9003002007648207601732) (lf 3473729) (lf 3473729))) (node (node (lf 1400875) (lf 1008885489422041104) (lf 1400875) (lf 1400875)) (node (lf 1695889) (lf 122606686879780) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 11945787428) (lf 7852679251) (lf 7852679251)) (lf 3375473))) (node (node (node (lf 9597722763) (lf 10939727900) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 8265123222106065813544) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843421) (lf 15839518828) (lf 1843421) (lf 1843421)) (node (lf 139104664527069) (lf 6936804527508742930474) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 12214796342) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 1098987173548294214) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 134155183489116) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 1135030259722158176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127639725) (lf 9003001974662858768392) (lf 139104127639725) (lf 139104127639725)) (lf 3162443)) (node (node (lf 1417261) (lf 1008900880973791260) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 122609640030244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566579) (lf 1098976173398310948) (lf 8389566579) (lf 8389566579)) (lf 3539321)))) (node (node (node (node (lf 155659) (lf 756694357259911184) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 16912449564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311441748167) (lf 1099000915765919782) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 990910671452045348) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11610988683) (lf 92369916461096) (lf 11610988683) (lf 11610988683)) (node (lf 66524816023607) (lf 119858310889516) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305049) (lf 1004411580903374904) (lf 15101305049) (lf 15101305049)) (node (lf 2105567) (lf 111063023042616) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 138551351017536) (lf 516143) (lf 516143)) (node (lf 62129454227497) (lf 1099000919121363032) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 9002857885863061717048) (lf 3227941) (lf 3227941))) (node (node (lf 127005875364007) (lf 6346436645261274316816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810635) (lf 1004410478170505224) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 120955675049996) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 1543577607) (lf 1008895936393117712) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 7084324435803647606824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272279) (lf 1062972119015325738) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 134151559610406) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892968591) (lf 1008900885470511148) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 8264979110216524578862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1004418178241675324) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 108864805060676) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 983075) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 138552827412566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255283307) (lf 1098953083654012936) (lf 8255283307) (lf 8255283307)) (node (lf 3391797) (lf 9003074058645175894072) (lf 3391797) (lf 3391797))) (node (node (lf 57727112224777) (lf 9298023783451228373008) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322848423038629232654) (lf 12818939916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 9003056020057410568204) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 105564055535644) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852154917) (lf 8264979106917989695528) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057755) (lf 14966997074) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 97867943788586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570224147) (lf 981891933365026870) (lf 5570224147) (lf 5570224147)) (node (lf 4362575931) (lf 9298167915131978907694) (lf 4362575931) (lf 4362575931)) (node (lf 7852630117) (lf 1004423676336767044) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 120959835799626) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 9298167932724164952142) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 9002983996548232970314) (lf 3178821) (lf 3178821))) (node (node (lf 102816082665643) (lf 774711497837576220) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974417) (lf 1826852) (lf 1974417) (lf 1974417)) (node (lf 16577896691) (lf 13288128548) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 11476787339) (lf 774711505823563816) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 9298167911833444024360) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 860290894866645042) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 7453367404769078444074) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1777815) (lf 981891933633462330) (lf 1777815) (lf 1777815)) (node (lf 8389107757) (lf 1008906380142968886) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 972888576562495562) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 6936804531906789441586) (lf 3375377) (lf 3375377))) (node (node (lf 1368227) (lf 131954482544752) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 122608700391487) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057823917) (lf 846753699786424332) (lf 132507057823917) (lf 132507057823917)) (lf 3293515)) (node (node (lf 33538124898317) (lf 1008901980485435420) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443400389) (lf 129749620613156) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 972878680487821348) (lf 16980549861) (lf 16980549861)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 1080981565829988380) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 1004400584847409194) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 1062977062656868388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 819749701120606252) (lf 5301739535) (lf 5301739535)) (node (lf 8120639529) (lf 138550008840236) (lf 8120639529) (lf 8120639529)) (node (lf 876645) (lf 972882535221231672) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 127555697705016) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069837) (lf 1135014321366990912) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1080969471739166784) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 630578717038575624) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 8560199078488010473528) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 756683910288834576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832722061) (lf 1004418174752014344) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 6936804511016068513804) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 89619862323216) (lf 9597689991) (lf 9597689991)) (node (lf 63225878437907) (lf 8264916056523206393896) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626206978123) (lf 12819300408) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 7453313359374526644262) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143082815497) (lf 94568939716652) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399583387) (lf 8265006131814288850990) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 1044940129527726140) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 120959433146436) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 16912449571) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 138553095848026) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 8560036922513145774088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506487) (lf 7969903270327254335548) (lf 3506487) (lf 3506487))) (node (node (lf 128104447402121) (lf 123154966773776) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197967) (lf 882782499154460684) (lf 13893197967) (lf 13893197967)) (node (lf 141303419347177) (lf 846767993437601828) (lf 141303419347177) (lf 141303419347177)) (lf 3309929))) (node (node (node (lf 1188972292932182020) (lf 113260637044764) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7852236837) (lf 113260972589096) (lf 7852236837) (lf 7852236837)) (node (lf 1567320846489067610) (lf 14765514844) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245789) (lf 108863060230186) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691175955) (lf 1080971125167358006) (lf 3691175955) (lf 3691175955)) (node (lf 4094124077) (lf 105565330604086) (lf 4094124077) (lf 4094124077)) (node (lf 7852564517) (lf 1098986074036666436) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 127557442535506) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 1008926176385433690) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 9298167937122211463254) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429734148749317144620) (lf 7231925392399170682888) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 9003074085033454960744) (lf 3293509) (lf 3293509))) (node (node (lf 129204227498123) (lf 11274616860) (lf 129204227498123) (lf 129204227498123)) (node (lf 12470512453668972421186) (lf 122608163455012) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880275) (lf 14764703780) (lf 16577880275) (lf 16577880275)) (lf 3228021))) (node (node (node (lf 13624500363) (lf 837761900606865448) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 7084369473998944649260) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 103366038880306) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1777825) (lf 1080971125435793466) (lf 1777825) (lf 1777825)) (node (lf 139101174472891) (lf 123157785346106) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 1044946171204460618) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 7969840214434912895026) (lf 3522833) (lf 3522833))) (node (node (lf 2751766533) (lf 138551552344184) (lf 2751766533) (lf 2751766533)) (node (lf 12175328519691862294538) (lf 122604673597448) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 91268860657676) (lf 16980484325) (lf 16980484325)) (lf 3457359)) (node (node (lf 59927477723173) (lf 864793387331960860) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443449541) (lf 14966636582) (lf 16443449541) (lf 16443449541)) (node (lf 8121147447) (lf 1098979471933243428) (lf 8121147447) (lf 8121147447)) (lf 3539325)))) (node (node (node (node (lf 106663500660870) (lf 864780748316999696) (lf 106663500660870) (lf 106663500660870)) (node (lf 96218744414351) (lf 119854821228572) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 1004411579963850794) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 97867675353126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956875) (lf 11543085091) (lf 9731956875) (lf 9731956875)) (node (lf 12416639145) (lf 1008900882584829996) (lf 12416639145) (lf 12416639145)) (node (lf 942187) (lf 1062972119954849848) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 108864268189756) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875817996) (lf 14631067738) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96718788228421268288241696) (lf 123159127523406) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582820) (lf 747672307484622856) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244331) (lf 8117540271112959230008) (lf 3244331) (lf 3244331))) (node (node (lf 31338833174565) (lf 94567664025616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941725) (lf 1062954524547579912) (lf 1941725) (lf 1941725)) (node (lf 16040714415) (lf 8560117989505461846028) (lf 16040714415) (lf 16040714415)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 92369915805724) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322978) (lf 95668786282536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 12617244732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 7231970444888118886438) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971768328) (lf 11678277678) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260109995) (lf 119858445107246) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1004411581708681284) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 111063962566726) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 963883583041880142) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 16107110512) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 101164197019656) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 8707836083671761879100) (lf 3350935) (lf 3350935))) (node (node (lf 127554691580040) (lf 8265105194513416765456) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717255) (lf 1004421473555382284) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 1098969576328445988) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3244397))) (node (node (node (lf 92368641532038) (lf 123156241842204) (lf 92368641532038) (lf 92368641532038)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 15570821224) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 127554758180906) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237127) (lf 864793393975787578) (lf 1237127) (lf 1237127)) (node (lf 68723570860061) (lf 9298023804341949300790) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 129756868477016) (lf 3178761) (lf 3178761))) (node (node (lf 1843361) (lf 1135026963804553306) (lf 1843361) (lf 1843361)) (node (lf 98531217821735768159698950) (lf 9298239996915272777818) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 9002839845076273135624) (lf 139104396091627) (lf 139104396091627)) (lf 3227975)) (node (node (lf 8633913991695816810658) (lf 1134999473395925020) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14698602707) (lf 122608834625572) (lf 14698602707) (lf 14698602707)) (node (lf 16309182643) (lf 828760191729549348) (lf 16309182643) (lf 16309182643)) (lf 3408249))) (node (node (node (lf 15944059559941) (lf 11274838056) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 7084387488397454164012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 990889780932476978) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 118759201898546) (lf 1007735) (lf 1007735))) (node (node (lf 14563942537) (lf 12885426211) (lf 14563942537) (lf 14563942537)) (node (lf 1135012671898730668) (lf 8265069188806141919290) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911015) (lf 1004421478253002834) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 8117459203021131530290) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 837748699420655632) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 14966390792) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 97865930522636) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195219)) (node (node (lf 11068532865973856059404) (lf 1008911876090232860) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2007261) (lf 882796792805621798) (lf 2007261) (lf 2007261)) (node (lf 16577880279) (lf 1098981670956531748) (lf 16577880279) (lf 16577880279)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 131952334995523) (lf 155653) (lf 155653)) (node (lf 103365704237196) (lf 15033171996) (lf 103365704237196) (lf 103365704237196)) (node (lf 65426915254343) (lf 1004418176765280294) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 1098986069003108388) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9887652997285959254020) (lf 1008913530189774888) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825655849) (lf 9298023798844391161900) (lf 3825655849) (lf 3825655849)) (node (lf 106390194929471084095537184) (lf 1099000916571226162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 103366441533496) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 981891934036115520) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1099000918718709842) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 7969840217733447778360) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 1080943082922541072) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509461643) (lf 860290892048072712) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960527) (lf 111060070252556) (lf 7449960527) (lf 7449960527)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 963877532305375248) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 138546787581980) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 189124053827673) (lf 990885382885965866) (lf 189124053827673) (lf 189124053827673)) (node (lf 8255332411) (lf 120957419880486) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706443) (lf 963864889196724268) (lf 13892706443) (lf 13892706443)) (node (lf 32439015923739) (lf 8855256906177794457646) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 891817742196850748) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 127555966140476) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 16107462768) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 123159664394326) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131957033566376) (lf 882780298319003656) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506479) (lf 8707854095871248138296) (lf 3506479) (lf 3506479))) (node (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 76972189581324) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 8707836057283482812428) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 107214597963804) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852204083) (lf 819747499211669544) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 14966898758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 8560262118987189125158) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150619963546) (lf 927837188803641390) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 972885278027612228) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 134153707094086) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 178125514752004) (lf 9298122896727891165262) (lf 178125514752004) (lf 178125514752004)) (node (lf 15772246187) (lf 115457848393736) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 8707908145663846449220) (lf 3506497) (lf 3506497))) (node (node (lf 32438747504683) (lf 9298167898639304491024) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079631) (lf 122606955348004) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 12348489764) (lf 7852679219) (lf 7852679219)) (lf 3408241))) (node (node (node (lf 10403029131) (lf 13087211548) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 981877085797302312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 16376127604) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 7969822195638356869162) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429905047) (lf 927848738104918074) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 138550679928886) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 129757942218856) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 14965792804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 9003056017858387312648) (lf 15906726061) (lf 15906726061)) (lf 3195211)) (node (node (lf 33538124898341) (lf 1135001672419213340) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443449555) (lf 122610042732580) (lf 16443449555) (lf 16443449555)) (node (lf 8389599349) (lf 846777889042399268) (lf 8389599349) (lf 8389599349)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 878294295977984016) (lf 286739) (lf 286739)) (node (lf 129754989961356) (lf 113257751363612) (lf 129754989961356) (lf 129754989961356)) (node (lf 135804116164807) (lf 12819185706) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122649) (lf 1044953867785797668) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11611021453) (lf 107213658980392) (lf 11611021453) (lf 11611021453)) (node (lf 66524279136297) (lf 123156845821996) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821465) (lf 909828286174543928) (lf 17248821465) (lf 17248821465)) (node (lf 2105535) (lf 115461069619256) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 105564055994432) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 8265105220901695832128) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 1062970465587028060) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 7969876246530466807864) (lf 3260709) (lf 3260709))) (node (node (lf 127005338427527) (lf 6715371526736136437776) (lf 127005338427527) (lf 127005338427527)) (node (lf 1941707) (lf 1004411577682149384) (lf 1941707) (lf 1941707)) (node (lf 16175194343) (lf 127552744914956) (lf 16175194343) (lf 16175194343)) (lf 3178845))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 94569274638376) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 1099000916034355242) (lf 1843417) (lf 1843417)) (node (lf 16980599019) (lf 6936777503711955402790) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600842263877932630150) (lf 1008913530458210348) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 8855274920576303972398) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 1004421476776607804) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 111063828348996) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 1335416) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 123159932829786) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742795) (lf 91268592222216) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 7969876248729490063420) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999369) (lf 113259361976336) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339945998) (lf 9396019212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 11140382756) (lf 132507192107241) (lf 132507192107241)) (lf 3342691))) (node (node (node (lf 1188959098322862084) (lf 107215269134364) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094107685) (lf 105564391079976) (lf 4094107685) (lf 4094107685)) (node (lf 53332555816989) (lf 14497079384) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 101166478721066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570256915) (lf 1008906383028650038) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026797) (lf 1080959576134516782) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 1044942872669577284) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 127556905664586) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 117660831383638) (lf 4362346525) (lf 4362346525)) (node (lf 1876165) (lf 8265123247394833252438) (lf 1876165) (lf 1876165)) (node (lf 68727060930661) (lf 129751499767816) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 8560280160873489334360) (lf 3195205) (lf 3195205))) (node (node (lf 96218878664843) (lf 819747494782369820) (lf 96218878664843) (lf 96218878664843)) (node (lf 131956429406352) (lf 122607492284452) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846332147) (lf 13556596772) (lf 16846332147) (lf 16846332147)) (lf 3539313))) (node (node (node (lf 13624270987) (lf 878296496611885096) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 1080956277599633448) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1004406082942500914) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 8117540263416377835562) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563860617) (lf 1008908582051905594) (lf 14563860617) (lf 14563860617)) (node (lf 8389107741) (lf 1080963974181027894) (lf 8389107741) (lf 8389107741)) (node (lf 7986798631) (lf 1004421477716131914) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 7969822200036403380274) (lf 3408145) (lf 3408145))) (node (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 122609103093823) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 882782497342259212) (lf 16980517101) (lf 16980517101)) (lf 3342667)) (node (node (lf 59927477723179) (lf 95665565057052) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728709) (lf 129757338239012) (lf 1728709) (lf 1728709)) (node (lf 138554908754148) (lf 990893079265738788) (lf 138554908754148) (lf 138554908754148)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 878301992559493136) (lf 1597575) (lf 1597575)) (node (lf 11142112669538808283150) (lf 1135024762163740700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571222) (lf 882798991828877354) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 1099005860212703268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301723147) (lf 837764099630121004) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023593) (lf 8265123224305089069100) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 1004421476508172344) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 129754720993336) (lf 2056383) (lf 2056383))) (node (node (lf 51129505521677) (lf 13826023502) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 1135012667536113728) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028456) (lf 76974940848136) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227943) (lf 8707773031077955321912) (lf 3227943) (lf 3227943))) (node (node (lf 8486322021408760414342) (lf 9297915697060171284496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1810629) (lf 1004421473286946824) (lf 1810629) (lf 1810629)) (node (lf 16040943791) (lf 7231952416195958210572) (lf 16040943791) (lf 16040943791)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 107212048367632) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319406406267060242) (lf 8855211866882985787432) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133398212635) (lf 12348809272) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 7969822193439333613606) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 107213927415852) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001394393259) (lf 864786794020339758) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 1062954528037240892) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 127556503011396) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 16912769148) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 131956428636256) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 9002758780282980319240) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 7969939299124273365052) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160329) (lf 131951059927056) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 1004411577950584844) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 972868784883023908) (lf 16175177961) (lf 16175177961)) (lf 3342697))) (node (node (node (lf 9731907719) (lf 117660831105052) (lf 9731907719) (lf 9731907719)) (node (lf 11363716799950966112292) (lf 117659019165736) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1567320846287716380) (lf 14764728412) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245757) (lf 115460130095146) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838659603) (lf 107214598504502) (lf 5838659603) (lf 5838659603)) (node (lf 4094124061) (lf 8265006136212335362102) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 1099000917779185732) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 129756465823826) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 1080983768276009050) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 8855446081551400173658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314407980) (lf 8117369107938839773192) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342661)) (node (node (lf 102816082649227) (lf 981877083783626780) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470404365078690807826) (lf 107764957872164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880243) (lf 15570108452) (lf 16577880243) (lf 16577880243)) (lf 3277173))) (node (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 100067101294636) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 1004413779524010034) (lf 1843423) (lf 1843423)) (node (lf 9445872510601273245884) (lf 107764085456946) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1515657) (lf 107214866939962) (lf 1515657) (lf 1515657)) (node (lf 139100906021037) (lf 131953878499386) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257863) (lf 1062960569982378058) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 9002857882564526833714) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 756683904920027152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1004393985495842824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127590573) (lf 6789149493632830849036) (lf 139104127590573) (lf 139104127590573)) (lf 3490127)) (node (node (lf 59926403915789) (lf 12482723868) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777861) (lf 1004400584578973734) (lf 1777861) (lf 1777861)) (node (lf 7986896951) (lf 972880879511109668) (lf 7986896951) (lf 7986896951)) (lf 3359103)))) (node (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 1080987063388209180) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 909820589593149482) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 101166210285606) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 11544059948) (lf 9731956871) (lf 9731956871)) (node (lf 12953526441) (lf 9298167914032467279916) (lf 12953526441) (lf 12953526441)) (node (lf 876579) (lf 1098983324787834936) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 111063291478076) (lf 1958111) (lf 1958111))) (node (node (lf 10478164998020239958042) (lf 14631329882) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601568) (lf 131955220676686) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1080992019110461608) (lf 9127100424) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 8560262128882793775160) (lf 3309867) (lf 3309867))) (node (node (lf 22542605918217) (lf 774698308798349328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810573) (lf 1062924286098661384) (lf 1810573) (lf 1810573)) (node (lf 8855513644349823500462) (lf 9002839847275296391180) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 107213658325020) (lf 13355835527) (lf 13355835527)) (node (lf 133053122240674) (lf 7084369471799921393704) (lf 133053122240674) (lf 133053122240674)) (node (lf 138003407855771) (lf 14966816828) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 8560136018197622521894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956877) (lf 13087653934) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109979) (lf 123156980039726) (lf 138001260109979) (lf 138001260109979)) (node (lf 1597603) (lf 909834883244310596) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 118760544075846) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 981897981551394894) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 103363220307976) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 9002983988851651575868) (lf 3375425) (lf 3375425))) (node (node (lf 1044936279962468488) (lf 8265123208911926280208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092016033906830) (lf 990868890211549196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 11408850980) (lf 1990771) (lf 1990771)) (lf 3260781))) (node (node (node (lf 2885787659) (lf 123158389325852) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 11275272232) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810651) (lf 15571083368) (lf 1810651) (lf 1810651)) (node (lf 141304224719037) (lf 129753781469226) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1499287) (lf 878307492936286266) (lf 1499287) (lf 1499287)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 1004421477447696454) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 134154915053656) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 1135026965952036954) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 1135026961187274842) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175177963) (lf 8560136001704948105224) (lf 16175177963) (lf 16175177963)) (lf 3260743)) (node (node (lf 8633859947400709554314) (lf 11543085084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 111057050353700) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 846774590507466788) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 13087604776) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651826838) (lf 102266124582956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1004423675128807474) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 120958225186866) (lf 1007727) (lf 1007727))) (node (node (lf 972878685320429704) (lf 12886237248) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 138551351550138) (lf 8265105217603160948794) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781959) (lf 990907373118521426) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 8117477217419641045042) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 864770297587531792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772377291) (lf 860285394489851912) (lf 15772377291) (lf 15772377291)) (node (lf 7584211051) (lf 101164465455116) (lf 7584211051) (lf 7584211051)) (lf 3227987)) (node (node (lf 103915460059277) (lf 1135012667535654940) (lf 103915460059277) (lf 103915460059277)) (node (lf 2007237) (lf 1004410480183771174) (lf 2007237) (lf 2007237)) (node (lf 16577880247) (lf 909834881834975268) (lf 16577880247) (lf 16577880247)) (lf 3539327))))) (node (node (node (node (node (lf 90119) (lf 89619861569552) (lf 90119) (lf 90119)) (node (lf 129754989961386) (lf 16107044892) (lf 129754989961386) (lf 129754989961386)) (node (lf 48934106488855) (lf 1004421475300212774) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393833) (lf 1062958370958917668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9887652997286160605188) (lf 1080956280485314600) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8120639543) (lf 113261241024556) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 860290895269298232) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 107764488110136) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 1008911880586788928) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 131954281152576) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 1004423677678944344) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 8560136028093227171896) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 79172890492944) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 882810539452432392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 115458116829196) (lf 7449960495) (lf 7449960495)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 981874338628845584) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 6715389554328785485864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272279) (lf 1004423674591936554) (lf 15101272279) (lf 15101272279)) (node (lf 8255266907) (lf 127554489745446) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222791) (lf 981879287706239020) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 819750797746552878) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 1004411581171810364) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 129754989428796) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 16107044931) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 131955757547606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 990866690986508296) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 9003002001051137835064) (lf 3162419) (lf 3162419))) (node (node (lf 31338833158153) (lf 8265006115321614434320) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 1004393985764278284) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 9002983962463372509196) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3228003))) (node (node (node (lf 1122313) (lf 102265520603164) (lf 1122313) (lf 1122313)) (node (lf 4094058533) (lf 102265856147496) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956382669815962) (lf 13557555274) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8707908129171172032550) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805715081) (lf 963877534855512118) (lf 10805715081) (lf 10805715081)) (node (lf 9224227823600260169882) (lf 8855446057362144362542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004421477313478724) (lf 7047258181) (lf 7047258181)) (node (lf 1157563658807279808) (lf 115462277578826) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8191210140627507527822) (lf 113262784872526) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 8265123242996786741326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 118756383326216) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 9003074065242245660740) (lf 3522881) (lf 3522881))) (node (node (lf 90068884478223274941366282) (lf 9298239956233342550032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974497) (lf 1564708) (lf 1974497) (lf 1974497)) (node (lf 7986896979) (lf 12616957988) (lf 7986896979) (lf 7986896979)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 138549404860444) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 9298140890235679752232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 16375513183) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 8707709972986590625834) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237129) (lf 963877535123947578) (lf 1237129) (lf 1237129)) (node (lf 68723839311901) (lf 8265069186607118663734) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 945866978798223434) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 134155988795496) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 122607492390962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 9395535884) (lf 139104396091621) (lf 139104396091621)) (lf 3244363)) (node (node (lf 24741897609229) (lf 11677319196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777875) (lf 120952655151140) (lf 1777875) (lf 1777875)) (node (lf 13724936103172250681444) (lf 909828284765110308) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708755769425936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 981902372551442460) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 14966669354) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 1062968266563715108) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 94567664820362) (lf 1134999476013858856) (lf 94567664820362) (lf 94567664820362)) (node (lf 4362543145) (lf 131952938975276) (lf 4362543145) (lf 4362543145)) (node (lf 9445746397716005191840) (lf 1004413779926663224) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056439) (lf 118759604551736) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 107215269593152) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 8855446067257749012544) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 1099005865245966440) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 8560172056890246201400) (lf 3309861) (lf 3309861))) (node (node (lf 6715398561535624495238) (lf 7084306408210998558736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663117) (lf 909801897895477256) (lf 1663117) (lf 1663117)) (node (lf 16175194319) (lf 129751768203276) (lf 16175194319) (lf 16175194319)) (lf 3244381))) (node (node (node (lf 4764803079) (lf 1080953530431176720) (lf 4764803079) (lf 4764803079)) (node (lf 3959873587) (lf 7895981175048344272936) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 12819251250) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 9002812839971183280166) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 1080958479508570156) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 837765196256067630) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 990895278490615868) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 115461874925636) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 983107) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 6789149491433807593480) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 8707746011679214305340) (lf 3359031) (lf 3359031))) (node (node (lf 101716168335497) (lf 117657408552976) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920488879339913230) (lf 14966423564) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 801731996492808228) (lf 16175194349) (lf 16175194349)) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 1335324) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852236857) (lf 7896071247040891846696) (lf 7852236857) (lf 7852236857)) (node (lf 68725718605853) (lf 14496292952) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 103365502009386) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5570453523) (lf 1008913531129298998) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 9298239972726016966702) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 1062957271447494724) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 129755928952906) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 1135024766928781398) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 981902374564741206) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 134149546344456) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 9003002018643323879512) (lf 3227973) (lf 3227973))) (node (node (lf 102815948431499) (lf 837761893560287260) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728595) (lf 105015708942372) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 14093533220) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 11476885643) (lf 819747502097350696) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 1134999473396580392) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 9002983978956046925866) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319049) (lf 1008913531397734458) (lf 1319049) (lf 1319049)) (node (lf 68723570745373) (lf 1135007169977974838) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 990902975072010314) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 9002839868166017318962) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 105012487553032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091565) (lf 972854491231846412) (lf 139104396091565) (lf 139104396091565)) (lf 3359055)) (node (node (lf 59926403964941) (lf 1135002771930857500) (lf 59926403964941) (lf 59926403964941)) (node (lf 2007251) (lf 134155384815652) (lf 2007251) (lf 2007251)) (node (lf 2023543) (lf 1044936275599491108) (lf 2023543) (lf 2023543)) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 837759150552727568) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1008926169741606940) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 1004410480452206634) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 1099008059235991588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723143) (lf 878304193461829676) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719529) (lf 981879284820557868) (lf 106115288719529) (lf 106115288719529)) (node (lf 876647) (lf 1004423675531460664) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 134152767569976) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 14362632278) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 117661569302606) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789404841) (lf 6789032397843495747592) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 9002920936257845018680) (lf 3309863) (lf 3309863))) (node (node (lf 8486322024707295297670) (lf 6715389541134645952528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941701) (lf 1004423672310235144) (lf 1941701) (lf 1941701)) (node (lf 16040911055) (lf 7969822179145682452492) (lf 16040911055) (lf 16040911055)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 1134996725959720976) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 774711502937882664) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 14966784056) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 8560118003799113007142) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784716) (lf 1135001675037114412) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001394393243) (lf 113261375242286) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925283) (lf 1062952873400983612) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 129755526299716) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 16912449603) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 15033368672) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 93467615510536) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 8117540273311982485564) (lf 3391803) (lf 3391803))) (node (node (lf 101166412513416) (lf 9664659472) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893165199) (lf 909804096918732812) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 1044926379994693668) (lf 17248952557) (lf 17248952557)) (lf 3506539))) (node (node (node (lf 11342520455) (lf 119857706909724) (lf 11342520455) (lf 11342520455)) (node (lf 1387172460931514418) (lf 119858042454056) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 15101305051) (lf 14967079004) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180221) (lf 118758665027626) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3691175943) (lf 1135007172595253302) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 8855301946572114755638) (lf 8389107771) (lf 8389107771)) (node (lf 15906709733) (lf 909835982755938374) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 120960775323736) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 1080983770423492698) (lf 1319057) (lf 1319057)) (node (lf 12027736546106338197510) (lf 1008926171352268890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 9002812823478508863496) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439)) (node (node (lf 129205167022219) (lf 1008898681950502940) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512451469747699730) (lf 122608700391460) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315731) (lf 15838576676) (lf 16846315731) (lf 16846315731)) (lf 3309941))) (node (node (node (lf 1155085) (lf 11274616867) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 111062620389426) (lf 1056891) (lf 1056891))) (node (node (lf 1777801) (lf 1135009371618508858) (lf 1777801) (lf 1777801)) (node (lf 139101174472877) (lf 12483231802) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638257831) (lf 1062972121162809418) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 7969876243231931924530) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 783705503086903312) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 860280996443275272) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 93467883945996) (lf 15906676909) (lf 15906676909)) (lf 3539279)) (node (node (lf 59927477723149) (lf 12885426204) (lf 59927477723149) (lf 59927477723149)) (node (lf 2007257) (lf 1004403883113906214) (lf 2007257) (lf 2007257)) (node (lf 7986798647) (lf 1044938474622779428) (lf 7986798647) (lf 7986798647)) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 927831143100301328) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 123153356161052) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248956297302) (lf 1004413778987139114) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615707) (lf 103365233573926) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 11543273516) (lf 11745239183) (lf 11745239183)) (node (lf 105565532897448) (lf 1135001672419835948) (lf 105565532897448) (lf 105565532897448)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 115461338054716) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 15033720928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 13825409102) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461608) (lf 801715503818375176) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326251) (lf 8707836081472738623544) (lf 3326251) (lf 3326251))) (node (node (lf 57727112241189) (lf 9297933711458680799248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941645) (lf 1062972116733624328) (lf 1941645) (lf 1941645)) (node (lf 1974385) (lf 7969840193544191967244) (lf 1974385) (lf 1974385)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 94568939094044) (lf 11208417415) (lf 11208417415)) (node (lf 133053390676130) (lf 100066832859176) (lf 133053390676130) (lf 133053390676130)) (node (lf 9224371956933029675210) (lf 13154902084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 8707709970787567370278) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 878304194132918326) (lf 9731956873) (lf 9731956873)) (node (lf 7010609527555859234970) (lf 131953073193006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 120959567364166) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 1008919577168183374) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 16912449656) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 9003056046445689634876) (lf 3408193) (lf 3408193))) (node (node (lf 1044936279962468488) (lf 981863891657768976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1843407) (lf 1062926485121916940) (lf 1843407) (lf 1843407)) (node (lf 7986913395) (lf 846770192460890148) (lf 7986913395) (lf 7986913395)) (lf 3342701))) (node (node (node (lf 5033271307) (lf 131952334995484) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 138549740404776) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 15839256684) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653501) (lf 134151828045866) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1761431) (lf 12483584058) (lf 1761431) (lf 1761431)) (node (lf 4362575901) (lf 123157516910646) (lf 4362575901) (lf 4362575901)) (node (lf 15906676933) (lf 1004423676470984774) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 127558113624156) (lf 3227913) (lf 3227913))) (node (node (lf 15101075617) (lf 1080987068958376032) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575865442498) (lf 1080987063925211232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507057873069) (lf 8707709954294892953608) (lf 132507057873069) (lf 132507057873069)) (lf 3293511)) (node (node (lf 8633913990596238000266) (lf 963864884028997660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16309248211) (lf 122609103093796) (lf 16309248211) (lf 16309248211)) (node (lf 2007157) (lf 972875381952888868) (lf 2007157) (lf 2007157)) (lf 3449251))) (node (node (node (lf 9887580933094851559428) (lf 981877088682983464) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 8264979109117012951084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313305) (lf 1044940128856637490) (lf 70925010313305) (lf 70925010313305)) (node (lf 974959) (lf 127555295051826) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730668) (lf 113262583201856) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577781927) (lf 1004423677276291154) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 9002983983354093436978) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 9663905808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 1004400582565707784) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 103363488743436) (lf 7584211047) (lf 7584211047)) (lf 3277139)) (node (node (lf 130304812884139) (lf 13825064988) (lf 130304812884139) (lf 130304812884139)) (node (lf 1098999269854691524) (lf 1004411579695415334) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577781975) (lf 990899676335603748) (lf 16577781975) (lf 16577781975)) (lf 107213926793251))))))
set_option maxRecDepth 524288 in
private def p28419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c112422b862608aa1dec47b077907660b681d883bb05b40ee41db82da076a21fc477087d0e1e19e838684f30c4413c427d862209f213fc31104fd0b1e18782c685830c3c16042bf861e0afa0cac16b032906460b58190832f05ac0cb41df82da077a11cc16f047108f60b7823ca08f0cfc1f1418f82d6063a1b2c33b06c9106623c8418882f11e420b441588f2105213bc31104ed09ee188827a847705bc11d423f82de08fa0f0c16d03c10d8e19d836286bf0cec1af436186760d82208c4790821104e23c8412864f0c341934329861a0ca2192c30d0649123e23a848e888f11dc223444388ee110a220c4770881111623b844486cf0cec1b3502782da409a25ec4bd208d3e5e23c8f969f8705bc7e14fa386223e8a2acc16b0ab141ce26c85ec844f063c0ca84fb044d41c66ec86411ba51c06380812aa0df12b42f647318fbe1cc2836c5910b751f5e3a987d6a0d7056419542218d4608840a34367808614041b35069814e028c00d434986620d22833c4af002a064a832c46d0d721212831c10d0136051a830c4d70a41417e0a7905d8f42047437ec7490df9412e0aa904aa0b718c4160448988da122282cc4f70a41162e2c6858b097d415e18880dd04ed41563cc87dd8fbe1f72829c4f70a394146343868f0cd5413e35d856f0cd9413623c8ad9208217fc20b504b88da1ae42428fd10639412619e8545097d411e257801503290b0e18782c2a08b14bc02e849f038e1eb438fc73b0e3d410e81f9041806e065281fc4ff09f61a8a81ec1f71acd40ee31882c29f8f1aec7e350398d7e0ca281bc4e5005e40d6289903380a21ecc370c7930dc140c60ab80fca05f037413e502d867613d41b14f8582d613dc0c847239f0a1c8a815c09104310b1618782c4a0530c3c31882c4a04f151403981dea04b1a9c2f2864a84530c4c11450239aee35fc0f68d8ea043131c289501f844a40762cc8595097d406e2018422a033059c02e81c8869707bc1a5432d8d8a0cb280bc4c70691405606f8414a0270c3c2e685d1058d3dee19a85311ef61c621a3c025068d1c660b3806103910d2e266852f0662059c02e802503921c641a547538f261d4a808c12d026e03f2807c4dd0cca17b2806c4ab095a18f256cc50115b11c6e18686c502be0ca238ac6bf0ce11bbe0a986b508da160c185809105421e543cd87f70f921bfc39187f50dde1f1c8048219016e02e42d385a90386139c016805d003a14bc26181c90e3a1c6c3c987d90daa1e9c38a800f093e05fc06985f502561a0c07f861d0589402e362815f065540262c1830b0122085a3e2c7eb0fda1f12803c6bf065540162c1854f0b4d400e356831aa00311b435a84869fff05741954ffd86620d1e26683469ff7135c7014ff9867611ec23c83669e8f01840e347278fca1c9a702ce0509a6133c7a34e059c06132c7024265861209927fbc021068e01347fac6dd0e993f3e1828fce9fe700841a34ff184d22b627f7c73d1fdb1fdc3914feb8f2e3fa63f686f69fcf05647f2c0df01f93f8e35a846d0b020ebc7f0c5a91f0a1dba7efc62d0c5612fa7eec53d0b39064e0b5819295b305ac56c4fdb861a0cb27ecc10508753f5e2c185a89fab160c0bc82189fa711b40aa8fcf090e3f463a2879d8f3e1e727e7c155063d3f3606e8159053203f27e5c62902120aa27e4c30f0c723f1e2c586a29f8b11dc187863b0d453f0e2ed823c9f83027c7dfc15d01911ee624f87b90aad3ef6277803106b13eee03784b1095e006a7dcc7090dbb1f9c36e4fb78186016a7dac02f00a11b3e3a6802f0d9e1b740284fb38c621a8a7d8c6bb0cd53ebe3dd870a9f5b06ac6f14fab8c82155a7d4c6cb0e951ee63dc87e50f453e9e15981469f4b0d1c2ab8fa18e9e1eee3ec87ba8183030404747199f421c627d1c60301ca09ea7cec0651f391d8e3b18fa18fca1d2a7cfc7630fca1c1a0bac02502ce079c26a81749f3b018c7cdc0ef01ce051a7ccc5d90c7608fa7cbc60301ca10527cac131025e08a434b827c9f2716441144f918c5e110a7c7c067011d156627b81b104de00fc0ca45558ab2124c2aa4f8d81e23e2e07481469f1314b42ab4eef8626089a33ac47b0b360ef2339c6730d0a19d23afc16f1ddd1c5e38b87930ebd3dde7bb87189f0f1a0c2d487f51f0b1fdc3e147578fca1d8a365c6cb0ead3e0e3f287189f031d643b24e6b81be051a3bfc52f0a5a39aa369c6d30efd1ebe36787ae9eff144c24c85e68eb31b3c3ac4f7d8ece1f643be4f7b86e21b5c38e4f798ec63dde3f287b88ed71aa42d442238626088a36bc6d70ed51c4e3f287129eeb1f6438d4f7389ce144a7b8c79b1edf1f243774f6d81c6006a7b5c0e100353da606d801a86570c341954f67812202e256cc0430329291639a87f70fd10c76182831c947b28f41488283051e291251eca3d15b20a145284a3d850e0a4c51e4f659aee07d472e4f639ace375c0f78dbc9deb07d46c84eef8ba208f26f1c16302e937760b584ad046e065a6edcddb1dde37746fd82431de9376e6ed824f048209346f14f619ec2093c1268dd89bbb09141288ddc9ebf371c1258e729ddf3d7c6edceef0492094c6ed4eef9be6091c7774f619b8a094c74b4f5f9bca3bac1258f0a9ebb1a343458f5b807600fc0a3434586620d127acc1f703da35da7abc1ed03e636f27aac1550635) (ReplayFast.packedGroup 6 0x455a8b0c6fd023d457e37d8738a1131164844515d88c642227ecc54f0d5641d4831879b0cfa3f6237bc4510ded456e0e68eeea2b31ebc3d25157830208a409f827ca2ab0f6c7cb51538a02010c1b24107820e0aa2883c2f1220d45460e5908d815642328a7c6d50e3940de2a69036a29b1ebc3a6514b806a006a8a4d04d0909451e27e8364a16f18bc85b51459fd2047a8a1c155214143460ee81d90a8a43423c4c7890f2d450618e811f227f1bec3a2513d812602da89dd0f1069144e6361906aa26f04c419551358d863ffa87fc10321fd44ce2c18fd50e46169a87fc2db21fd44c602a801aa00f0574803512f84e608f23b8c7890ee144b63e185a6a243160c04887950f363fb47b787c72012448405b512b8d0e1a3c33851298bf61a8a893c589075917562ea86a2a24b1b0c19551238b12085a890c1ef0b4d447e289911d8f5e1c2288dd077074544663a2879d091118e631c82c4a22f0f6c221868f0829445604885832009444e0e590d7027240a2888c2e70d5a0c72887c091016d4436228910b8d56121a884c6bf20d5441e83581cb0d0a1a24162813921ad44163cd87c71ede1e547f680910b063f5c3ef81a50171440e17390caa2031a4416250ff8c420aaa87ec53b03b539ae23c8e6aa1f71ab487cc31d0c9a43de3e0873ea1eb140c83650f388563f9284cd0990b4d418e35a906320e9165611182290b2a077a85ec62f217943c63888754a1df056c24750ed9ed609f2875c099075d43a622890a2a197053486550e78d861fca872c63b088d1fce0ac87f28203040408e50a3829e01f483a90a30f36049c7b780b68ad715ac25f50e380b243860ab80c8a1bf037413d50dd8d8a057c3f950db8122436618e90ab016d43562c190d4a1af072c77750d5a15e434e3e685a6a1a3043c22247f3853a3f6a37ec6fd0fe5042608486290555433e08f9081016d43362f4866aa197114485050c9821210ea863c037032543167d48356a187418c24350c189ee064a85fd0ab063942f61ed843ea17716041d650b9820a113c30f843aa16f0ddc22250b59f5e155a851c14f214542ce1bb90b1821e18ec22245ab8d2e105a2d2c5ab0cf21692857c14d215b1adc18e50ab8de21d12854c09f1ddd429e35c831ca14b15cc2f5866aa14741d47f5811ea1431ae418e909f9fa2121a84ec4d90a41426e3e385a88f9b1d1c3e65099a122122284bc03500b542562c085a8a127121c848c79d0f95423e2c88eeea11b166c777508b82b64222841c42d02b6420a844c42d091d421e2c48218a10b136c27a8520a107118c24746f381721bcc2d450819ede1be283fc6d30ea141f6178823ea0f7187c21c47c58f8a193283cc13f01f9418e326904d8f821e5a822d0751ee202e2821c1a51ba90cb6186832ca07b0d243a987028e0b1c7c3824035806600d40a3502f8daa1c0a815c4d70a39407e0ac8fdaa02f04ac3d55005816e169c379c6f30f99400e04980b89fef37242688dd89fe71aac22884849fb31f1c2d34fd38b2208927e3c5db047d3eae32584cb0c991bbe18786ee84430c4c1104fa582ce41127cac3311f493dfe2628f7e844f05ac1134f7b862240ba7b3c313203d3d560b590429e8f0cc47fb47fd82d641323fdc6a920091fe62658faa8fef0c147e947f588ee418a3f6c021202d1fae3168fc68fcf01847bd47e583e640f23efc30b20551f6618290028fab0cc47f947c98a623d1a3cfc46f1fb11e4e0998f94863f0c1418f42178616085a0e4c1670391071e0b381c686eb0cd41ba478b82a23d9a243c46d090d0d4e199835286b30ccc1ac42678612099a0bfc16502fd05f60b2817c84330c2c10c4215861608521b8c33506e108d60b482348e930c147aa431b860a0c6a18cc30506310c5e182831686870cc41a143d7866e0f5a1aac33306a90d5e199835686b70ccc1ad43d3866e0f4a1eac33707a910ee237843a875b11cc1d646ff8e921bfa3a3c7490e8d1bce3a486f282571e7c09546fb8f3e1bea3bac79f0ee91cee3cf878a8de31e7c378400f8e76003a388c73b0e211ba639d86e88dc71cec37146d58f261b52373c7930dcd1f1e3e487c68ee71f243b9472d8fbe1cb23e0c7ed0fd51e263f687888e6f1fb439b472b8fda1caa390c7ed0e411ea63fb87a88db31fdc36c47878fee1e1a3b7c7f70edd1cd63fb87348e5f1fdc39747b78f821f523c8c7c10f211e163e087848f1f1f643c747678fb21d9a372c7d90dc91e0e3f387828f471f943d146c98fca1b223bcc7e50ef11a0e3fe86828f5b1fe434147ab8ff61a0a3d4c7f50d0514ce3db8532893f1ea424f47a78f4e127a3d2c7a5093d1e8e3d1849e8e0b1eb424f47038f56127a095c70302551bfe382812a8db31bfc095400f8db2003a36ac6d5001d1b46368800e8d9b1b3400746c98d92003a37bc14f08da121c3cb87ed0dee040c08e507787620e1a154c30705510aae18382aa887311bc21c43ab88e60eaa1d7c473075d0dbe19a836e86e70cd41b9436d866a0db21ecc33707b112162368484890711b4241506582aa419282dc30f20b53e4623b8f90a0730c3481c432d82be0cb2820c16b2081405623c9014a09305b4824503b861e40ea7fdc4db1ff53fc62808ff0a0eb054c8004fcf8d723f3a38cc5310e310f8e2ed83e29f3305bc7cc4fcb860e3f2a7dec3331f793e4e1898f92844b)) (q (ReplayFast.packedGroup 6 0x5348a04d0f819e17241ec4cb9a40e1eaa65ac52f0aad32ce18f8ca18e8e1f8a60cc7b30ea60d0a608c6b3063d2fc61a48fa10aa52ea683f83d6970f135c6504b85861e0c4c90d47f983ea378a370c52f0ff11b3e02f843106e506be0d7921d185d0e867d78552835f06bc1cc83a11fea2f1c5f88199035630621d0cff5074248345e384c91bc61c1c387870b0eae1b9c3dd86cf074206bc9068bc71fea13245d58389072a311c3708c5296ef02142278f888dc33e2429691a08d9f317c1cb81ae874306bc1a08bc717e21b841d08ba8835f1b3c0d78bab0dc32fc40f18c6b178e079c60641afa41a2f1c7fa84c917e248140d781ab1bc61c3c370875323ce3ed465c41afa41a2f1c7fa84c917e20c3c18883131822378c0d78199048e063c0c891e5170a00442558b8703c20d245bb874f0a5e1eec8f44c11a41a2f1c7fa84c90e1e1d4c1a48c3e8d9f1b3c61f4b9b98221c3a367c6cf241a2f1c7fa84c9173606ac87891e697371b3c9068bc71fea13245f88b9b1bc6066460cd1e516f12e6e5e38ff5099244ea0d7cbc71fea13246598bf11bc606640d791e517351b3e5e38bf106220c4c3678037032e12ac9098bc71fea13246598bf1035e317a367d20d187e2fc40f18c6b178e3fd426483490d9e2ddc0f4839f17351b3e3aa871117e2078c635920d178e3fd42648cb3240a06ac3678c19035e07a465a4ba997e2078c6358bc7175207a468743a187420e4490a8d0ea41b2f1c011802717560e6461f520180be0dc28f3cbc7003e0d227faccb318b53e067c083709a1f2fc40f18c6b187e317c60683a103ce2eaa671c1b301f9334e3208f948267050409980fc99670c445f883131f0a06c40a08133036647cc61f8bf106220c4c7c281b316f22f1c26a831117e20c4c7c281b3196613dc0cb8029033231fa659c02700422dba652c3f701f9013e01083491fea013a650c5b50a351c1629887050e3132763718fb498df3e0c0e44c6b861e0c4418981db24020762608c6e11f692f568f087230fbd2e86256819096fb12cc2f641af861e0c3490e81af17aa31bc90f824719a631ac65041af978e48845be8247048630445d08c9d035e0c3c18682fc835f009c90281ae993b009c9028665035f329464383490d9e2e140d791e497433044013920519c6327491181af1742320e0178c7fa41a0d22608c19923ca304468781ab17413046187830d182232cc635c66505f930460d58b7896fb48746418c7f182206640d591e516f930468eb830f061a078c8fa8c1103ca479c635522386220c3414f5221a43a092c617521f97aa092c637521d861e0c4411c521b80ce078290cc05d0101485e3d78510a42b1a54187869f06220c4c0f192130956151c0cb801103b1484e187831303c607a40ed8c0c8d9f007c3674cb5861e0c346f1824703c60be465a5211861e0c4c907c54500e60782906c7550dc601428acd1590a25482e29787a2a41314c41b84fb99f72378a903c473013204aa902c3110626480e2808043032d48062558011032d468602f91a1010947fe89f811ca3ef017c8fb51fd89ca0d4a8fdc03906c947e63a98348a3ef1c3c37380848aa31eec2a851ef861e0c4c8f751f5861e0c4c87e51f387ea03f28f8c6e50e1547be03381d8a3db13940178358a3d7172406783d6a3d30c3c18685570c7e0bf28f3c66505f54796188831323c700dc0c751e18b06169a8efc2e10fb1477618386210f51476e16b82e115e1476635b90d982a24362341c7470d05475e013834321e343c46f151d582da05ac11245d58bb217528e9c6210c99456e00d906922b547462f485eb2039473e0ad80df091e1a1c20b51278132449a8e6c6870d2e16ea8bcc44b0c3e1aac0a7910d05da45e28e5c15906494726016802100a2471e7fa8344a38b043c31d8442a2f71aac8bd51c38136027400d50aba1560c7a8e0c1030c420aa28dfc60104fd46f6355844b090d3d763448f5d045144f60a9913ca377054c24447ad88a2047a39bc7370f5946e60d38dd4a36f13541a451b5a09a193a8d9cdd703523b928d8cd3b1d2606ac6e245a38f321e6c3ee87c70c3619fc2d151af80ce05b400d42ab829e0aaa54cd1ab15323cac30a91ad9b1a07d46ea4f2b9afa07d46e24a999dca185474a49e593ca3ca43098f5293cb183c30a8f2a93c3278454c844d13c92786225845113c142562869094a357374476d81f51b1146a62a7864ea34f039420c50c385b6430a8d2c61f21853bd66ec8ef51dd1468e2f88618a343113c1b9512f9bba44ba3ebc4d106921f5c2f3519f83ce2f1a8cecdc71afe079c727517181b245c28cdc51b0379466611c8ddaa2bf14ec0ee50a782aa429a864c629219144b60a890090d6e3fb439e831e8557040c314844d0556457c08f45258f5244b2291c523094214928cbc09302963dc68868f71016d465605381890451464e1ed8414a32313742f6518f8b3645ca8c6c54303bd462e30f864ca313092c6a751878d1e3e6413d47738ee61e6a8c2c5fd047d460e1178fcaa30308bc154517f81ca105a8bec0df082d45ee2429179a09a192a861c6ab218545de8348228a2eb0cfc19e8440a2e702ac11451718bf209928b7c37f22db04342225169a2d245ae7b480fca2d3015c00d51678d52052c2a7807d20091dde37f8776a2cb10a420b5163852e3f6c8abc6870d12) (ReplayFast.packedGroup 6 0x1b263ba83ac8a6703dc1b542c58b0a0e8c2a482c48a1f126c24b922889030f441a886c8886b315c040836b1886009462e84c706921d2c3bc849b08620f64004843517de120407b8ba289031d543718025090110d624d8c5706d6310c0128c5d098e0d243a5877908620f64004843501ee143c23b8b308a1f131c1a487550dc6184407c8b83090306ac028443598ae0dac62e843108ee2cc4308843381f22f42006c431066a1b3c3b486d70da61c0c00683d8880b11e423d84e709ca0f8e5fe836719750ea619a817f019e1b421b5cc57010231742878cbf19aa331c307840507522ff41b58bfd028611e434c847712b20ffc1f18c7104fe03d4574825d19110dae27381650c1e131419a843119861c7c1b585bd0f4a1ebc289819f17ad0ea666a8cc70c1e2dac23c847b06ce32ec23a847908d611dc23d83a8880b317466a8cc70c1e2dac23a847908d611dc23d8b8b003a14cc5fe836719760ea658f8b3716622ca41d483a7090211fc21a8433080e101480b4533998e335430784c509ce14ca287c08118ae3174507850f0c1e3142506c02f09ca131c23a847b247602bc027450f804a131c1a4874d0f5e28342874b6988f211ec603836719b9283e62e8a0f09ce13943894a0f98ba342c01284c706921d343d787550dc6143c30a8c9f07fe1c7c2568a0f17de03d45d18a1783563ed2507c47908f60d7c6724a0d89ce139438983ff08f211dc23d833f07c628341b38c7304962f6a506cbf504962f0a389c47908f6302c1b38ce48a1f0094263833108f211dc2878cf906921d2c3ab871307fe0cfc1f18c8502d21e8c598836b88ea11ec1b58b49089a283238fc47908ee411a389c47908ee126c2de86cf208e3412287c025098e0d243a587510f6e0ffc263833108f211dc19f83e3208e16f425984a50bce18fc32086450e26058c12587a3190231d463685311826143c0ff91f88e27131c1988bdf17da2f345e981690a1e1e8c2cf85310af607fc5e24533805a069481a44558a7615ea162c3ad0eea14ca0bfc4311a1d02061fe817f18ba0ff41f783f70102115402e8167058a341c67f8cf119960cdc29884c7004a0d243a587551f061de4389926318fa033c2e483d7001e1e8c201802909c63fe466f4713854240640f38be8858b31741fe83ef07ee020422a805d02ce04f4349871319d233b465f84c7004a0d243a587550ef21c7c24d8a0f058a31d2507c3ef19d20cdc1fb8ced08f211ec06783d7001e100c014836119b11c7e3bc8f83066e01740b3871f24c631d406785c907ae003c3d184030052138c7fc8cd88e3f0a8480c81e717bd1c4e2988713198610c4367876d0ed21c7c3698d0f18e2498c150901903ce2f5a389c531098e1c0601283490e961d5c3678c4a88ab1a4c09e8c17183e308461384c7004a10c41a4874b0eaa1d3c3ab87790dd21eec6878455182630ac162c5d1047e403c162408187fa01dc04083a288ab017c29686cf06e611540fa8be288ab017c5bb417f80ee0e8a040c3ef07fa31740408bd717d22f8c5ef84c7004a0d24218805f0e961d543a887790dd21e446878bcd0ba208fc1568bd3022e0214175845481030fdc1f783fd18ba11dc264802302fe02040ff8c570e260d243aa87111bc606a40d58c4b18921c04545471388ee330c65f8431151502061fe83ef07ee05fc23c84770102331c6618cbf1996328c2188117142e283a040c02309920d2401184c90e961d543ab87790dd21c446f181a9033e06ac5b4805f010a1c4c6588cab086202025b4cca9048e2da2380c4310e0102062ef8d0f01022da66018c8f18ea1456134875e8103343c02f836f010a0dcc040849b0296024c1ec80cb019a1454389c1170e032e5c07a8c968a2b11ac5b482570e561c020bfc023099211e423d81f10a2a328c6588cad195632a421883490e961c4c3ab87790d9e343c24b849b18da0f641e9875f0012100c12d8ca706ce05fc5fc451583c6132429d84dd08ea11e423b86650af6167c6218c4b1892314462b834908621d345968b230f5e05c420e851486af00c427783568da31b4c3685273a0aa186a938c7631ff949be01c8ff8a4db14b4218836ca4d711e423d9244942f11d423b8a17083a286a370c1ef0dc149a615082fca4cf11dc23d926580e615141c352638ba208fa04bc011011d025604a80970d91498623c8477248d497e23c847708f60d7c1b084ab00220e1a92ec19d2391448e04c9122a4b715b41e64b0d9fb62c3292cc14f2496121a92bc47908ee112c2288a0ea4ab1084929c7830e99494635b858102a2493e84d831ea49b1ad483a924ba12216a239bc6290e6e460a84dd09b0e85492687b864aa3f3167c2bd47b3a3f21eca923c33f07c5491601c83608c9f1aac32752438c76043c16250f98d5a187c87c52418a5a2fc62668bf0a47f05ac0dc4fb38d763eca91ec29b04f948ee26383cd0b3e0d0c91cd14d0a2148de26392358c2a068c289417d806205f2919c4f7241905fe0cf817ea463126c1ec522f855a409a916c2ad245709a411c522987ae00241ac52278c5e10fa912d11d1bc5485602f9214a447139490fc02f06ad48562968370a42714bc0f79018a41b09a40ca52058c6219b28f4c4e50a25479e134823ca34f180c8d34d198046007c68c51a1839e042c15f5141a0fe0d2289dc027236d43c635c84869feb))) (q (q (ReplayFast.packedGroup 6 0x418e82a8488a07b3ff47d08ccaa06b027c1114ff9825a04e4064405380421d5437180529fdf00e41b14fd5a4720d227d9c29b04790ea60a78f5c82d305a41d44337898e0cda382c3350e093eb68ea915a9f4b07bc7d24f958972006a7c4c4cd1f292eee0a88bba822f017408b43d189960f427aec44b23493d5626a91d697ab160c5ea4d19807e44ba687d1ad1dc9341e35491a88f5b053c3d64cff8d6e435267dc15121b51bde16b86f699ef47947aa4cf1899a0d0a5cfc14f173d2cc62268b308ff3008c3fc4cdf861e3eca669c4e7246d33460128348999713347c44cbf8616481a658c0a71eb932b623490a4995705448874ca985de43a2653c1532141328e1858fd4983f07bc60f4c9f8d863f6a5e9c0e117a5326e17190ae86d7007c1b54c9781ba48f263ec0271a3131b621591ce98c70b6c8e04c49829a4442622c14f221930b623090b69857056c879434786620d1a3e4c1670f911d2635c8748984f309c61588f7059e219a615c2d105ce211a613c8db12220b6c4254c21898e1f5260fc05d0a5e071a60bc4d10691303e301917e9813136482c4c0389e213cc3514bfd88a2418a5fcc5f304c92fde0e592428ee7019c0318eee875f121c3b983ae97e712bc253851a97db01041b04be989f20d8a5efc03d028d2f4e0c2827c97a346c45e2c1ad23712f0e04983aa97770c5c7f787de80973ee40254b79835e06745bc4bb9a07e3d6c0ca4ba9827a04ec5d3c5d5047d2e7e22684848f4b10743d24b978f1e1df25c8c22f04ad2dde17b90068b27164c25f47f78d721fda5b6c0930b020eba5b5c15f0d8a123a5adc6890d2219aa3fac1570fea44c25a7c58124992cc608287ec963f053c08e4a1782a646f23f6c14f023d1e9635891a28c4f33e49338c2c8b9311d423b8b2d1406114459940b187fa02c2287c665060502c63d287b306661ddc2818c43098e003438183ef0a1e02c45dd8be51a1233ec63c8163004e172481e85270a5a189c67640b18a1e0fbc3d28c430a0600343d98333016203d450b8bcd17c61fb420185c9019e2ea250bc4c7004e0d243a587550ef21b8c50b8b9316fe283620191ea8fdb1fb45b9450f8a060fbc3d287b3001a310c287875f04d202c60588bbb17ca32540d4877708ea11ec506923b01862e52058c47908ee02c430a8c911762100c1c7839d1646323c2188c96816311e45948403177202c41ce8cfe95d3406c6254a0f8ba217b23d2c7a507e6310a3d2c0f90f4a30dc0d48bca8f4b1ecc26387a506861d5437180f716e600847da47a5898e009c1a487550dc603dc7da8b7a8a1f143c6038bc30f4a302c12880f917ed1e960a1869901f22fdc13e82430f491c0621892310d9d143e281850f17fa00341cc8ba68a1f1ecc20d8777098e2ba45e181630a1e30141f483ef1812283c058450f8666100c1a4874b0d961de428783590f4600bc2e185c916ea302c3808bf496331b643ca848695d3009c5e14a2380020d22507cc0b0c1e301a040c47908f602023d9c47908f631141b38bf287c711e423d83e28eef139427187768f4b1d7c5fa4777988a11e423d835e8ec311e423d8c8b06ce2fda381c00d073e2eba380c1430d321d7c07a827c8daf1b8c3b046d188062d3a364c0270691189e23b847b00d20e1a305c1670986482a303c23d058d14ce67b84311a0512762998a22801b00345e5411783d6045c0424481a29a40821e8c6410bcd0cde3d99020801b003462e83d1066e499c2408023099212745cf836b0e1e1d4c3ea8606893b13249338481004612746f1870f0ea60d24303c38919a112760d480f519350cde24e852f001a499c1e8848100463174264833718960fb41f48c4307de315c6698c68866f058c2648023066e497c6224337866e14bc27283890716310c62b8f95069219043a5834b18d21e8c15092630b9230c2299cb5b089a2d8224ec00d24ce303a240c1f503ce30aa1e8c38d001b00345e5839b0046317426481631892318c0fa84810a5a0fa41fc83fb07a112063fc836b03522dec07a8c36886b0fec634440588062ca21e8c3350e0e1c3c3a983491986335420285c30f450dae2648fac822b14ec0ef408197860d9c5ed407f8b3e0f32006cc570162315c040807f022a0fb462e83f506d613143078cfb0b8631741e88b6909ce00321e8c4e5001b003429683971a110dae23a84771a1634142188b2d08f211dc20e8b22858b0b14308860f19290b166858615193d045662e8cf9016218443078c8f01f233b2058c47508ee02565988b37089a282203fcc57010231741b583e718860cc4263802500fe02546748cf90b860d243a580b10f46058c5ef40b188f211ec27384e518060d9c66c409598ba131c1f3870080ff0dac03f83e7189501fe24d8c5701020dac621802518ba131c23583490e961d543bc86e9086a2db467c8533172202541ec800b0012032c06682c50b0a01fc05980b1009e06ac5ef40b38eee0eb203fc025022a02cc03f42c588ee11ec58c4095804a131c1a4874b0d9611e423d8095244633641b38c03034a472204ac62716da009426383490e961d5424e8331083611ac303860b07a2120404a805d0589182e23a84791649120623c847b07a212040078cd9005a0d9c60142c580ee0b12303c5850c4e009426383490ea21edc24d844b0bce181c30587a90f561e5436481230911) (ReplayFast.packedGroup 6 0x13ec0c850938d6a424c2d347cd8f9a4c4a6d8cdb11a754c8e54087f715194c365158a370516289a904cf6303d23d92817d02f1dc942b60f781f71b7d40be6a681ab1bad3d4e86d90309c6f293451682e313a536de3e690ac9ab3426458247cd8f9a4c32699c061241134be018902e94e705b4103428d852a0a345394d2d834e34b2694c4c91ea5346e6db8d2f1a52346c0d18d209a5f34bc0d4819b1a6534be6978d589b6f36c40d681a1034e36da6d8ce371b6206946f74e378356067471b5321899a131c7094f458992133c26a8f44a08713ec0c94d2f833e34ba7fbcff709a6135475c4e3d9cae07a476d4d319bee352c6988d1c9bef37dc8218dac9bef06ac0ce8e269abb352c0d48d1c9a6306ac0cf8d2c9a4737dc6ae8d23033e34c26fbce3d1bee06946d94e3d833a06ac71e531f9a9a34740f48d36a63b351c711931b833a37427eecd471ba206ac76c47d594ba296420e8a5487770eec7ee405380a61f5298cc1f5216942be2668e049cbb397485753179baa396c0f48ee49eaf39440f48dc89cbb3d5c72e81e51bad4c560f58f591cb942be7278ea703d2371a84dc6b7213642ba733ce6705c60b3c53e4e6793ba0b344fa4da19b42399c0f38df8963f04142268b1ea3e3362476c8dd11cae13248f853138d6e0c7a988ceb11eaa3742987cd8d0c223642986c6b70b4d424617183168b4b42442d25119a2323f3a985ce8f1db2184476e50998d6a4262984c1550d7212247e890a6a60f1bec08c51f183ce47c295dd05b257640ea982c61f020a113c21c52a589ba283a831d29b08524a925fcc6b1083a418c3d242a9826e04fc03a8f68824b2fe409282a8a09b413481253038ae24b92980c16d04094bfe2b8820c948b291487f51df825e0caa8d1c5e50d4e054414891df194332848d14adb850e2b6a97ec155091115d62ba84bea5f707040dc8057032d021e35885f1083a021a22dc45b0cd52a9e1418aa6a5f317cc1459236a4fb00c493e43af8d560eba97ac14d25e94b1e2d692c69f733ee402852f78a5a1ee297ac2df246d4bce16b89f4a19b1a4434490cca5e30b54578514988a24522977c1cf00e94bb625884b70b392c3e35886b3161d48de3599236a5d7027402252e98a7e0782973c4d925514a8627c835ea1b704bc86d4f9597a63e5294ed2a12539243e48785e512254b960b68208a5c724c4490841d12314b861488ae29573107455c52d9883a2c02090c14f02414b1e26b92a8a27f17ac5ad431b829a0b7c18d913f023127be16f82e113dd44be34f86910d3a1a2496c406580ca018c0a3421f8d3e1a7410e821f225d3e9e34f869d258e4a547d352df855e08e296ec03d06c545c61179170a5b701bc0a352d9a07e065a96bcb3b083a2c9a96ac23f04fd4b4e3088f4ea5a305b40b789032486236a967c45d087d291652291d2a59b034413f52cb820a04aa13cc61f089e041413c52c988ba4712963c53f03b54b1618182c2a587228444e84bea5831dd43a251a589f2469295fc01306c50c6e0a682df06354af60b581b6a4ff0a4493f46fd895a12cc2ce4279823a1bf481240e184f609e40708192a577042c0ee50a58bd21a44344856d21494ace3488697046e4acc13f52b985be2a021eec3dd08294ade096832aa56b15b433544858d4e053c24252b3826e0b1a958c3df06ee10fa957c5350af54ab60b5816f04f1121617684510bca19ec24252ab89e21472954c4f10a35164e2cb8592a53710a494d52a788ce19ba952d2a1097d45fe8bf8fef18554a8e20a841101c60d8a950c33f067610428b1c16f067e176c25f4793852e458c0c08792916b22cc45a84be915b22ac45684bea53f05b40b59034a53b3db420b529b87ba405294bc5e50d624a5a4bec14f12f919de230844484ab08bc2f982550cee1ca4092929a8cef0954394872b0e6a1f6c15486770c2d4a6e3978bf8a2cb037c8b2529981be10a48c95297890619ee3cc87970fba1f0430c867b20494a5603581dca29345248e95293855a076a948c6b109114a3e072827ea51b1ac42f291b49a0f0ba468351b588a2311417691b49a0f1794683473786121cda82fd05f090d193e3e0864ea51704b4221528982b64a1e1cd848ea0cb114417390648dbb04dc13f46cd8dba1b3284fc6b9213e1d22942c7c10fb54a0e35a8488a50310b4232848ea25f44bc0a3527f85be419293ec4ef06b549ee072827c8aa31544385417d89de05f290cc14d0fb30b9c3ec51f1804648648f88de2a31704148b0918a9f3f3e7c1b950f387b647127f5c42d21e5341e2288c45209a341a090c451188a3fac09046f78d561bda810c363014e088a60ccc19204149e601f8194a4ef019404752759f8e09fa939c10b0601497e230866aa487043c163523d8086064a8dcc03f237148ee34487f2a46f0c6c650861aa25f04e48978222a463043c1805229855e08fa905c45d07b60ffa903c22f17f147e635385e50c31475e1168254a39f15640a3510da21a29e41418a82a3830a742914fa19f423ff28dcc26f032946a60108f88a1ab055486a51a5876a010c1b1517f885645f28adc02f009d44be159806f0b29444615981dea21b0a1c1488a72a1e7118c5b550e985e608fa86dc13f019141968328fd10e91435635c91190e9142de0ae8fdaa14b11a43354087a4e61222041c0870006020a850c0392059)) (q (ReplayFast.packedGroup 6 0x10a480a47d98a860ad40f0464f88a21f64173864f0e7d14de29a85370d454f86128824d1e794a062bb8565097d485e3438fdaa03b407425f853b1ddd3d1629a853b21512916355845114892df62518b7c9c07463419186a29c033d149408e0309863802384c709092e485a9efc6892151481635f92049be7009426384e71fa9263e6f7860f1be526364c7828b13194f761068067040d4f6e2b78206a7b33f1c7d153d7829e1134243529182a64a429eac56d27a71aec83653d1861217cc3d5531581ba49e2811c2c9262a408a3f2c7e51bae07c46c7528f8c064a3a240c48118414f3e23286bd091d48d62739234a6f70ec49b8475da6f61d7236bc6d71f694f3625684a50a354f2e0ca8f8500763bba9e4c3b106c52e6e1b581ab17354b2e36592229ef3024c0a6830508e64c4c928874525961d0c3e387450eea1bc435b81511966160404984c3075a02dc296807d00f2155c7bc837281770544171807d0175462e14e91ca9eef3ddc38c500182060b6c08f4789889e462a21cc14f089a40043c48438a78f08bc775512988f244a2964c52120d9474e25684a50a413e9617b91248bef0f6c96445f58e6a1144310810321fe0b6c8ee91d31f561eb42fa85f71f494f16180832a8547393473882a31d094f0e3568105089e3fd221dc4870f1210ea7f1c0931fc54f060d081a50c354efe36183268e2b18c438a53bd85ee4dd29ddd371181d40ae8d1902aa7731b0c85b404f898e013a2ccc09f206a3bbc0a3859924f14ede1758fd88b4b169483a52db85ae04920ecc1d900d64b6a9dac19b033a34ea696cd2d1c39492e35a924b1945448635a912119454ece34b904304f94ec625884a90a354ebe25784a70a394eb625884a90a394eae25584a30a354d3e0b6934ea753303c7b190aca74f0c4c36085910d454e962c585ba9753133c1d087f8857b037418886a304fe0af45d453a3851205e470e51ed9fb61b0c2914d2f82ca34ba88ec47908f64e7a5c8c40323d90f662e183d88e5313240d5836b223a47a2092c287045e18842f281250e522e42397c6c30b7504963978735024945ee228814f22f54e866518fd126254e7e27a835ea73b043400d5161a2c2192a9cdc1b30a454e660ae8324a72f136428d539587d2405287bc687202918ce87b831c870718cc25f838308894e2e087863b05854a8e19e84dd27150f8631983e1097e0df421f43e187c217ec95152cf86fa4b3a9c9c139088d439608790e4a723117c91346338c6618dc25f538f89a233429c6c4f30bf612fa001c47308de000a9c5c539097d4e263b1834880c311cc23780610a620dd23c6d37d0f1a4e123d8c7850f61000e3ad86cb0ece1d2c1b7800306914de6239846f26f131569c28c54a70f11bc23885c307a52e5e23784710b864e145cb83d2a70b11bc2369382a70311bc23885c327023ff29c1c64108a54e0683f83d2a6ff1e143ae537d88e611bc296836ca3fb11cc23891fca6f71e14210537980be0dba3c6c7570f194dde0178354a6eb1afc193509f80aa40c21b9c52d06e515ae0aa909e8abf157c2b5537180864dc27adcf5b032d4dce22b9354a6e314041b1536f95261794548536d8bfe105a8c6c2b523194d962c88f9326ca08929b5c4ab094614829b4c5d50475473e8e78f928baf175c2e986a2a6cf17ec35185d708314d9605181dea6c740b427a92dd00863e4a2e6c4f70329172e2e685cb0d454d860d89058994305443598ca1063d4d7e0a582ef00fa047a958c6332561446631882c6a1570544843c2e50639325604c90869927325464981469faf16240bc87de9c4f135c28d457582aa44622b1c5630ae932ce2c085a684cb054485580b8846308c41324ca38d6a46ea3d2c6b1052232cc3d247238a1a1abc0488fd70e46328a706ce0d1c4e06a40d18daca6bb13f4351535b9806146a9acc51b247d4d1e9a18522a3b7476c9a353579d223a543208e96a6ab2dac07c832ca6a7454c114859b25414cee5408a91151e28b44cd933b150d4d468ea801b20d200dc114534f82d608aa9a6c1511b6d4d2e19e83390745295652a8a5ea693054418e534796160b2c57c5345a15602da8cdc16b096212a48cd5343836e13dc28d52bf89624afa85fd0bf15020b8454950bf85ba0bac58540bba17e02ea9a0c09323b14cfe44e88a100354cf625692dca677143492851a3894212ac2bd4e0d9d2638346e24a5594aa29744c891a314994ce617b9108a66f1a4434285baa66b11a4339527581ca303c7cb8f6324e94cce06e827e9fbf145c28c8fdea66302c462e50d38d6e434c18c525989ea147a5b0c1b10a452d5635a9258943b2d545b0844f1439275e535844f13ad4c8659c8b0505ce281294dcd8d03ce396a940c4d5264142be2a490ae87bb17ec1ee4b0f8d5e2c3a93dc15b250143ae2c490eaa47b008460b47f9899e1fe2899c5fb253542b6301927a9ec7140491e40b388e602ca78ec30b2265389e713819b1ba938d678e8deb033e38d2722cb35165e11345034e0d833e38726dace0d0352068c6da4e0d9c1a066c7224da1a616184c30a8ee69ad735ac6d04f599ec648247b281e71b1d35e6061820c9ad73d648568d6b03d235e2856c1f521594cbe03782b902214cb66e88ed9033e388a821c03720854cae09b8442a653114c993c78f0e9d2926082810314914c9604f80c889f7) (ReplayFast.packedGroup 6 0x25cc1439206874f0c2412d91070296005425786ff01a203641d3819508ce1e7c47392db12991e7e19d833f0a1710a42094467802a129c257889100b61484698441981b2034480582c90832239c092894c88330cec19f842b08250e9e21c841906760cfc86e87f3074e252a21cc33b067e253c1d387f288330cec19f87f30d0e106437b88e6874f1a1c20c411f91420064047827927f6047c1e383a7087225ac442443980fa24548cb8938874f439c08fc27900fa0064047814b08924fec25384b50af610e408f8d8f0a9e252404980b71ede1e6c83a90dd12cd047e03e833d067e25144b782ef023e255c87283a7232e257a08fc14b020a047c7f48797142e43744af443984f2006404784a7096a15ec03e84391ace363c2a78171112110e64b58888860f2404110879f04f2119c25e86bf27f61fcc35f906b0c7e112416482f30f56118418388b112ae251403e913d065f4204598430788da052c19786b5214641d43ff88a31152225c4368795012616045a781050c520c1c3d490930a16141c3b884390b8e4bda3d5c14b0972129c25a84af115a2504477807d0126040c86745a78d7e407a25ec019096a12f464f93bf02620bcc0ef908e897b1afc25c8019096a12f43c9823d2076077c2d3908f0cd244da25ec6bf003212d419e833f097a0cac179865903be501c9c9908e897b16441898131026a50247c986a304e212f23cfd33912011cde46791a712950e9e362815f278909e613c8463105909e62248015095e0cec19f8809029e09e441886c30e6e441c40c83a70f3e41b428187ab10724ef417b8281224a04c47c981b1032a469c412808710691eae88386f710311e7e0a785490ade430c41c473784f220c43618019096a2044047873703be423c098832b1eb219a4180473784f220c436187370f2e41ac40482f3188a20e239bc80910220ba419f833d21ca20a4082814f08924fda2fac2f3221109e613c8834874f0cf419f861d0c4218a441c88290d7e0bdc95b844684f309e440c83070d6a1124404814f27f6208424387970f823fa43ce87950b0211cc107832f074e20343c988150bea17cc41c87ab08c218a441442798d6a1124404814f27f62084243879d0b0211cc13c83a7101a1e4c9e88814874f14345aa4279867e0cf487288290c3e11a441c4221920208843cf93f1102a09e441a85f30f3e0f1c41686b127f6208423984b906760cf4a0288091052113489c82c921d20bcc40c822f0e6e3bec1d38efc84f31e7c361906b107220d43cf83c7105a0cf419f82c90f5a43944148809029e09e23d6c2c9102a049440c479fa7f64d541e645a7a0da06c49b24409a816259a110c9010812006404788590f3e08849fd83cd094e12bc3618571259108862048019011e21643cf9107097212d480583c703fa0bdc2d381110c7a088443e479fa1ba441c03b879f12ba1eb499c88f88f5b31143cb8fe9127a1eb4598940292bb1e4c0a586f705aa25742268b310dea3fa439a87972306121c35888d492bb0cf419f933912ba1fcc522c685087d24f6164918a8f3f1e4c0a5910700ee23bc467933912ce1e7c80086f50e6a234e1178c6290b30064204808f10b2441c3c988451092219499c92db10d121669fd8409094e12bc1cf88590d864b2242cc83d002a129c257885907991026204885090b30cb414c805b0a3e12f4698440991a621f49a588d3002a12bc20485b500b634c49f881948813052c42c934b0a92234c9fd84b9094e006425a857b220e29140ff85a70c7a04441109415127a1022110c015094e12bc23a832d02be1b1402d851f1a6206548dc82208b4f0cf419f9175087e04e43488eee8813052c19d833f1282259c47784730126160435483070206169c3e587c30eea04ac8ee8b6d01a217bc20493f8948b402ca088a44927b503c4728949127a0b6c7ae4a45829608140e18a44a82b25bc47986f712bd504619e833f22ea10fc096868506552916a088a45281e25bc37b88f2a81f1604a074a4591ca252416d8a44a823259ca0082ed1d45503e8498451281711344ae485991a64d2c2bc94050972502c33290e910b2503c4549411282739f4771824b1ba5504625c84a7096a12bc22693551159503e03e940d9b2235ec1258d6690b30cf419f8841107a21640b88dd31b9a10c46e7540ba69615b49fd900b0799502600c84b50d2218c40ef8eeea80f005400c84b5095e4d940ef8111032a423c0988145027e3f6c110c2710441501619e833f244d500e47580ff22e925ae03e81711acd234e19c833d0746234c87384a7096a500a469d4050f26441ca03934b0ae2234c479896f25b625aaa03c579269550169fd859f21ba0f32a01c57b0d7e1fca81dc6bf05e64adc81d479fa20e1e7aa00d401089e11444a9540190ba112c42c479f8f261e7c424884525b621923cfc45111de233c96d89628ee342ec3b8879ea7ff037c209490f921e45e29fec199002a016a9c8c33d067e4e429fdc59b06760cf405583bca7f310644a54675815619d26efc2531bbd4176081814f0d62107482e8b9ea7ef3fa408e53f594560a4451b53f387620e8a9f8c1590d864fbe14c8fdaa4630f049b8500da4620adc8065065a0ca274a9f6c29920ad4fae7ac886aa5df042c97753e993a61bdc52349cf939e276c96d89cca7cf291c96d8a5ea7cb053c226905ea7c7)))) (q (q (q (ReplayFast.packedGroup 6 0x53c226810502350cfe2b683a2867739346e281e91d290c1e18389388657054c89043078972129c2f68825060e078c2338737085a2484241832b129a17e446a833f12b2112c19d890105c2412a195c7370be217cc463832b0f421d1c25e890106770a6419d44bd85c20a443a44483860e20940f18467085a248425c84a70bda24c439987e10f3a0cae355882525fa120c62292911202112425e885527320cec178832a867f0cf419f90e511ea1bdc4324733904a47e41408291050e2404462833b8972049483e91ca860f0c1c17682eb10810c1e25c84a70bda0c1c00c84b5067604740ee80f706720cfc1ff839b10890c1e19d8901023a12e425385ed109a2094399883d10ba0fc418381c1067a0cfc83389311ef6346c3478885087e179442c4307904a00542578197037a346c183485d904a03e4399483d894e12bc29090e70a350c1e41e8307110921664128881107a187c8bd433b862a12e425385ed109a0cf419f833b21ca08fc17e8ddb08ba215619c833f081303e41ff433b88122094825896312a60cec14885e510324a148fc484d86720cfc216846307fd204635590ab1fa246ea39bc42910210cee19d833f0be217cc39b48498b1232e2422c8251012119a412c41b10224b8c19f841b104a0ce41ff84b9094e056c9e785ec907316046db482588c6209497148359eaa3712418cdc51eaa3a1a212c42524a60d12416c20d04120bc40f04829a3fe4d22412c41b102120860ce8d389033187c356864a902b017c01184d503ce14c41a48c6f0e95204619d833f27fd203603e8ff48fff1ffc6e848099c7a37423ffce5703ce36223f7c13d0d451f8e0fa8df48f57009c26a914102fd1e7e3b1921488cf119c6e887330972006419c833d067e1e7c31f846907fe197433280f501de0e8c0618fdb011e240417a823f06721eac78682431ded1eae7aa913b051e1d3c3f18f1f0f76332a3cfc7330972129c2f680f509720ce419e87ab04a2090c77f8f4b1e8208fc89d82a1055a1d2c3cf8e6e8f5712e419c833d0f5a3c3411f913b05420ab43a58f830f551eb6776824b1e411eae78887191cc9119e6e884b9094e0ce42338f2d22761d3c3dd87ab0f5a17b23f4cf99087d1eb619f8f35067a3ccc19c8f2d0c7e4e442348ccb1e6e3cec218857911511eae79e873304a203d478244679ba2119c129824d0e660fec3d644679ba212e42538019096a12bc19e824d0fde44ec3a58f830f56210423382d505be4e4408e8901115207745b588ad089a3d2438c8e6c8f57374412687ef1eaa0ce419e87e9011a0e8c2bc87ab10a11fbe399833901ea3c323f4d3fd0e651f8e399833d0fc51bbe88286ee8fc703d478847ad81ea3c821d0c01f099e0e846f147ab85da24e23cfcf830e311ce61fd83a28e670ce419d8d470e66066475880211d7a471c7da4733894e21f46e8931b0356388c82c8ed88de713546f145959f520d22285c0df0a1512f62288808888f15249044307912221c44468221850e12120aec08d0409047608e830702ba213419f833d088e439448289130442243c4844447823a0f2408e830702ba2374489884d0dee2422195c84910d24b6c422415d89720574883823f013e005425781250656065481a82290d123ffc85b81fd01ea3f02195c09f0fe6462c871868903fa42a20aec15d21ce0a7402c8bf30381057619590a9013e08a4223815d002a12bc0ca848b85320494156832488135004204886888cf0bb417488b88657027c0ae869d06261a2485b84470656119c1598f8a88cf1a2485b809f0626005425782232476089c9068124888f057400c84b50602077c9ef832a860f04744809391200e0bcc00c84b516ee077c854869d013e165435f90b702ba0c4c2578111028e1fcc8dc42218792047208fc469074504764808221023a0c1c08f43a78a5a34ba183c30727f6096c00a84af074e0654223832d0799111e41e93af087303d469843a7853a12e412d823d0892006425a83a710d240ec9ba93bd0cd2077c4208419811e3d621d3c32d10ba0cfc0ac8fdb064a1a1c43282c9050e4a5c20d841d202a2152183c25b060e439c41e4307802a12bc0cc81951f260f1c42e8131224a0b2464f8281027e11244328307252e21a499c84bc860f0cec19f841b083a104c42a42798d5e09e208fc11d1202047c11042798126160428686f2823f09e408f84b906760cfc4228159234e1e4c14c8c9f10aa20f41839107047e0492183c86110d2112425384b506760cfc420857b05d605c42a78fd91c0e382442e84030916383a08fc6bf108a05649f7411d92020884183811f220e09e49fd811d0126252447283a725b6251a08ec11f220e09e4224811d074f112425c823f024a235446c88bf0d4e179431082db0c961fc43ce845d08c6232c50b88ce824b056414c80dd242e09ea08ed3fb024a441c00a84af067a0cfc12d8309023a03fc082810311d623e447284470c3a1a1434888f50fe641ac17686a70be6409414385e5032a1fbc3f482250fba1ea40ff86170b02140c83688f2824b0cec19f846d08e211cc4a0893b08564ffa08ec25b220e052c00a84af074e1e843f1811d01a20364399812508720654233412588320b6c0928c4512c51cce19d833f11f223d447382870be647e420d8412823b0c2436c812b0dea1ccc39c879f11f20bb408e479f91a6) (ReplayFast.packedGroup 6 0x1c1622e92b0895f019c25746dd802a083c43490688cf71a9c33d4679829e417a327c6ab2291095614382548c930a046d044b98a7e3e9a19ec29125e90ca62fe8f9485df1aac8da416782ce1c12172c33d1b5a37140d08d1c85af05b42b68f58859b0f041c342bf82a21bac7b78fed0e861f7c33c831e854f35dc0f28d6684231ad425c415d8422129c0ae42a58d662582109c8db0206212a108c21102ba15e45398211857e05bc0b6815d20b621a40b582cd112a20fc4558103029e0b941528e1f054e084c108822f11260b5c884889885cb05bc0b6815d20b6223216bc46d10d20c2c0b7816b0d72429c3a2873d0256210c3d442cd82de05b40ae905b111a219215fc15d22120afc0b7816d02ba416c16b82cd11310b5e422815c857f078c0b7816d02ba416c44682be859b0b3472742bf82da393a12fc2bf08a2097a15fc8570896216a12fc44f12a1057612f839f117a057212fc25f10c2057212fc25f02ba0ca417282ef1095097e0ae83291222097c171886684bf057443484bb02de12a40b6825f11ee07147308dbf049617b4734425f82da393c12f828106522444434816f02da219c0a683170e7a17e44ad846f0dba235c160861d061605ac4b886b30be61ea41098e1e84bf05744348329122205bc0b682d7038a23dc2fc82bf0dba256c07f88d710ce11bc0a6828304be1d1418b42d782de05ac0b68e191cc2398c12e905711ad0986165826084bf21a4185816f02d605b41418eeb1c62398c12f821102550b3e35693491892201a130c283278d0576130815d116e0b3c173883e859f12ec25482d682bb09840ae82cf247e05b410384a9096215c428d42cf897612a4167886705be0b5e16b85ed1d510b5e0b78f5e859f0a0417082d702da081c980816f1ebe486439f87c1029a1ab42a4864f059e192216bc2e1097612a42f688b910c50b3e03b816f02da187431082c111da02342b883bf102e23c49a088e284c309841948911097612a448685ed11710a960b78e7284c30ca448882ed10950576194873702ba244444c88db05ae4c041948875011a0a920aec78902ba21a41308737065212ec0b784a9096e05ac258816d116e225416786ad1c3e30ec6e38e4f02f2084c0cd889306324a3c39e88a523ba17c445a478984c21cdc1948c27054b004c0b58e1f1b8e067402d8d3c84c31cdc434830b02de05ac0b6888f10d621cc3c486ad02ba202c70f8c3b1c9e39cc048815110e2084c15287450e7a04ac8ee80d104c217bc13f886e859f0b3c44c48438bde4b323c4c88f05a221ca39bc737111e1b7446b886710d205e4194891102d60b7c70f473786521cdc3c482e110951e261768737865221a4421873702f21e24435484382de05b4160861d0dba17e446088931192210c0a6844f11111cde0b58db302de38b40b682c10c3a1b742fc83290e6e1e24142829f1c611e262fc887510fe20ec356814d0f1122269e188b121f51cde44c886b114e20fc144844f04961cda194c16f02da22a40ae918b117e21ac44482c10d0a0ca2444c8a902ba22fc43488bb231621ac0bc816f02d62254444822f1c5922ee25484b7115244d40ae857b115a22ea45fc4a9096e22a489a815d0af622f236ec16f02d605b416082bf0d1e1b7245ec16d1cb922ee0b68e5d112522a68c588a89173179475448b3915a210a458c54900ee082a456c16f02d64fb2194c869097605bc254816b116e056419488b30bda0a642f2889302f238bc72082471b7522a6009805b095212c443c852110d9228e25d84a9096e12c496148a1833a34f242ec07710b921a645d816b02da40d443448979b6a38d2448c50d0b512236446889505d2211a446c2d305aa20fa444c88905ae0bac44a4889916e0b4c47b486d82d634c220cc1e3002e05b420c4869917621b443483cd02d605b47e94885a2320be2440c09304c921f671c8f29033e37c2167c2d111290b36166883f059e2252166c2cd05c6211a41cc151107121c6168934890db02ac2cd934e90d322ec8ea816d02d6088c098868922b921960b68861073e3972430c16d23391e260b68207040a152403b878890bb1524972485982de05b417a905a90ab12ec25485ec90a3113c40c484d80ee4b92424c2f702da4f6a422c16d0af2081a420d3ad1c1905760b6815c8bf3043c2fc483d8d660992205c40b22a520962d785b70b95207659c8a05089e2cb23f0c5912765144e27384c9033e144a3d2c4d5098e375239bc6ad24920c62399cf5f1d511b360a7814d0296269a2fcc16f02da18ec163459d829a052c40d4575802a0294054801a897b1adc92744b982a6445225ac6b90ae912be0fe918c88b30ef41e6433f88b218f219ed3b51a590ce6348866e860f008463f42bd8c620bd4827411d88e6212208dc6cd00a1005649880150e6e246200cc1591f49005618384a712420af41839391104a005400c8339067a207448e8469023a4cfc2bc83a300ee046c428411d904a4a443cd8f6f02a60ce419e811d117a443c1958077067e24a208ec82525221e843a3811d214e0b8c42842bd860e129c15e8920894f1af493d42bd860e055c9c888250972006425a84af123a2144226927f023a240435f8b7711420774174905d11c211a41e182f3257640a462b83cb207208f413682690b3a0af2241c1550f49119e35f90b682371ac45cf87971fd2)) (q (ReplayFast.packedGroup 6 0x104a009c84f10d200c42c181010026207c4158817094e20dc3548017115a204c96d8832802f040c434809908e60574164816f02d6167440d831d0e8a1cf465f8fed23ba034410c85ef04c609fc40940138062040408e814b10d2024400980b70dd63fb480488691146071446f40138026005c03e933e823b057408e82f7006204642538906823321a4048858302ba0b2408c411d8062040408e815f1fd624fa0afc14b02be259486e888f0b3e05ac9d689711bee09e20afc473029621a42c1830b02de05ac354815f02c2040c31090dd0b7e01dc972854917aa32cc29287cb0bde32fc068826304fe23320b0d0dd11d9057e2cf812b1fd6220a095d3ad1119047608082fd02b904669a6885d23b10406080811910b224d208cc013002e4cfc0188101023a052c434809102ba0b2403e910f23b21bb47f4811912ca3fac488411982ba0b240b7816d223203fc08c411d82ba0b24434801702da20dc17a82f3011e203c40d844719fd0406018863f0bf221a42c1815d02020c0c08e809122ce3fac455411d8d5205741648869104e203c30f844f0a9e1f143fd410180621aa42fc82a110d2160c0ae82c90616078c178859d0202207c413881b08e60264082861f089e43e418e87710a9a1d1439e873b0eea3fb43d4907b21d6448c275811c820317e4080844f12350406150810111f904762e38166820321a404886a90b0605741648161269a47649a4854b00f201ec3a2873d0df61bc43ba8fed02021e2c8048219005a406438e86d506662db44014031823a2494095815f054a247c0f1886901220574164815304be0b3c109884905e2238c47b858908a231141d787950f2e3fb43b78fe9224e04048cb8c9500f201ec400886902c200c436a871d0e32448a109c15d0592236c2fc8859120624440828212859f057416488690d72450c8538cfb08921144226874500ee1dd416788e311ee23a489386bb0ade18bc430836907460fac21f42cf8bf221644ad425f82ba0b24423887f0bf20bc4433884b04be450a152c15f0256047416b82a5109e054c0ae82c910d20b3c197807d221e3dbc3cd8743188a429c48888db0c624b42167c15d05921134167914311310a96434809102ba0b24455885b120e0a9448742d782be04ac08e815d10d20b5c45588ed10b601f42fc82f30296443c4a889650dda041412f83a79fd24d7a16bc017011e057c095892502ba0b240b6815305ae20fc42385f905e6215c43384471eb90b5e0a986c310d20b5c197807d221e1bac3768f6f0ede3fa43cd8c45074e238c47b88e9224e18bc1b48407089210fc2b6886107d60e8a203c62f02ba0b243f680ff0ced0e9e0ae85f905e6256a197c8950bf2229a16bc15d05920414167889505e6084c45b42cf82a60574164886900fa0cbc887415f825604740ae82c9100e20ac40b85f9104e0414226815f05e620dc109c6ab27c9057e0ae82c92286206a095c925023a057416488690616057c1098807103e20ac0a7810305ae11cc04c881b2612429c8a18745089211442268775025620dc413912721d6101c3178369059d084e0af892502ba0b2443480910976054c109857125ca01dc05b86eb0dda3fb47f483a7020604621d3c31510d2214c1d38fd71165084e109926902b9084e25d815310d202440af82a1124a0574164856f0c96084c42592e500ee13b2325c86902ba0b2435c884d19f512ee08e892502be216c48b85be874f212c873883a85af212437b8836859f10fc1ed882282bf24940ae82a10602005c04782d71139047600b8869041e004c056891525da250c253896d105e217c0a5886908ea0c2c25d8017096e0b3c186815f0d8a0e9c478862102064dcc088863d028e1a8c06885ef023a1a9c4b445bf8206052c434809102ba0b24276c0b70dda3fa408c43a78296057443485f905e225544578105089e01f49af9081221d0b3e4b6882f10be052c434858908e620140ae82c906160bf448585f90d5a0b3c4aa8cfb0e8a1cf439f861f089e01e403d86fb0e761dd47f687c10f52192c32681011f5642e48758c9509da16fc1d3491780ee4c0a48ac6c12105244e0208bde921f01f486c490d80e615140ee490982ee40fc27b9330920b02a400d490185c6450a21dc105029e10ea47cc153208917ee2088c0f0bf608f247ac4b109ee13d4022801a91e74bac00d42b7856e0bf2477c457084e123c09791928e2f13e49ae417d8e2e05f2475c2eb2049005600a901c91cf00549404563802a158a472c01522ed0f8600a83e0870700541c148e1802a4e3246ec0152749236600a939c91af00549a848d5802a3f7a469c01521d9157e00a855e919f00548b542a9802a0aa22c9c0150b251fd600a87f4919700548e848c9802a44c2463c0151f59231600a91c2917f00548d748bd802a452a45dc01522d1162e00a858a917300547b348b5802a3daa458c0151ed122a600a8f6c8037005400d44bf802a12fa452c6410aa922360b588898872383243fc859108d21c67c882fc90cb24b448f841d122d0386434820f02de05ac258816d04ee038409b868f058d1fbe09d87ee8c9f053c327485185ce2142431c2f52225122e0ac848a90c318bc92f423182aa4e82069c0d3046112e60238bd0843f087c25c432989760ca2379c0270de521165bc8bc69087036c84f478982a24c4a39bc475274d) (ReplayFast.packedGroup 6 0x3462b83f1027a003462b81ad17de050c04083e917c611e405884030c262ca20d6c13d001a315c1f4814305021a2c23c813504a234146058713035a02c420183f919aa135401383490eaa1d4437187851f6a2e8c21182c5052231740d98fdb149d06b600683f118ad050e0068c5707e204f40588281027a003462b83e9035a10645f18bef0c26050c09a847b01fa42845ed852526fe406a0d6c2810d32050c0bb827d027a0f3c0068c5707d204d462e861504be09446828c85047a03f41fc84ad19aa49bc66981ad19c9097e62e8615001a315c1f482810d32050c0bb827d026a2f8c5e6823d01fa0fe42568bd724de334c5ed81ad8f62406a09ec00d07f6315a058cd0b04a22f92006c62101621a640a1825f001a4cc40bb827d18ba2f2c0cf877707fa0fdc3af85c90c2a090c6388027066d0036310800d179606b4224847908ee09441218ba3190a491c07b83fe801b0ebc9358bcb04be02c41fa83ed001a3174162813d04a20b5a09ec0b1028a050c09a813d19162ec46488c9307220b3c64743af81622f2c0d68b8304a22e8a16bc399178106b612f8c5d01620b5c20d83f5035a32241d78c21004206ac92e8755193a1d820d6c25f05ae0fd462e8777035a0f64308825109022f5a1ecc25f05ae0fd41ec8c5d19aa2fbc610802124ba1d5464e871285af011c16b43d9808e02c40a181351949097e12f83f507b110e63ab87790e010f66621825f07ee10e40cc85230b3a0f6221cc25f01ee189c3258b7309a210e4326c0211905192e313825f07ee2fba313c62104be0fdc21c84d5004e1b243aa86e30c4e094407b8fb51745189e31081a716f603dc12f4439a23a2f6c12f911d0162322c12883f719c90f3e122824317dd097e1e785b5079e0f2c009868b0d3a1884058813502863f6c34c843904fa097c224869307b219ac2f483fd147a145c45d84bf07020e8c03385468c4302c461b43cf85ae148c02c83ce8b93090c63c44398162050c09a8ce304be416216bc0b10871097e26c82d6816302c422486930d16097c2e483d90e0619aa2fccba304962dfa16bc449094a0b5a2e4c0b10362097c07c844920b2474c16bc4db05ad167622486930d164ad223ac4d926c10cce25590c684bf05dc35086930d16242499881b1213902c65e5833307ee02c412f833307fa331a058c25f0162317488e833308ea11e423b83ef07fa330c65d840316462c942268a0084bf0ccc0588c5d09b213541a180270e961d5436586e30b3a097c20d80f507de14cc0178fb524ba066460285210806138c1ac459d8162317488e8bff01ea49745c6425f86660fdc62840b18666140c1fb80b1033e11d423c8c5104be1f522a6c44b13a914ce5ca8b75172614962018fbc89db14ec33281ff0af51026012816887b311d423b881d0b9211342258a0a879f11d423d83cc8667112419980f907fe49846348bcb049630c2199c39709da11e423d8333079e4e7c67243cf86662f2c3458693089219ac27684d3079e102488e8ce107da0fd43208cdb19ba170c2ce85e70f9e1f4c3ab87790f76149466c843106e70dcc00583d88a4b499c1c88c1b0dc22ed2204c47908f64e7c65d43cf97960d0419984ed0892092c204847908f649849cf8c7286672f2c29985f901f20ccc22483ff05ae0f3c93085bd0a4a13bc1258bf48a4b134c29286c9049631c2292c4d302c61d2c3d1824b0a4a14b4297854d24ce304a2fccbcb0a660ccc0b184491816344466a84ef215e1b243a580f905ae16f43d1852d0a5e189a299c68b0d261124335862107da0fd46818d09080617e432583890a6518861fa868b0d26112433586211a160fb42fc8d050806192c218838919f1192e23a847908ee495c5a646218c8217e623a84771672171e599844d1415167623c859d0b7f1074595459d88ea2ce22a6c47908ee31d49238ce88a4b11e423b8c81248e340a276cc6909da112423c84771796092c6189247081113b61cc800d175d12ee4c489810896260a223c08d1f7d10e60a1813501f910ce04985810a9e401220cc25118d1101e63b840318e50ebe2198be4865f004402d42d78e3e0ffa167c47908ee10c436842a59ec6303a13cc60f068609763a8874d0f6e1ebc7bf409980fa3dc2009c0990782004a08cc16f02d60a6c82b40998132097413c880b275a046213cc25d02d64ec412fc0f50375097604c84a909624d640b58841101502660b7816b0132415c14d93ad0257223443c411982d610e204cc119013222b4461409984f204ac12e825f053a21a404c817910f1097604c816f04b909e612d811884c70a7c51e825e823304ac04c8119096212a428d8869041e05ac0dd80f525f5097612e8e8304a2370a08cc86901220574164827902f22304468815104c6160c08c912d0f9a47640f7889284f321a4048815d059221d4443815104c6160c08c912d0f9a47640f7886a813305bc0b5809884c70a3c141886e84bf05bc109ce971b8a092c738412b80260f040ae82c910d205b410988550cca097c0958887101621d435b8cfb023201dc9f5412b842604aa12fc21310aa057433282f7083204ac4354213895205ac258851b02cf06ec07a81b882c3054c05b415f812223e208ecd31037621e2080cd1d01a3462469c40999c3636b41258e2a80ff397c6de80318496392a009c013006211f403f401787b6))) (q (q (ReplayFast.packedGroup 6 0x196632c8660912731ac0988892912b031405e814491274a542558434910f17f40a3487f8d1e0ac413d487586260894777803b10ad21be00888d690d3029c00d486794b6297c52e89d31a0e296242fc7d5149a297c8328a5890bb293486a8a5890b7055c04f884890b30e6c5b54857875e06522fdcfc30bf518d631a84be90ab44a42ff84be8ff71fec5884853a5b62cda427d0a90d1242da426d265023d198633081469097365c3078d9a8bfb18042fe84be9093083c434831303aa0acc4588144908f15040a34841a252412241fc6af0d622cd241bc53b097d20ce15982f8905f0acc037811490570acc0a2440f95a60a1c58440418082103a411c82310563cfc3098f389057184430a8f3c904f01f44fb482581d603cc0a248239e163c1c3078f04903f05dc0d783d904ea147425f480b8ace1aec29986511015206e32d843684bb183c12e923c902f3df40bf4813898e3f52407c4c724723342405c3af097d201e07d80ed0289201632086471d51200e082861f22c12006259823a83af075c00d47fb850e2b523f7d17d0dd91fb68d1851a8fd74ee429147db822205123e9c209056608323e7c69508891f266e98e5903d23b823e2cf2b1d291e9e0f18f590f4e409a38ec2ad047116767d788a489df14ec2ce4165893e01640b243358702006a17dc785083d05960b283c705f50596850849f033206d41c48397072a0e640d983cd0b3e0ff40b283351b5a0fb438e84ef1b950cd6128833482cb0fb40b243359da2364477481f50a5a2ea20b2ce891c3a3a540b284ef1d2e0cd474842fb893e06d419680130366136c02b842d2106056c2538399072e1a1c342868d1176146c64b84ad0bda0bea3dac52d1f3d0bee25680e7047a1ed40a28fbb02160bea3dac13900d60b1c17dc20905f646623d9c07100da10623d8c9af136610744db47a7a38a49923bbc3d9047910f621e87ee8ee3191c2aa476f8c5e04423b0c3c70a45127e1f6849e89c742c417e449f893e0e241cb8395006e136c290852309c613cc2dc83fd0e3a03d407781631ef63f6c51e8e911d2e3a5419ace8b066a3a3238ecdd91b9a375c6d68dd31b9e059419a449f8e3a016a1b9cfc72162491a19ac4cb0a5a0cd421885c30f4e127c3b386d306e51cee0f9872b83e2369238fc30d0d86100a38ec3cb0a451c5e0a3866b061e0bf2389c7d502e21bb2381c24d048639ca380cf590ddb2a44544841d15191b56228844b14051b46085801a8d93136c364838907860ef4054805a8d93163c955440f881e451a362c31101ba0512160c30305811a8e052809b07991a86470929c8d3b10a4607469987b64b3a349c1d502164404777468b8436051233bc2ad1f8d192e214915486cf0ec41b3403f807e00ec0a246278bb6479a310c4c51ee517e60b88dd48baf18c4179866e8bab1f9474245cb80de05122e4cdd91dce06ac6a7459d83fe4a4a2ccc21d25d1003600689128a6f003438b4533801a209228ec00d0a6d13b60068e0283b300340ec44eb801a4da2274c00d0b311206006936688f700345d34479801a4d6a23bc00d239d0196006806488d700342eb4437801a172a21ac00d1eb5108e0069096883300347cd4407801a2ee2201c00d18050f8e0068cde87b300342ea43d7801a22f201ac00d00690f3e00687ea875f003481f4363801a33da1acc00d1f910b5e0068f9c858b00347c6425f801a3e2a0a3c00d0d450516006814682872f146ae413d801a244c1b14135801a05ac328865b0ac240fc25f40cd806e06cc86040b385ce15aa00cc4ad003102c620e8ab902f22b72040c10527c90066252851c801b097c07c83cf075e0b1409e800d18ae0fe416b80b300322fbc5f18bd716e6134401083490e961d543a886cb0ef21b8c3c28525010100660068c5707f2310c09e8143059204d4058802709aa0d243a587510d961e1400c8d0504ae2e8c2018b9120361cac01784210d621f6c1ac84eb0c2d006626a802706921d443c2874b0d96050c12f869d028a00645c98533203609a43078239047a317415684ad03623bbc0c8401989aa009c1a487510f0a1d54371802f1f6a01340d5817115d217842f2860d18961d443c2874b0ef21b2c0a182c90162003423c840306aa0f5c1e98421019a15ac5a793e513be2854509801913f102ce1d7800d18ae0fe416b834f079e0b1409e813508d632145e68b6718ee17e463884070b86007c017923d0e961d543a886cb0ef21b8c3c2835906aa0f5c1e9804d2036108427484eb0126032c06681530c1a02cc21b901685af0ebc0068c5707f20f3c09e8bcb05ae33545d1925d0e250b5e0068c5707f20f645c58cbb07c60b5c37187b5223a3174307851287b32dec92e87b2879f0ebc5f28b95001a315c1fc8cc7079e49745b443cf801a315c1fc8cc7172a007c09a8c790286097c23b847b236e1d2c3aa8f830dc63ed416b8199035605c46038c5d04d20b3c11c823d1f0a004415684b3041e308c1c387c919d90ebe07a825e872307d47aa433789ba13b20a1c13d18d2050c61e42d7803e00b40ce8050859f06c4919414384a62f2a040cb650b8600342358081028600bc80d83d706aa1084026860d01960334049815316310b1600683e918ad097e0588c36826b2f2c125800d086a315a058c2810d1604d47ed80b1035b0a3c1498b0882872f8c20180808163) (ReplayFast.packedGroup 6 0x69c0fa8d4c979734540d38d6694f33d845af8bcb1d510a16149828514f12f5e5eb8e8e9827100c25f4c0b8bfa09f25f6d0ad06be2fb427e827c980f296c4c88a5912b63f6452f4c058b3602ac1154c03936601f45024bff89ee4f2a5fac011022200fa5f9c4db20a52fbe6a68d1d03ea3452026c02100992f9626384cd1e510bee3a8860f05f52f8e60784ff24f20fa482884169097212c6ce4bdf8bc61e8a3d6cdeb178a1eb4179823897b70fbc8e24bd79a8e069c6e84bd19a42356c12587771aa126f622789bc979f454c27fcf9715b2104420984ff24f1038e9d4818f1ec60644071936c979b160c84c4245848a370a127d3e11bea093c7084bcb84a2371a5e2cdeb1e0a094c7904b5f9ec23a12587d313063e2c3c5af42e185c22c2c17689f69783471417e4b2989662ca23f1cb090a1a2c1a168ca5f149a0b4452342e185c20b7c505473b96162c142258b028e571cac3f1873a97732ee46ff47e383ee1f8a5dccf4304963be24f4c5830b0227a25dac26b055e05125d8c65b0ca2221a5d7c69711a12ea6250906e974f28fc9f38a5c974728b4548850d151d147626e851d0ca215ea5cfc4c9223e378a5bac20916ea08325cac74b0ef22e32579caf320692e4e8588fc68fb70c3419082f10fb52e366e58dcf141a370a5c5cf59055a1f925c1cdc717033d5474c4b7f8cca4dd25bdc5790412083417a920e92d31afc4b44847921a0bc4907453d8a7a211a5bcd26504112d560f18b548a27144c264922496eb072c17e4b73a65a47c25b7cdcd1cee092c76845ab949e08fa240c5ab0901221e188888696d3423481386749633009c58c4b678c02431a5b2c389087d2d564868f58969f11445334b29894a15ea324c64926163a4c3078e96963300946b34b11a32a231a579d1e5006e478c04f82268abf157c8e6449d88fa1272474c0cd11d12ba60b681d6826b15cc09a490f85c6243a21dc44d0875290e06e92d4802b2b7400a48938436224a472d1d511c922e656e88b89303290c61945d98bb22602571c14f1fe51a6631b86988d931b240b2469381461a4a2ebc6bf0bad20be0ff882e95bb4a7c00943af82ee0eba414c14b1051168e35785a289db0c3427644e9862613a223bc31308ed19ee2f2867a95ab1abc84a480d85c62032569c1f517512aae30192749547372475b81f51b0124261e5801312112a0e035806f08310d2e76d8eb11cae0d2c6c44973947a0cec4b98a2c94f7218422f83ef087d22d613d92ad1169245e48b816b04ed240e481852094e7082452781e094d722bc58189f722f22c2a527c209055a0832469d2ad11a5103e207828325c1292e23584148ad7256c52c856b1499290e0d7819b178d29064e98a5f05ce2932303c10b0c0d286606f917d0d36120250bc14d25f248dc2f88a40942b290c5358a6925b6292a501ca031411284e5658aa315924b6c55546a78d4e179430b485390a62ce2153c4b30a860a9c0a348a991521052484c58b1211280e4fa8a0b25b627c24fccb3f14121bdc57b49df958205e457149d59a9238940ce8dd293a32a041488a90818f031c05f814490ab21540a349cd8d7619c2450cdc71142387a4d7ca8d096a2a024d3c59109f5260e149828f15052606158823a92e729d453893a3150125c601f819292df0abc180496d86063a124b5c2db14f525a6317814692cf17c49e08c9492cb1a4433849638d660c6246dc68f11b51fbe20d87ee910b221418141a1835e258c0d0819b16dd0a36362807111910a261468a83051229e24b1c1af170206745e74961883610749d48a2e92bb44fc4ae495f82ee06441d7c1af075d2576866858a854b0a94947481d833a387a2e3c81d0daa171a4adca5f14b211444e9495991b211023e7c13b0f9d255e09b8075116925560a191b092a7106c7f287d4890312049b684be901f204c407894f804e35a24a6c5912085252e7438e8b1d2239c474687ab1b89079e6c88dd903ce397a4a4cdc91d72092c73a494793b2273414589d0928b009c273819f10251cee6b7873b1b3d0e1e03888d9070d250e2a181da8e573cec3958e0e928329349848a58927f293425a8a58927b2eac62f81f5178d24ee9dd928e9273408c6b549359eae3ada498cdc71d4a06ac69e492d981a317c0f48bc6854f13cc30241e5981a07945e341f19b8a079472641eba33a0a9c0f881eb1b79247e0f191f5123d24a67428d7d03e237123f2c7e51b8e35fc0fa8ea692434db40cb491f981a467c5d5491d898e130c75b491b9c9a3a540f78d7c9233019404749178bfa09ea489c159193d24462fe90de920f03dc483490b80de4442474c159061a3f3480888e89213151c25f490781f206da439c06f03bd193e439888f1106193c41d4903a0b246fa47ec6af0c3523de26884d5215e385a478c4d90caa11e2476c4d9086e17b2474c4f70869238e26b8e272346197c32b8478893b1274228844b1431237e31d90468c6b13d49b64359861e051c1ac863491b7151c47048d18d1e2342415c82b03b1235e28e857a9167150c45948d18a8e17f231dc63b2485233635d85ba918713745be857a918310dc8c848bd896e12a42bd48b79f46454a459c2b503b522be58585e51611214e579885315bd22ae9ec8f96914f368c3088da6914b346416348a3801a0d9244cc03f031d225644a80650221198634782b104fd)) (q (ReplayFast.packedGroup 6 0x415c48c8c2327e928c62da82e5036e04cc07580f3079630cc48c87c5145900360068145027a029400d47fb8ff60a0c1488aea942f30ac50b4a2f8bfa3dea515cfa10aa9172e03585ca850b0a145f1482ba52a20aa514c0eb1231286646a8fb093273a1c6e2833b1ea9209e6d8893e88ff209c4d242bb857611fa409cea91d4e190475143579b62167c4c9881282fb05f41ab49939d0e38746f98e929027204c6cd49578a5e2fc2420c13f12ad204e68b8d95004235d42738d9b102636523d6c63105f11cde90888408a9b113c5ab42218042009c690417b88a21532099c9130f5a04cc99b91cd02f605dc0d79011044204cc8e6817b1432264a110c6c102b61cdc1104a19a46245f24c9c9550fa905ee09991cd12263dec51e8bcb1f2604cc8e68f7b1b62167c51d8a3f1d0e34ec70e8e9302f62f94010802d0a2340cc28849718bd217ac25f4133878e04ca494c635097e23845254133922606b4099456789b64162099c56709ee4c540998929094a13644b885b10b72084c5af8275047e21fc0a3497192521364252823d0425254e2c88b10925341642b3c56712261eb60d68e8e8acf0b941e580130ace1eb426d90850b6216e49b58a190fa9208e8be87d48acf2f2c7c989130acd1eb6172813323a61f5406f90ad0c6a08f429084d90b6216e45e88e1d23922522334c59111c906b60d68a4d0b3b0a4452e4567947a4ea40d687d48aa3133c2ce8de28a1f15446f140db81b6159c4aa8a2c85133c4c3078f1683e30a249864149872a2daa06dc1f101b619a44aa8149065a143c3a4c64914b91c6e4c88a4d14a620e452d466981b618f62da852281b7052419690111796056c3628c310292056c07e80db17964044362832d117e30da2b3c761029112164c8807d13a511fe2a1863c867b296c2a78a5e84430ebc4b841f182921c6c8088bcb02b61b140f88a3d125107c60ae839f044106869b88bec829307c40d0833d0592272c51b8485145628cc0a4830305f20a4433487490e8a1bec58f8a31238a0f6c517841d21a90cf60f881a1146e1214515833d13960b7c14888231bca0ff47aa8f0283e312140d081f12062037406f8a3d144d07c60a487ad03e2197c32b848505f2143c1648549067a0684808801308fe159c3248a6913b229444c98a6d194e20e42268a61185a29922b3c55b0ace254c11b891088ff05243d681f10cd21214287833d034228f43248e8f1d2229a44ec8a51132611fc03e831b024e243a0f8c48503e240c406e8a3d01be0684513c7d51d1d07c653c815d0f5a12140a4865b0ca213742f481f1147a158425f85fd075e3dea4a9c55b0b16221a0f8c9291d0a3e3c0f847ad890a0c0c53c8485060605740a481a116fa13749529191122244cc51e885e890b05240d08fcd1fce472c4a98a33145e28dc20e8a2713960a1c2428a390cca1eb24a9ca29146a05248e5866502b23f340d0895314ba28fc14387ac946b056407e80db02922f2c1e588bd003602248704a2982b228a435f8fda9453244c8e582c90342301a130ca2b144e0984514424f849e2f12468c089119d088672e8c3b0fc905261108149187a310a0a4c22111a20b2419e81a1060605245198a37139628ac4c58649194e199c22682f917b628c20a4c22100262344164833d179606848088a35147a1b140a48a6f14d229444ec89930d72429c487807d15331d14093930694df29bc61d8d0f0c2a46aa537c8090c2a4c5a51ac7c51f1e0cea110c8d10592306c19e8bcb034240440ac8fcd1fce03f47ed80db0d7e08848708c3d00ee28d451989cb024228e251ac7d5101108860ac8fdb0d7e1a145378a33146e28d44e58a27145e08844c54a6f802629bc324875f0602006c16380671531088620e8ca30f321cc41108a3905e628a4143917094df29a44ec8a6d132632a4537484990920c0253dc62f14f5234619e81a12396315c72e88d09887068481880dd01be310a62bd1cb02ba0cf40d08c3b0fca23465198a3711a228ac32485df18ae120c5174c5787f60fbc8959014987730ec7c7404180820ef2628c7d5235628b2625c159119d309e1fe873898370f040d08913079628b452c8a5d1322294c4e98a4d0d62024c48749419c6e25024b9c0df181e4db40ca496189ea0ef2468ca331456272c8818a38867b148c2da8523067a2f2c0d0859f211e25cc4688f59146628dc4b08e571db637446258d8891a30cf45e5908f12e64ea41e580130342023c61380691ef61a5c46884d90faa306a625c52f15a5310e61b8a33146e28ac5138a2f051610747474c37947a0cea4b9c33d1796423c7c28c3712e50cf619e8522987b05b45e590e1187740c403388b0867b16d41e58f8f186e140c0d08c3b187a1f548d58a37145628bc4e585f1067930f69d48c0f07824d8a61dc3cb1f1e30dc0d08c31145930de0ac91ec9837374476e82511d1d2f8e51b8287144d2f5e52e8287147d2f2e0989078931b26344c941a192aa06842918bd705ca13dc82c931520c2136407e813102b2309c2d885b917c62f2c3768fa30c063e5c9d481471f8e0aec8474bcb8f8a308c77a8bcb183609125f1c5230b620b9427b931501fa04c4613815920b213648308bd723a64dac8088ad90b9a2ffc00881df18621bb43f78be30d1e08f49624c31947a1f12613c3cb012e3e3c84790c098471f945c582f89837) (ReplayFast.packedGroup 6 0x27c17b85490142048c698422394be4fa452c412395b20f3461d838d13e9027e03f85490af2048c223809d013e0a648c5818f029f34c4050412380fe0a642bc85490246053c83586872316095c0a58223166e2cec59f8a6108a22ff433e90928447028411a8223166908d6050928d0469095e501910713e108d620d8b3d0b7e143406f91930b8e16920a7c9b9136626dc2f282568247462c14c85790a920a0409180a1029e2cdc59d8b3f14c228240a98bfd0cfa42620a7c14f166a2814111c2231671053e948814f0bca08d20a7d291046a168c1778a06824741ac352918b1366096c1688123029e261c4ba8979130a4b6c78e897b220e25da168c489068a0b444c24345a51a11441768f5d1d4611744df42d1930e168c4ba425b932a27244c489c70b46047212bc97f05de26e211acb3d0b46297a111c2ed0a1a3a92100c6dd044505a62a68b62823b053c24440a194be297452c928d13a501fe0f185490502028403f85df04020b2410181ff0cca047417e900f17524a94150863b202616f42e791332106118c21680ff02723fe408586a50d120efc1c68eef00360d7c0148b8506ae0e1c0b4819918360a7c58c834504b61d2c39382351616113c5814235a6920c6c3a0872d04b2095c11a80cf1d8e205472a4169a6222f1403d807905a239d475681691d5d0e1e4fb8a0713d24d321abc9a1136a269467f897e840302842bc807f05c246445d492a50b9e44cc231839f077e0e341af8e9d1d3635fc7398e991a7a3a8c74f805f005e102203fc0a1079215e4050820103fe080c16481e306ae0bf414f82a11fee15241df838d0e3634c460d826916320d245b7874b1f061c6403f4357840202841ab820303c606645f6842d26223fdc23e839b071a31b41ff837312922c647aa8bd1084a37542f2827886af15e408e80a1040207fc0ad835705fa2d5c14f4357840204742bc81ff04060e1a100c0a107920e7c2bc86610402078c1408c0706ad080633085790a92078c10282010396476c5cd8ff10e6519862bc81e30332310a1abc2051a62070c62b42d18f4a0d247aa8b948403463c1028d3103960b42050c66103fe080450b90e1014215e40f1828106ae4dc41708b9a942f19840ff81c3142e30c42bc828118ae34c40f18c0785c2301a62bca4d14b626448968a3a98870b845c14c3183c619840ff8199170615e41704a178cc205b42bc86c7186230f410e821b18764d4c2148a16987b463c1e64c3b879a30de1c68674942f0c4c9a98501142e13fa618c661037607360c181cd02da006a60dcdc91d6a06ac69f435783760d5a330c39f0cc12f6e1298bda980f3d8c5cd4c03a2a63e5c9014b9b9b8e34f400f8b9a97db06ec14d92029737371c7528d3d17363a6a271c4e30b8d17f62fe8a6c97cb3d547554be39bb22f6e7aa8eb897a33d546ec48b9a11a4dc445c933d04452f166b38f551b01198607c8660970b2d7c42f46618cc204760b5811c8cc32c7c33043579a620d5a5bec6dd1ddd198633081990af2078c10282fd071a0e6c85888698b8e217e6e98f551d650e1e0788313211a21a436e81831dde097c102801b0a6a0e1c97782fc8cc315e436380e901e2152414f820505920bf45ab885f1a6219842bb8565110e4acc2c9871a90bf0a7c14082690c760a9442f85c707362d7e6e98edf035635225abc8690dba062436886c494ab405434d8a54963f23148704a6f9c3e34f48e48e9890d3088c05188689307260c5374b15962a4bcc5054b1585da0b5457c4aeb861a0c3c8ed4adb960e2cf41738a0694df094c6b2819d1c91298659f82ed1411260e12981ab033e34d24a3c98314c209244a38daf034a37824facf63031e13ec01d83bc93e327c44f38a0912fe274c3918a0685970b2c4fa43398d120ce2536d333053d260e6918a61130529a62c190d294cb0bb46fd8f551e61298612382531aae06ac78042d185a21c6a52ac0df082a2636343898c890305dc56c81af082e1a1c2404459871a116250bc46b11cd168e28685a2931b1a3c34b8854930734ac70a81a51b75251e69582491a3d158e2f486510a6e158a4a2c945128e09246ef49479dfe091c70849459e7a3bcc1258df4904f1a3c34b869b10a920464c193f48ad706441d786310ad51dbe25084ab095a08fc488456b82ee06bc0c8818f11320ebc008876e8abb00840168c7e837f2b6c58a4133837e15b40994511966e0a4458241f1805a139c28841bf942e06fc48981f10ae247341e38f7b147a36c41abca410ad507c61e38a170796004c40885690aba28bc50b882706ae285c0df8913104e0f2c2cf8d1b03e235cc6c08d8d128a359a408c1bf01b6106c48983cb239a3dec4088a3d1b6107c60f8898d00fa251a525c6130c2a36aa04cc153013128fe23f9143180512162428a2c904f0e7c099ca17037e244c8e68f7b147a285c0df8133078e244c20d88269023293452f8a59132220445164a17836e285a518c9b70522269250bca31122616d4281813323a6106c51f82c905ca292c17a823f20ae28f442e89d3149a285c52e4a519d2a3a1c6e283911af9292e2da81331462244c1e582e50836078c52590ad14a9292e51e8830947f16d40998a310b6216e4106839d147e0fdc3394a3f841a4dac1038b8511da29e251ac6ab0cf128c648985b5079628c417281b7026628f407580f30622))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e40ab80bf08ce031c424884e818f0284058830d013a0164063887902ae02fc7358055031e1fac7068c50818f02c4186809d014203b406340b1813a0284058831101ba031a058c0b10736027405082c9071a039c1e580c7123e1f3c41f40b1813a02fc095805900aa028443c869502ae0f2c06480c71cd602c456e84e91162216c039811f05fd02c6291818f147a3a3c7498e1d0faa2d3c05889de8257027405080ed018e032618782f8813b21e404e842d1ea502760ab88790796098c095864f0a92032404d809d0036148c0b585791a36223c441883b251a222a327c8791ea6098c1e18157264a028434a83f107ce0e8c32788470411193e4388b7884c7098c1e5887901b6148c050864f061a209443688c48feb2d0c52c464f96c62c7a131c8790257055c06492bd118902861e480a081c346cc74a40a181c23fe41648879025620bc233826305e242dc34386a508ce01643f5884f0a920f0c07b80a102d64afc706917d10ca193a050c059027604dc3fa8a611c1a3dec0504263879622f4470412b81c23fe402c8055027621e43f5846702564b944f88208825701641808b5d056621aa070cff900b20f2c2918ff900b221e434a812b105e0e34131857905fa0a845ae80e1147a2052131c05905f20c0c5ae80e10cca098a095c3c31ff2016409d81370d2a04ac5ae87f505f20bf4426820891c32d74180487981ea21e453942eb91c20bac4c44879853a0f2c58f93ad10db21b443c4a738d2a29ca41fc9dd15222a34545883f010129ce1e58ff9163e05b40b7815d110a01fc104466d8d0e1a3c89583fb0cd925ee4bd8c208457454c1158c052541227637689ae867b348c516833d1bf23cbc6af925d1c7d1c5e907811e8a3b1a3c342851c8d2b1a540618a728d9308fc146c28d25dd1a5636483f914e601541fe83971af2082497289f1061a1a6c346869f0d2a1c5a146c05511b605bc146807104720c3c20c4333a0ae0ccc48b472ba65e1b12364ca7301ce0f241e1839514e602fc1e580590d9222741fe8157015e0fd41f68b6527fe1cac5c2830d08ce05145b983008e572d5c3954b8582ae02bc17c830f028a2dce5ae82b302d621945b94b65a48a3fbc2ff93e294e70e645394b6382da05bc442815c94e7055c44e90db23e521c68e2887093c318549694975895a129428d897490d73d64446886a913b0e5c1cc80f5163e05b49728f59113925161348f8491bf0c3c0b782af118a0b1231bd1c5204e077c31b843e8e570e5c339872b128a237c2258f9916c923265a184b50fc52006527880114e51b2626d86c8821701640ab8c0f118a2324735810b00de08d455546c9a4b21b22225c9e108952d7608588c896af0e5c6bc87e50dd92d3e3ea8b43966a143459b4b23812a1074500844d16452bae1ac847a94df3f14136938a9143228453747a58f4a37242648eb4952b4a6c6ea45fb981e17ea0f2c1e518712a0e0c0918e8e33183c38c454d8a9a1dda4cacedd1cf6092c6e842eb932a0bac4ed4a65848639d2524cd271ac6092c6aa4a1588da11c42398b4293e727cc51748159afa37147268e8b102a3a1a050ca15014229240408b4f0cf12986863876f23c528de1cb8a1b8ae201fa50bce8b1c9a0a8c3f349f586222bac51e8c8693e7207c48849f19506006a4f4c39b071a1102405d199138e376c18783d88d53156c40544338d5210ca4f1c82720c5276635e92a68e4f00ec3934969861a25a24e7c6ad210d24f61799204924b247c49e48938272224a46dc16f003520de0b68836912b004c1e589248ddf1ad437740c5818a225229fc69711b50a9e29f82a6851b055c14648f18cba23c2405c16b1015200e2278802903f05bc40f49cb8afa15fc3d149899472272c4c48a3688972a7454a844f13c50456858862f22de04520b4c169143e28942258a1a938f08f46ed48419082302a00ad1a3165200524cac2ed05d228e2169c2e91cce0b4c4f949898bca29920b4c16908a211345ae4279898a09e24c2c53b257643f2124c2491b8525f60c090ac92f74b2c3a548278d0e209a4bcc95520a60b924bbc15312f925d60cb81bc85130a2478849479e4e3c6c3078f2291c3251c69148df9e6e3d3c1298e0a91732b6433a89f4903b170c2e28e788e4f086c0c7471b8306231a38ccdd50cfb092c73f46619d4a183c75445fd8bfa0a7a2dec2af05f9123624686c68b4b131c60c45a384da0ac40a345639d6a3d546ea454d861e08e215bc2fd061e0ada03fc0f500fd111e32d8562884b08d4901440997ea064a15bc145056e051a1c3d04707fd08d6846823486c34d4c05380ab06c108d645c93710942408203fc07f085a08d203fc235079215e411a807f070e07fc26b851b095a21648c893ab09ae146c27a84ad0a46004c17e846307fe0a6c177823d11bd0e1e03f84d7046a15e49b0900b03c60b8412d43579ac2092c6a943459bb238ac0ce8d4e85df23848be42d19a6634da11ac07f238203e411a40ad807a02b212dcdc71a7a20745c14235846a148c03f42358af201fc11a829b03c615e40cc866103fe0bf41cd83ff10be3f0c31d85c684af36b46e491c91a3908d626b8ba90a35053e328865b08f1027e61f8f55178d01fe03f809f024710b442c40a1939e276204fc07f061a152404f820305ee0c8414c829d01423f047fc8899029d028603f829d0532) (ReplayFast.packedGroup 6 0xe743394205a162171a0c7c645100a3ba20b8cee10c863b8a0abc3d90576051a0a0c4cb09863b9a095c40d09fa174c302410b919224fa076cf5506ad032613b8b6721bd031e26793190ff103164ee8a8f14e233fc54040bd8a6e0d92026c04d05be0b2a058d05511f902764e98a090a1a281a046c2691742479a044c8f71c0901c60b580430035003e007876d06e1015658393091669013e33587ad0ce5012e0278055011a02241e585230112012c06e805500ee02740b684b7095205bc0ae88ad111a245c18188850502129c07f8070813b012c0ab88c50d8a027414c812508ce25bc9cc409d8d2a015404481570096037418888c5073e38041e183c90d8a03fc032801b005201dc057809d008602c4421895508362502058c28101f201c47ee8c0f18361c4c7a38d1c813b03749758d3103420a040384089809603740ab80550622019414d8119003606140db404b8096013e061805480970154046804a809b4bc44fb404b8096057402a8157009e01344684071949a29644e986b90635014e03892b913b90136027804d226608f4029805500961a541e5839f013a4704884906b0d0e45f480a8ad907de0bac19e404d80a60154027804b02ba1a541e580af01120f2400d8029013a470488480bd1fba1bb40b88c1b009a347204ec29f00a70f24074829d03320154027804b0d2a0f2c02981af187e31348f78bc702ee06ec04e86351c4e24b47aa409d861e1bb404dc2d31871014e074829d03320154027804b02ba1a540ab83cb015e019400d839d07860e7c0299133047a026c9d58635097e130426c80c72416027204dc19903763804021809b002e4ffc1f7809d8b8e0272029c199050202bc02c92eb0362380405886ed00e23a640298d3c809f0fdc07c842d0836012c02a83cb27320314027839f266a42fa062c3f701f207049e689c6817b219c51640b1935e1e940388e991a7a456c74d407185ba0ba44fb404b80aa030c02a808d009601540ab80710162210c07e901101b622fc3f9884f08ce06dc34288a5060102c6038804b05920f2c20d842d0162148c233895512b6297c5eb8a5914ba274c33d8ae281630154038830d07e20f9c216804b05920f2c8cd8467118a0c04412839f238a0acc2e387c9107d01c602582c90606129c03880db0836013a050c28305222bb2038c1570096015495e88d10096015495e82f9061e2314412839f10660c0c08784a705920f2c207833b107d013e1e5852312aa28f442e404d8042471c026404b80960e7c02a404b80aa023402580bd00a9012e02a80c300aa022402a8157079603a41e4804b073a0e3c14f830d0646470412f804f06020acc038404f861a0bcc53d80c4809703e414e830300aa11a4027809b22660be40ab80c904be043c41988df054218fc0cc83c905921a541e580af071e0f0c21292bf0376006c9d588f109ea00a425f84c1107e012c029931e8097130449a804b1ff637f40508dc080970d5c00f804a81433ddc65a409ba2fa4ffc1f79050809f0a740ab80c904be20cc1e480e90d2a0f2c1e18059009e4ec40d888f2809f066405781bb02d6006c014809b262e24d4027931e813b29240298bb880e31a5408782f30b8e2d7c3e4885e80b3454c9cf81ba80ab01540ae88c500aa057443c8157013a210c03880590d8a006c037820480b321e402a91cb00e2438402c8879013a210c02a815d0d2a0f2c050913300361b2407680b107de4f8c9ff869b088e4642058d0e110f2015404e884300e2057405840ed82ba006c8d0810b01be1ff42918a3d01d9042e0ae83ef04164f8c34d89f081db057406389f523b63c247188f031b263bac7838f0b068e27c473184e706621714305874a818f19b49ca86728163006c8cc828d1bb501c6870809d00aa057405880710622042a038c87900aa472c04e8879016244cc11e90e100b201c4421805502ba1a5406383ef27c61a6c2ff8a3d13e24a8c1518814818f02c443c913300aa271a058c09d00e20f24870805910f201540ae815701da03743628b5d018e137493180b0818f055c0ae86c51086006c03781eb018d03b643c80552396028604e83c921c2016443c884300aa05741e580ed23c6148c51e8e0d144d01c6870809d00aa05740508311021601540ae80a1013a21e40ab86c51086006c0388c2700aa0574050809d10f2055c3628843003601bc49c83c9018f1bb412740a190f201548e590e100b221e404e884300aa05740ab80c70142006c1f7875f27c64ffc34d8b65147a39ac4f883a50baa01c450b40a180aa438443c809d1086057407683c9014103b602c831313e22bca050c05510f2438402c83cb23c61f9437680a0818f21e402a90e100b2055c3f280e7018e0514346869f061e26042a68260818f015443c815d16ba466205fc98508a902c64888f45066502862918e0d1281027607b90e08137443444e40558792027405f80b100aa0274050815701360c3420c409b88321a6c346869f028215e415b405581620274050815701361b1404e805900aa02c443c809b018e42dc34488c7031e1fac1788b771c1a088a04dc05501364b9400d40c781621a540ab80c706261a6c346869f02820adc5bd811e818f02740508418816302740508879016203b406380e7061a01540ab83cb028a026c00d8467117903b60ab88ad118a1b12063c0b1013a)) (q (ReplayFast.packedGroup 6 0x1a5c02044b185e61c5218dc427063512060aa804b12ed11de0a986ee88c33f3c587445b83c6308a21ec19912f1101e0b58480822b118408a437d813624621afc4b10edd0cf626e8bb0858f012c4c542a3897e0df4484425f8342303a117c62f08b5081632592d883b3056c84441798b960772090d3370796004c35d866b0bd2237207fc91301ea01169f890e7040a011489c891302b203a439789a70d860c3469880ff1f4a0bc45d340ffa39a41b41e5825f12323d6440940a7a3a641ca022c5b12272011417993f104720f2c489830d26721714074820521ce05649b580a726ca07647ac8a71145a29d453e8179045e386a053c33d17fd011689c93f121ce011426d85210e3e1764279905926d642141cc830d0d8616c44768205122605641e5801301f203a40a4866901fe004441687d9014d03fe00d85cb0412029e7ac82a2808b0f1c361830d12264fc42d8877701d203e407a88ed22720b2487381590796011403b839d123207f41788bff014e482c5d385c713a9029e4ca8a0310a627e409085be808b439c9b58407122603a407c830d0d8616c4476820522724fc40ac83cb0026011410485cb003620b405388e5031a11dc3ed920b08ba181421e83fe808b05649f8913921ce244c102830d0d8616c447680f501f21ddc07f936b078e101c07483cb06020b1c7ac804506be181a022c013008a006a163c91301d244e40ac830d067a19a4415404597fe3d640228139058e0d7e34782a38fde265207fd36b078e0f04164830d09ea2b64274813d205a0d7c07f8011241620b40ee82a31eb227745468a351525101e87391d2840b16d4203891301ea0812203c5af21ce1b0c89c93f1061a0f2c2b688c114ba297c5d385e505e20e7c2428d90840b439c361913927e205641868d31134e081432b856b0ab6101a102c3c710860e6c1c6820516bd210e89c8571060110ce516814b086628b45298ca9077e296241fd1f521fa18c42018e269077042c7494837a6860702410cddd097e0b660c3823c838b071416c82aa903f3fb410a4815902a206e35886b31609205659b86b91611204e69881bb14591ed602f87f90f6a14b40fa8023089e031a402c20f18051ffe437805a8ffb0f040b247ed84863a0a3f5c1b9075e4bea0f3c7ff152a183c0f347cf9f46207c85647ad97fe04ca2e9c09b0ba5127624e8a1c8d2705c451c4227a11e089c34981968f4b11444de476da552258428d469b8ada082a0c7d203124105c6409818f02e1189670f8d3d005a34f47538e9906231334183413b975e437a04dcbc701364884632409f908a03d44c0409b813604ec04f8c328277026c188830d1479027e188875f035e05dc34d830d14d9026e312819906221d7c186813b0136027a09dd1ef02760c3444246258332078c04fc3fd013d08ce6e98d8b03ea3b82083c6250466041a372c4bf09f3061c517414f89ba13e40a746c989ae1fb234fc04b00260f5c46741bd837a036a289c19f0a2509de3478687075e09da341c68704da1532145c6b7060a0a2c2f986830f111a5625386ec88232634208448f87ba1bb219fc4ad09564f3c19f848e8d27145c0e0468d83622fca072c0e508491a2e29190590265198633288c28c9f012c4db436580860d9231ac1b30c1700dc7db45ff806e016a2e9c0f30ba5178626485dd835600bc16545d3809628a22d2c6150b49021602e8f750dca1eec909808505b632d2060d277065e030421145cda4ee023c03184188b8b03c407489188b5b215405e4597853e469c7e3928e8ad300fc2e6455b905e21d2287c02d033a0b2a26fc4fb1f0a16ea254c4cf0a1d08ae115867485a70efc9324169a64e0d22011c02323ee0b4a04dc30f0135010609f8040818b128c25284a909ba137c2b4804b02d203142ad839b071a21641e6859b0cea0ffc2d690b30b2e0e1c206908d03aa13b22d6c0ab0626423443982c48b2f42cc1c3835d0d26006a2adc4df02d213742528573060642fc07a88a123ce1cca062c04b02d20e7c2b484dd09ae129425080c501ea0a6414e8191047a34c41d4c4852819031626e84d70a9215cc18190bf1d4219846bf82bb018905a6025839f0ad2137426b857307360e341d4855b0a92472c32481688ab715cc26e855a875315cc26e832d0ab505a61648301216205a42cb83a913ba261c5108a25276e287a1d4c5ad138627241d489be8b5b052c03e8a9715363d7454f45979b3236a41288d708ab70c0c53c4543931e18543098e148a6b12948f344fd8382036a27cc6bb09b219442ad85ad1036304a277cfc3238a08e2274d18f26c513066e188211c3512de0bb918e88eb132c2f087b8839314bc0e44467941a41fc89d444784124f740e782fc87931a244b243bb8022016e025805a86cb13d49e442cf859e03d41ab42cf81ea3ac46e88f55263a11d476e8dd1189a094c4ca8ea1059e09a496f803b05890d5e7ee9310867b242c07480f10d1620aa19bc06703fa0cce025808e8637115c1ed88ef091e1a3c94542ff828e09b427542eb80ae4042169c0231bc50b2e00f8fb8857726dc03e8a08856f0ee42cd85970b1e14d434f86910d2e05b40ff882f066e20dc8af84ef0022177416283e7083224444ba80da8547112488d428d9cfe34e40d58dc284ef09c40c842638a860772130cf891bad097e459821f028d088e27c83ba8417) (ReplayFast.packedGroup 6 0x489c21f84410d1e1a140968137232628545088b5315fa0f0c1e08c2705b626ec5a885490a3a4d3450d8b0c89ab10441f0806108e611bc238846d12a20fbc5a68b47184e13749f1850b226617b434b835d0a3d1046030847308de11c41df841107de2d0421584d4882301841f083fb07de29140ec43e180c20fbc20883e10762142a1f0c06107de0fdc1f08411013e135687b908286370c6c34385ac882310442398471077e2c5a208c46f08e211b450a837716990f861f08645078e0ddc50a43e1878e0f2c009806107ee0fbc1c5847308de11b41e08b470d32135426c83e109ea104226ac46d08e60f0403083ef071611bc5a391c515f61a641fb8f9715ce0f2c009838d0ca2209c99b84d48ca30184239846d0bd62d2496d8b4a8c8b11cc237847108da2d341e28b408b5b1a1426a451f89ba196c2b086510b59114e620834387fa0182117d1fd10a62e620bac4c706910186030822f02ea0d0c5df8c67072a0e245de878d176d0d0e1cc806085a711c4236875d10a505a69be8cbc80c30b4c3be834300421b84025878f18ce05d41c7825100c2343428f8cee80c3319c26883490ea21e443a5875702ea11bc236816908a633d464c864500c232dc61481fd0b891e3e0ba8c6717ce05a45f5477d85a608bc0ba877d18cd0d0e169822f02ea319c1a1877d9766333c664878d0ec70e3c65e43438efa0b4c0ba83431a1a2f9c013851f0ec50d0e0ba8c6706862e745f580f504a232621a1cc6709a24e143c8875106851df6169822f0dc2009c5d24763871e33ba0b4c4d102d11b8663384d1045e05d45df8bbd02d305a49c2451fa4e24df2169c22f073a2eb2117cc6710aa132c117802527020d243b187510f224e141698ce7071633f2169c22f18ce21541f4802509960d243a88791270a1d2c7c18be704a6092c6578c7b1f8e19dc1509213184908be11783ed045e217442a8c6705a6339c9c3877d0f1e4e141ca8cee85a70e24117c85d18ce215465e851f10ba32f442a817518ce11cc238885b199219049c287910f7a1b8460a886505a608bc1bb83db16892196432837707b62852432c0730a8a05d4237847108da41dc5a68b5920a2459242dc85d10b5147e6608b970a3d2176633885518820e5423992150ed21e4462a485b871632f242bc47308e249f242ac17518c1147e1c58cc8883f07d41b54175872e31040ba8c6709a21d8c1cf8bac85f71d2c511835482eb0e5c1c68855073e319c5db8cbd02ea0e6c6774175a71e1d2c365817519ae214c5c780f501ee107a0bac85717ba4e3c3a58779270e339c3aa87110c7e00941f380c519d60bec67985b509ea147c22a819902ea307217dc47108da0bea42bc46f08da4ca49c74763a6f21d8c668441f88e211b4268802506921d2c3a887570f0a4de46468ceb0c26107a17dc2fb182d21566338bc9146e094461a485388e611c49bb484f8eda496a426c78925822db2424c1512689200e0a58802908f056c9e746ef807e1bba0a7c66502ba053a422c4cf216a378a397cdd11db6362476b85d91d9106a631b81108347379c6f484311bd9066e0d1819b0352391a0d1ce13034636e2011c0230e5d1a7e011869e844f008c113414f8046053a3d9c0230f65173601185cc8b97008c2e545ad804616b2208c0230821030601180c08ad3008c2b442ff80460bfa05ec0230179210e0118bb482af008c0ab45a38046168a415c02315d5209601189f08813008c2044813804624a2006c0230019201e01188d68a3b008c28e453d804614f2153c023054d196601186588fdf008c47847e38046228a3edc02311811f6601188248eef008c403471b8046238a377c02310ad1b9e01188988d53008c354403f804600fa09ec023027914de01185368a67008c29944eb804613aa23dc02308f511e6011847880cb008c032446b804611aa21bc023086d10d601184348847008c2114639804639aa20cc0230831100e011840287b3008c1ec43d780460f5a01ac02300690f3e01183ce858b008c16241478046051a0a2c023028913568c983db26550c4e01183cb00263ec41e78970861f00e47db424184822a3a186c0230b960782120c07d140d04d6011813483ef2ba431c41df8fc62932051c02303be076c43980a30589079638d88e48167114405941af871e24220bcc0ff053d05860118178813b2e8c04e807d090a1bbc15d411780ae1b42063c09102c1026e1c483bc8047008c6329221178d008e1fe8023013624945e38c3f035e067c7aa409f80960f32011c1170eee30fc1878313187230349078c4703ca43f48f781db18be2eac29384cd03ee0c3c186809f178e008c06382e712d5079604d81e5143608320f2cc39186648741208c2e822f13540e18777187e026c04f81e518722f1c58c8bab18be1bcc38786e7022e0e6c62944d58136027c2a48777038624e461f8bc709aa2eaa3dac05700351dde62d877718be026c5e3809f124a16d490e8c2f061e0c3417c824300fe20c23bbcc3f178e027c04d8bab124a135626a80251bc61c3c3a983468edf012c4c8472f8b7216c4476471f8a1a297a38ac3a307824992381c14d18211bbe28689b48d073a1453c8dc724c61c0a10cc5830431181e35788908bb3133c3da45c581361712115c0ab045504562bc811484c7098c86842d781360b5a117c6bd045d156e34b86828083))) (q (q (ReplayFast.packedGroup 6 0xfe4751408f826e04bc1e0813c80cf037c13080690a3216d41e58013082e104c29f83ed011e019c151408f8796004c2da806904c2104c20b851907da14fc0cc801707de0fa438a8a19011e078c43442a387d20e8a130c38f00d2011428c85b50a2e0f2c009837909d22d5406f83d90412123c4f1826100220e1481642618a2e14641e5801313c6150429385b500d201142748b5507b2082487381990036015c1ae803d036e0a0414d823d058a0e241518111058218fc1308815150e266c4408a8087b3037c03485190a2e0f74824437980d214641e5801306f21514177437980d216d40cc83cb00263d6410480df27fe0fbc1f6801707d2217c50c844a866b3ba40f48e5e80d30fc40348906857f0f2c009859f0c7e25c429384a883af12ec3d289c1089a27120e9c3d90b550616017830715460b2a09dcdc91a3a19346e54069878201a402290e707ea14649b085b503320f2c00983a307ee28641f38a510f4e2744106820917824992034c04501e6439c075851926c206cc2da81990796004c03285d303c6006c014818502750116034851926c206cc2da81990796004c0e99011008a075c1068a5107fa0fb41fc8871078e28642e38e9083af06642da8177036614649b0806903ae074c5e58045057e145c1e5801315222a0402989dd1d1e1acc74285b90b62088c46a8695094e1cdc5468a7b01022a2a15fc3cb0b3e0824847899b1502014c5388bbb057e32ac6e28e950b0e2b4a113c5d91d21074e0eb80690a324d840d985b50a2e0f2c0098045081e27440c282090036073c0e98447097e244435d90a508f5075e034851926c206cc2da83cb0026078c3e287e51eb2011422d840f05f224440c281d68447011418141bd82b61b12034c51926c206cc2da8199079601a40148183030a025c0f188e90277103c6e28e951a76133c16540698796004c00d851926c206cc0318067044e16c403380690a3216d41e58013175e4d8428b813b0b7220aa0b7c1e31f1e202207dc26d04ea06da01ac75f0bd6199401a804b08a500d6025837905f619940b7803524c60ab45d782230cba1954443827504da03ec0de8479066a04ca0dec16f110e06f419ac05706690e0627285a481f719940d7926305e60ab4111837905f609b407d85df094e06b448d899b15122a0454886ed19410de633285d102de012c0d783790bd6162c2c9822324c60bcc0d68b8b26750de60cc86650096114c0d7822324c60bcc5c589d1053620c2111c2f524c503ee01a8f970cba195460785370c060bec0b786650cce232c1f583130446012c0d783a2806b012c33285eb02de174432a865d0cce06bc22983a30ebe0de401a858b084100d633381af08a60e8c32e875f02de1954443838105f609b42e8922906f211bc00d8421026603ec01a445388a6498a17fc5d108a6138432e865502de162c17d823b0c0209d40b7858b05fe16ec29087fd036d114e24185d109c205bc22985d1047a0ab4270816f08d9120e2e8823d055a13840b7858b08db0bec1c48bae835f498c156846d0cce197432a85d10bd6048420181ae88e734fc7aa8d1c84c309846e48eb708e3007c422426180423d54130446f8cba19540b783af04ea14f44b8446d8bd61744931823d055a05bc1c78baf05f6114e2c98421894e0f32208c3af03250f967aa8dd686f3164c1bc888687ab09d4275437581222122145cdd3049a3a42000c00105150db60008f8686b700048ee435580021b621a9c0010dfd0d0e00087a885f7197432a814685b703e4169c0f7038108be46d88b4832b18c423d403f807e06520cec699104d05a63668a3f12022c2c4d28c4501321e5c093914480c342fc1e58061167226cc5028b05151a01f435690d90126030e1e08b1a80c342fc1e5806108a22a4c4dc8b0b00fa1ae486c809307822c82030c9dd13ee282c24089cf0e8a1bc403083cb1416171c15d85e50906280432585f7140501861e5897f227a0f044ff400b967226cc5028b05151a1ab4487812710190006000850b189d000e45b84248003114c03083ef000211c42368002800311c42368be100022dc4010842108de11c43c087850ef21d4424a83d2800300045ec82db0072030c16b80058026006a001d255227500060008005000608ba003d0110889001616d847308e2030c009800306aa00a416b801a8007001416d84d5071e000a002c001068633340b491fc800300141a182db0002331400587650eb2215c5fd82d30c6a2e22000c2db071e135400080038d961d2c003875b0ece11cc237800309260db2003ccf119e9000616d838f08e611bc238885310ae0d541a98007000212441a4874b0eae0dbc5c786351801002600f819d1bc50016002800905b60bec1c78ce685f70014004834319820b6c17d839f1a010bee2398471099a4df4001875705f505a63ad876700170b6c1cf838f02d2333a004c3e500c1001616d83990012001403083f719890026238846d00121dec3c184208013001416d806108e611bc23883d507a6002c004849b09320d6c3ad876706ea0ff43b1400588e611bc238851f07aa0f4c00284108a3f11cc238877b0da61d643a8835306aa12445114495892a0d22285c3f700c113561cf82da8823002424a859506a90f8626e865b0ac214dc25f42db89aa10441f0845306820184340847108da0fec1f783f72162) (ReplayFast.packedGroup 6 0x10cc13e42eb886a0bac0cb428382aa054c4d441bf837e0a0c1488aee8b17004c2ba83cc8ad741441f1445388a608f216ec2df05ba27722b3d36f17c5156601080271a390cd619a8dd88aa734746a782531a79154607f89ae8a7b053c364424984923d7a29bc4a50a6d12a616a84a88927196c24943d58d0e0f5208cc1190a790de614d83788637109c18d454182d620820f6c0f514c102160f680848a7f11f45914461862a118229ec29b0dc9066e0cd887c867f1a1419f40c981ba032202cd24500b10ac696b8b3484eb153413a82b08a6f12cc2e889108a434c3c6be43a7933a0a1c4cb40998132311409383a70f2d147e16f914285d30ba4851451b9172463a28cc56f119907460bb81d08a2f0bc48e54491898e1242260cb0905be2822219d18520ad02860508432888311041488aa688832a841438ab488672b5c1438b12826f110421f8137230d0e466ec8ee91d7236442e48390848b255441841858982092c1a2413b830a3d5409d41859b9234fc75b8eab099e0612109c213086609146ec450b80460702137c26f04360512188c02f062113e607f91c084f71a3c43f847b04f513a66b38dcd1b921e7c1a343d782720f5a15fc2bf18fa349400e8d6c8137004c04d83cc89ab2b645888f6281672a4c54680b3150112ee356863310310a2e1458ea28953040c8c0448fa79a41ca20bc057091d00ce01c803286f70f341bd83bc813715d404d412f81be04bc20b44a389ea2e1a250c4d9268d126629a9052815313d41f540058bd20e341df85730026164c1de80a90d46001224ac6652211124e21b8134892348d48a68174891f1ecc00d448189021b344fd4227a17e25b20d9c2431d01068e6eb824b1d01016e0b5803700b606cc1fe805b03320e541cc83ed07121f144ac8d7d0346209410441a39d1e068c24782271d15123e4f28f151e4a3c642188a968347150c0d18a96890713dc1f540e581ca454a23cc4db07d511c6238802309ee4e5c23c8559042511e606e84f7047a12941f5447189ee4c5218dc457063511be25584a307d511b606f8429222d100e20183ea88b70e5473e4453908608fa158c147056211ea225c51d0cb610dc1f0443384a21fb2209d24727523f0a206c4d703810fae29080230a350fa62968470871719cc34942739f6218bc38a42298b72008c2c887ff004609cc5e58f93211e16d42b3859101b6435c07f822907d208341f5838b023e0bf21f5c02301b616d4114827301fe2f2c847859121ae3e4c2b383e9041a1c5443082fc87d3008c06d81fd1bb509ce26c83fd0d1508a611485910a9908a62c880230ffe008c2c883cb00264dac1398229026604fc26d8c0a84e7008c06d85b50b2209cc13a814708f6072c43f820687bb17fc44443d99f02488a1d0c04b00250e16025899a86fb13d41ae43798096004c25084ab09f10dd68b1891686bb4e5c011909c856b0d6456c82b516d10d662b583588493094c12442b591720bcc15a908d06b30644373900d12bd0ad62a2890b056a1bba160c19111110afe0128021004e344a153d0ad030e1f3a151cee90c223b92130c41b0189088e01181f38ada233489f812083d3296c52f899113a6121421941db8d7a43ba0b6c53b22be01bc94a87d903e607a429d81db0c6205b20f9c5b503e505b68af80110a76076c0b680c509fa016c0dc87eb104224420f9c4d70a764a54486804b107e1af442741e9a2be14ec94a806f0589074601181ba82df012c61e412f8096004c7f28039065e006a088c6b3109101a65f4902d0b7500ce01983bc808b2af41ba89b280470f1c011403d85fa293c181402380d216d40cc83cb0026011408890e7004636b468e8dd7005a0c446e483fd07f2286401e91db05fa371a01ec3ed07f2374c8e285c6804700f4088812f21ce16d40cc83cb0026008c7aa8eb707da0ff41fc8ee914323b8412985c717823a9a097c069008a19a40db829b01e203a42da83cb03c60df47ac812f0fc9008e01e811100d2011433481b7053603c407485b50796008c0f181f303d207d41be8f651afe04be2e581dd04461aec15340238222145c0cc8f55025e0ff469f801f057e008a097c1110332167c0978d4f17c60e84296813d87123b42097c03d022204bc0cc8f550dda01a402281b7053616d42cf8253027a0fe469f89490c4a0e8411c8a4f055a0e4c3bf413d82220664129824b00d201140db829b0b6a0f2c009859f143204f469c8d4909de171a09ec3a1003e14bc2a894131cb21c74751412f80d201140db85b503320f2c2cf8edb1ba2019c6a382cf003e0ff41fc8edd0aa23b5a088c03d00d214640da81110b6a0f2c00980e700ae03bc412801b00ca082438041119ba23a3c1288243049a3b7473d8ea1011f00d4507403d80d2011428c85b503320f2c009859f007a3b6c6e884cf00ce023c1d085531a8e1efc0da87111d1e1bcc1288eb107fa3b72047c5270a5a14bc4138ec91cae01cc04781b7059e0fb4454408f8d4200e400d406782de46aa01ec067007a004409e403d80ce01a402285190a2e0f2c009808f025e103409e8039007a06dc1ee83db0b1616e41ac8111058904f61e0902c825f019c28b85b500d2098404784150782011485092dd0a320f2c00988270a7e06740db8199025e04b4162412f8796004c006811103a20acc7c787e50cda449422590bf0c4a)) (q (ReplayFast.packedGroup 6 0x148c0b6816909b6135c10485b104e619641ea82128303148c35d810d08e205b426b81fd0b622ffc1ce827b1f6104360b484db09ae0434104818f03ce060438b418f82da0bdc207410d831e135c252839d021a414486f41e782da0bdc0d6418f82d2129411d821282db135c99a416989ae0bd4105820c821b08fc17a820b149d042e8a883cc817b0da41a78bc2814b12c41798041207101fe2d1854c808302f407a807f00960e341e680130082135c3b686a3120901060b4804080ab18dc08689e8808301fc0258a37079a02941d2838d072e0e7c1cd810b0082353c6a48d431a2a0aa402f874b0eae0dbc2188d4503763474313824b1a710106025807f146e05b41e6838d008202ac33a8361002a10a4062404182da01fc02583cd074a0e3451b839f0502152410187570082361469990bf1aee015413084548083012c03f8a3702da2ca48d183cd014a0e3408581990502152400e82a5045e1d5437190bf00aa106c06286c7100e010414d91c900a218141818e1f0052063a02ac055056a29a42c18b05134a054c0f342b5956212d455e4203809601fc51b816d079a02941cb839f0e96080c1178eb906063a641298dc8854b0e5c51b816d217e0c0c74c422f98424e3c77342039b1a30846c0416d80fe012c51b83cd014a0e941c68397073e05a4101867500a608bc32f816d056a36346c08d15054a1d2c61042b5856a396c7738ecd1a963ad4699801d09a24e2215ac2a50e960aa46108ead1ca23aac02f853107b10aa66a7938f1a7d0a963658757054a488c1688d42854b3aec6998e52845f3a9469e8e9912f63a6a101c10b0376012c2b085730026454c28089e2814b012c00980a5118501fe51b84a711860e5c21684a700fe08bc10180c5073e042c0cc845503d6159a117c07f094e2ca2101c46300fe080c2138b6b094e0c0a101c38d08c601fc2168b6b070e07a685882f882d30a74085c169094e042a0b4ca37021605a4815842d1fd6031418190bf073e115475281eb174505a61e3810b946e05a405e804b00260f341c688b90216423433a818b0a76454c0f480c513c507a60b4804b017a0e341e6810b0cea454c20088b9211a14ec009859b067a09a41cb839f0c7a03dc20582bf03d2306c14685c9182e1d2c3bc91eb1b9e35140d58ed283d302f402583cd02d20e3445c810b211a14ec009859b067a09a41cf83a8821702f402583cd02d20e3445c863d0216106c0f48a5b14b2264451d832b145907a620d8281053226bc46485f88217012c05e863d02d20f341c688b904d205dc140854900660a9440a81e90406042c76c42038e260ac43d88dd517aa143456041e98faa24fa0b4c0bd0c7a012c2a483cd146e463c4448a5b14b2264451d8485042102f62b88168807300e405e40a989b602a20f3c05521a63562035c06b00e60ef20b4c56d01fe0a04097c04b078e002e85f806100164c8c0b487f713ed00ce07f8032814b00141da844a806700cc02580a50d7e15e442c829d22120a640ac91c10cc20f3415a8889231e29740b6839f03ce28b2052c033146e00cc02588590a3a0a7414c83cd071a22e444481e88067169c17783c102b23f6c3438325025e103421a82ef04060aa4957857b0a7200cc1e18455211a2ca45c3923f10b2029428b801b23f649cc31c40a5814a08bc97d412f886a21642a880db009603fc0ac8013065e3f6c3438689025e14f41eb84588aa310d417788590ae20f0c0ac8fdb0d0e1a24097853d08b204e42118bca8a7b47ec80887e28a2f164c22c4435886a12b428b8ba90a6708fc109443581fe468a177c04b10b210d2154c0c5040715c442c809f239607fc84683c3071a103417781b9006e48fc101857110b2407c0ac82a90d0e1a242ba865122a61162177c3970aee15c49e6840d09464ec40a785650736407c17786850f6a45bc1c3440d881a1fcc36188368a4b27e459b451d8b6a1b220a7c023029e123a210c6d70a490b8e1c783bc8133114404c42b9829a1134878426d8d6e054403e8c9b05c62a64487415d96120b9c504400d804605e40ae82b90019057601181790a3a11bc21093dd040e09b40ae853303c216e42d88a6f02ad0ae623783cb0026008c26b85b30c02240c8ef85fc801b1084106839902ba008c8e99073040e14cc237921b27ba0e3c1ce90b101fe03e414f83870d3a180c1e58013004613d47b180ff116203c453682b9001914ce07f84210046254c14f451d8ae210820aec4210ade140c106815d0d35108614083cb002603e42da8421078e147435d85b10aa211bc37680df1026136499a451d878e16d421089dd050203fc05944218fca39740f183cb1f1d05760ae84210d7619c489586310046474c26c936101fe290c14f44218d761364329840287c31aec26c8655080505760ae856d232214cc0aec39700fe147429e866102ba19742e888c307c2012c00284208cbb3a9473f82471ba9196e0258f8e819303248f146518096004c8be818f00064dc42ba86c5055e22aa326c3a5240111b646c846c8c8b133c694463589e62e1a319c81724d90cf626e833d0af518967e3893a8c03135c82c41bda0222f2c0de4407894a12cc2569279080d171603d811a89e30d745d484f309e20bea2ddc04b0b8916b6347843e8ad70be42b5830282e305c454945a58a16036a2cac8890e9110d607f83cc8867) (ReplayFast.packedGroup 6 0x6642cf81510222024405a80d50429044603b811107820cf2088c07b15821acc18a81871091032e4b1831702a226da05cc05300ee01ec1e5899b152229c43598cfa80a701ec18a80230332167c0298ea51b8e13246bf80b90ff21c2406540d5803e07c2065c59f15a502e60308ea6815f054419e8849016e1acc7b78a090e864242052c99b15220cf4088407b878e01ec87380af004601848e68187160a0f2c4d28153115e2c245fc8b01161602e41708b09014a187c94c8b0281731124879873a815f01ec8738b0b15e20f1c58286f713ed0296826910a80f701840118039919a16348e693370625003e03091cc800f281c03d800f015e001c1768b3d096212542eb4007814a001c01c8e45001e3a8a057c0a5000e00e47228a07001e2bd416a8ea2814b012c4da80a501720902052c0070072391400780a5151e032c6c540a580722cd402589b5000e2cbc50382c916621be47b7913d163a1bd43c3873500f60564722800f015e2cf40528af50c520aac0e284a91f9643240e18abf15c208b41b482991f4608aa057c007165e281c1648039166a2cc437d87f11c8a187c05740cb800e2cbc50382c900722cd403b8b310dea1cd402589b51c8a01ec00782f705e22cf457a8dd30d56200c1258fca8173281c03d8039166a0bdc178819d167902be4758b3a80f700e459a8b07000e281c722851e801f012c01c8b35136a054c0038b2f08d22cf430f86ab0892248c49383cd237a0e943ca87970f361e845038fed0f0e3fa47b78747020a4d7c21d86f7260a31245478af50fce2c1c8838abf0616024410a8353016e02e410b802d019601e403d8587001d00e61588feb160e281c0a68b3b000e2cbc22782e70bca12ea003c03906362c9c22b8425077e2c740498a07029608bc16f8b3d015e2c1c56d83050d5a31243a2873d03b210b437887750d0a4364487900300ee090403c807b008e001c06a836907460fb421f40d58e6a248c493912707560eb455f83510b0a2fdc57a810321fe0d540e380d5229d001e020838d000d0b7e2538038845f00e411782b1894e2cf2117c2c9084a281c0a58039077e2c74049831b164e115c31f80af160e1ab49a487410e8a1cb43ee86f10eea2cec86c890f200617c412082fd0d5a0b2485883690522179489383ab0c2e2afc2f091d7045d02be9b98039884a02bc1e6845d00722cf459a90b3140e067637b8af480730ac458386bf0c5e32b40ce82df0272117c21280af112a0f3438283770b26489c1de83db00720f9c808419d85622c1c35f862f08be22542128b3502a602bc14080410cd60f3459d85df0bd617a42c98bf912d2067459342df884a02bc61683cc85630b7c59a930922861124213831d167a0ddc91383db05610c762128b3502a61ae418e87450f3a31145034427884a02bc1e64425809626d216fc2df140d10561c688b8881b3b9477386411dbd101e7aa8dee84c742c4131894322d90fae52c8a4d12b629048a143d9802620921ebd2411d150c4e030831287ab061c49f415d9612057459b43c5878a0f3e07f8186862711a418943c583c60f141e58f8f00c20cea1e2c0610f890f0e030818714a10ed6359883d1102024455b40cd845203321c3c4e1011d0dee1c3840f030e11f40258a830799061e207828100c206b40c3837b070f2ac41488ac086f7008c8ab906c830f0dec1e38815070e02441e58187076a243c1488a08876b20545848b01160a10740a984890f363dbc23f80b6870f0dec1e38815081e061c0d6802300c20a041c38b0916022c1420e8153091247343ca8f7b1fda05dc64a83a987822bfa1c3c37b01220f1c40a840f035a008c030828113a247347bd8177070e0b2428580470f16081c37581c3103d0e1e0a8809126921d1437880b9008e142a1bdc3cb14610dd6011906c830f06b42078281215a061c301897d07960dec1ba8b0915622c141e089a5215a05dc57f825f192a106c392879d25210dee1e2917e86eb0a0420781ad004601841ba841b06f623342c781a10d390dee17093090a210dd620782810782097a1b7c07b206d05760ae90cb141109d6030802327a50016025800480c30e6c2b682750b6e43bc07f8571217e01841818ea284eb03dc1cb80410b6e16bc0998275008216dc2d78133086e1aa48c8427594f209d410942d9895a0b6219ec09101262ada197c04106f227ca072d1530a020394212837508290c960dc859485df0104109408185da0202168c4d30c89073e4008209039e08e20b5c5910a3241641fb816a831b2b644b9840722fa06342af42a9828a16f413f40b38166277203ac6a300e90a9621789d702f611344ed428987f219ca0d4c2b3035109ee26d848284e704e436e86e684db070452e426196ea0c0a11dc54520ed08be0e5863a843b012c50489b716122cec1368a90841717641444203847a084a0bec58302f906d626c81890096004c1f58523091e4aa427a81b5094e03a404f857506f623d20f3c6b10c2e4154243418f812616047f090ba831313c40064181a2560f3a0b6c5830d5e16a20b4c4f707d6135c0b4810d02d606c427b85230d762184078840882d704340d8818102da135c1048523031205ac2c88773003505b6086818104e205b426d84d703fa087432c827316c204320c0c16d021a06c417b829e821b06040cc810d09b6078c41841818302)))) (q (q (q (ReplayFast.packedGroup 6 0x6740c0846b027506062cd912e802300442a0411980820aac2b285770af205740c0811903f208dc3248524830315dc0208565030205742bc82ab0562283c15ac64912aa2972158c0370776236a153c04103720a9c8a942ab80c22e1c1bc8522854b018404f4263921a098a141d3dd11b509fe5c987e884eb018401c820c82cb018426f40238712059424f802309b6051c3b64241861602441a9422f85261434303867f0d4d08b62cf800d00a605e2115c3e51d6d012e02583d8831b0e840c6422387420cba10bc04b08b102b602580ac842b0e843da410b8096042a102c04b0742145a101c3a1189507ee025828283f30e8429b41f38096162a0f8c3a108d907b602583a683cb0e8420b409b8096026a0ebc04b03ad076602585cc80cf012c033409d8096027208bc3a1022d07461d086d0838f012c15d41c5874221020d7c3a103d906761d08a5483170e844134189809612120c0c3a1145d025e025809682f70e84443416b874222a20aec3a1122105560259276828f0e842ba413b8742239a090c3a107050476025842282230e8445d401b8742006a06ac04b133d032e025899c8187012c4cb40c18096266205ec3a1097d02e602589a4816f012c4dc40b580962682057c04b1365029602589a28133012c4d5407b854a299c0bd8a6280d337640d38d4e80b339fc76686331da5014e0058006809b0d7c2044045851e167201cc46900c200e47d89337001601140068178808b002c01c806120a219cc7d8862b0c6201142578b5b073200343d640458c16290c0bc82028073002c0298039008a03fc02c81f3009a0f84341403980a600e40308069139a0604318921b00c20fdc10385a480d31aec32a806909b2100a034c65500c20f2c0d780530072002c35d8399026610444af8011239a22d202cc06105ea18c44e640538bd60624030812080731aec030803920d901161e580c080730fdc0c48228801b0f1c0064013809626444e98a59013228b2006c3cf01fe004c58289f7001a3dbc3cd8815008900361e0800d0342004c0258b0515fe120401c88150d3a004c4fb80450f2a3fb43cc87dd1612002c526806125b22c042f88bf9010e4f042818c9515624f4c457400d802627dc02589a5160a0f0457f913d00fa2a04240800c808b2c2408e93d708364b648aa8b02801b004c57f89f7009626940058a4d008a2ac42c4800d0d2e1a442d8858d111205dc3ef87250f3a31141898b0a801b004c584800b00c2003402988cd0a06062404382bd160203e455540539612014c4fb404580262c244fb8591232a00340228053961629ac6228451040a19ea022c5911612002c03086bb119a218c03485030312021c0b485971601003603082c905c2003446640398096269480183a880270f1c0298281008a0c54005804b14b226cc5028b3702a21c0c3a087450e7e1bc43e080af00262ce42f28851165a192c59285f100f5004e0228a05009626cc0298315102a004c1e08b1b0126243c546806108d2257435d863f01ba00e40c4905102d20af423d827e80a7002c18a80a5035a1acc029804500963dec02c817702a230443a2873d0de23fb41e38a59140a02bc1e08b1b012632544878abd031612e4546800b04520d740b58e970bca2ce2057d0030185029602280a480a70114025805900a602961e38b3680b30f1c4d940538782002c18a81ad02a230443a086b30c061a1c2f78045060a0f1c52c8b1b164a28140498881121e2274029895300b201ee3ee872d16724c842f286a703560962029c73d1fda1d043ee86b300160c540d680610c3643d4029404580f612d43fb8449008a01840258013014a257420d86bb07c6051c317853f1f2e0f0431240a58d7201ec25a87f70892011431f847d00c2012c895860320a20f8401c87b080f70c540c3404580961ae4022910308fa0c5400581ad02ba1fdc25a841d0daa106c8aa8a00808b01144dc403980c200e40224059812601842cf889508d2257439e8fed0e8a1dd435d841d0be22af42c49127042e3f5c1a1836903862b7c30e8547195a221a029c00b062a06b425a83d5056a2cdc4b38b24808b054418a800b035a2cfc18f87450f3a1dd402283c1078e2c8459c91bb0fee106c2df844901be4a641ed80170d1e02f421f404580160c540d6891516721fdc48a85c6801701ec18a818700c20f2c02282750b220dd436081e5001501161e5807b062a061c02982c901961cf47f683c1078e01148a189b3157a2c6c59b83b5192a011c0e840458892014c02283c7078201ec18a8023033201840528b5507120f0c700822305fa171c2fb805901ea04ea052c44900a60f1c03d831504461124271407780c20f2c01e82ff1f61011603b83cb00f60c540c380530592032c3a2879d016a0e7417c838f07820f1c85880a5102a0114057897f057226c205ac077079601ec18a818700a60b2406587450eea1bc4011859f112a01848e6808b07820f1c40a804502aa12d420d80b5134226b43d890eb069e4a7205ac33d016d014e0cc806100a6078c10680b51b8e0e645c040b580f60c54170802300c2014c99b820d073a2732029c07b05ba018405c8e5d079601ec18a818701961cfc390873d1fda02e40118ea500a601dc0e181fb03f2130c05a89a122460f044d640b583860f2c03d8315030e032c39e8fed0e8a1bc40118ea500ee) (ReplayFast.packedGroup 6 0x64c06484ad0b55003e01f8955001d00fe012800b045200347c2400f804a00fc00781871d1d00fe1e28156801f002c48a87d501c608a4007818d0782068401f402581ba08b40128133023a0fcc1ca812f0042031407f80770425047608e822d004a04cc1c4839501ba346c01080610e5d047611680250266002c06e8d1b14ba106c09a40dd801608b40128133122a00840308479015213cc1fa8389072a0b94397803f8836208a012c22d0016011c01f811d004a002c07f822d0042018406e403f81fe061c0908047004a078c116802100c2167c02d8341007e3d5409141219112009400580ff045a0084030812101bb28f406e8f7b20ae1f8434381d28243002c023822d02390096116812f122a008400580610b3e04e409f804707760f140a781570336225c37690ad050a016c012812117e228ac293863f060217dc1664157801628b20a7c0f7027f08b409f4139801608b407f8187027204cc023811c8273008c09f412f801a002c0bc802100c204bc2dc85b1064e083451e811d1016011c1fb80da825f002c0bc802100c204bc07f8a3d0baa04e413a8a2c82734f5444486bb00160592097c139001603fc51e812e827f002c06d83f5026504ee1ca8dd28273008497f40978042018409c4021804203d4005802101fe011c0c380968073375c6e386431bb1008611683cf0072018474a8d3b0b3e00841cc8e868043078c266802124820d244ab8e8b0e9e39341c987bb03fa3a443b88e84807303fc01c822682734f545ba413587fa1922091cdf1004a203c24b8bf0815b01b40564025804a253a090c0610b3e04846f892411bcd0486030859f1eaa066c9208122812f047469d8fb7012e078c305805b111220d208ec761000a016c08e8dc5004e148c2cf83c5071e0f5c74a411d9b8a148c07f859f000a1f1402d8027023a3a54515863f044d047669d85230b6211bc002820901ce03bc3ff830d0fa60472045c08b088d016e0098e86802b066401183dc802734ec07b8d3b0242016c01181b900460ff4747839507320e2409a8a5d0a8600541058012826b008c02d8888824738cc6f3819f1e2504861cb8e94820f400c92885e110990216016805d8a5e017400e805102361b6c36f8f830f46021408381c88163492c941867f016104660208f58822f04c4139407f80fe11ea086c4d9021902fe30780be822b018438d410b80c21152072c06120d903160309336817f0694310405b872e016a057c1d103ed0286502807d015d01d60208dda80df1374047405f867206543374055800a10b4019403f880e3c3a019c03f00660bba026c1c1056900fe01f80438246001201fc03f0cc6076c002403f89ba00cc020803f0bda173c1cb839b071a103c4a5403f8066010426e805f0aca0572019c033047a12b43af8041170e0c940028033047a12b40208b870472056c01f81c105d608540ea8b7d0d124a1a01fd041202200fa019c00500661af49444033800a4a940208397071a0e6c1df825f06e60ffa00ac84b1496229a009c94713c23d443098f4c800b0134030800523462e1c0218013009a018400291a3076e4b72009c043009a0014030801300aa00cc3638041037201848d280c5002a060202ac0f700a9017e03088c280ab01040e080138086013400280610082027c009816f211a0d842cd8015082a180c7d1805f08160e6c02a8157091a0564395405f809a0312009c04d000a010c7b188890026297a021c397073e018404f8c37074a0134002839b071a010c76f8d8b1d963afc759805f098e00941a4874b0d961d5c9118d3306e2352472c852708aa077494a80c500de1dda021c04d000a01841cd809f1652468c02085c70086031416980f712aa256a021c061040a04e40904005814201340308041000a1c6c9e68b870c6a128c963814f09ee085c09f827d138d001602080a10372001453c8041014206e405f8061013e010c61b85610ae6013432b865f0fd60ebc0bd80bd07720e341cf82b701ca04b403a832881cb3f6c17c81170d89010e02080a1037207042b0857322a6062c021804101ee012c07240bf8082070405040058ae6013403080410cca04d424985d1013e166c00280bf0005028605080610a460134020839f02163a4c6c68293038e2a42085c061009a0e7c1c68007014211a404f85490fea143404e864f1b16084404a8ac1022a4232050c0610a4601340208a5d073e06246be85211b1a18545bf8940809b04641fb804c80f701ec42f404d814201040268a7904260bc411c404d80c215dc2b2809f0082028408c815d07360e341cf804100c229e407b81ff05e2071441b827f01e6423402640a180c215e4363809f02760104050810b211a166c54184eb03fe1f6c6ed40a180c215dc09d811901424aa416d40a180c215e436385770aca04ec3ed822300c20e5c09d81990232106c2a4819d037e1fec050844103f62f320dfc1e3008220c20cec3970af204ec0cc81e3008206742f281bf10610676020840f1d2d060602081b9054e480a09dc1ad00c2148c08c841b008220ea08cc11900c204ec29185790302222401983ea8303018420a809e827715dc020813b0372128c03093cd013e01840a382048277046403080410af200cc363813b054a30dc0c0869125521faa0c0c0610af200cc36381190276051c10b413b8aca4dc48a980430a02)) (q (ReplayFast.packedGroup 6 0x2e446e740519d6a372469f85dd1d550086020802101ea2fba010c041036a343c07c91ab00be0ff43f283fb01d23d6402380f10b962a8c61087550dc61d2c3bc8233057e00840f183ef003601cc0148b8d00a20184444405f81d203c402f407383c618dc00681f5035635ec6c38fb502fe360c11d8d8480c30fec1388061025606a202fc04103c63d643f285cb043e0bec2768302809b0e646c68ee7002a010400681411baa46b40268ed904a6092c1f68ea51cfe3b4c1fc85c31dbe017c3fc8199111248ac13482af022e0b1202fcc5900820034386870b0f6e1eec1e885570aaa1834304852b0a520db2026c0731ba900561cc8013872a017c0268047002609440268015072e003402f8d911dc6176409e407380ea01ca026c397001a017c026807587321524007405f827637546e28dd90c220fd403a83ed1b9e017c6e8407592aa09b202fcdc50c22170c1cb800d07a21f443d78641098a00541cc8a5d23d206e46b38dcb26f6017c6e64073872e0032036cd4f0c82352202fc5c30a5a10c436787690f6e1b4c3c885e707a610749c140598fca083416e89dd05da01b402c805f00ed01664ee82ed22122a4a027c4a70016013c1a6805f07ea01642d380970426051c17c82af083220dc06d40598016013c1f68469000a2d6c2dd8073127a1afc23d866b0c5a028c08c8389013e0e9400584f9053a0034a098ba300b101ce02f85bb009e0fd41f68469000a414417c80f1012e03a480a8147028a0abc15989951eb21a52027c469009e0ffc07c85a700be0be4027846907fe002c07980eb0426027c0a382af0289013e234800516b6013c1f380730b760ccc32d85a70ee6084c20981990016001410e89930522274428889f7160611343e44073800a047c234804f00e601d4923821280eb001403a4073815a013c02f83e708d200145ad811f00e6504ca0689950a7e028434a40ad88d2010408f8075a0a2025c1d8916480e7491c33b86270bb617ec11283b101e202b4229405f80be4cd2036cd911afe094c6b3405f800a01d435e846500bd013e22f862f009e27640028672809f033402783e70065013e06683db10c21afc17c806d009e01cc06e863a80db218435f82f9021e117c0f49051019a0f7c027806d07ce18ec098823d0832036c5e9837f003501b643086bf05f2043c22f81e9019a0f7c02783e70c7608f4362806d0d3d037617c82a107ce16ec1a58b8b0d290336317845f238a110c17c812d0d7e3f6c020886080e7117c1f683f5238a00cc03982f8809f117c0278a79008219ca027c62f08be013c22281e9105e01ce35f8860809f117c131922f0a8a01cc813821312160bcc020804f01e232c400d40c986ee025a00fc00b1bb2008c3468399072a0e241a2801f1b21023e005808e818b002c29140bf8016129c0028469079202fc18781f3011d02fe253800508d244ac1e4933527ba0ff41f783f702d6026600581e30a460d5c04f87d51112051c26a82e2812f002c04f408f85c6027a03ec497218901de04c8a8500fa27f201fc2490e66009e1238e82801f0fd401f8027001e094407c8244807f002c013800f04a203e401f83f51061009e00783f707ea0e440058027007f0664291402787ea2f8a00fced100331764771400f801a07d40078ef501f200846be82431af5003e00681f501f209446be400d8012353407b8dd700123534007800d1dd1003e76d800f07fa3ada007c0191d2a003c774801f09b2375c1218e81049a023c753401f80323a540078ee91bae009c0048d4d1dca03842488e291eaa0934121803703c63a9c740803511b6008403192730831006600480f51a99003e6eb80091a9a003607a82511d290026007800d1d2a00640048047205e0a8c1fe8dd7045600840d9400f808e002400681c1205e2972006c0191b1e00246eb801f008e40bc77280f91db600340078ee90c1e00fc1b587290a262e7c3838ec31c52125c3ab83891d9e19349b8403f8012003c774800d0032375c023902f0fca3d641f68ed507123b3c1ca8ee10862092c740922d04fe06ec52b400f87fa003600c8009008e40bc75b822b03c61f947ac800f1dd20034714803f0566018404b807707f63b8204bc2b301e209ba03bc0211d02375c5aa83ef1d9e1eac76a406191260b1201fc009008e40bc00c822b001e3ba47ac81e3204e1ce2006c009008e40bc0068ee480432e2c931400f9bae3adc89d874d0f5e00640048047205e08ac7ac87e501f23b6c77281a3017e003a00cc009008e40bc00c83990456078c2e940198012011c81783990456078c01684fc8013002c0048e95008e375c12884a11dd100260da8ee90012068c005802d0fca078c5c582f9047208fc14b80188013002c0108eb71bae44ec3aa8711036a022477486f3001206640d184991c5100b60f185ba804b196c72e402180160fd476d83991b1e00741f68ed50a4609ec05481991c521084761400fa45a38a2006c02d123a0c1c75b400b845a03fc005800f004a00840068164801f1644010812f001e0094005806101ca41641fb803f021a11a42b540218d7604bc17e830300160094343800f0042018401e82090fa6437c39387d8807f00840308260801f03fc012812f122a002c00780db129a0f1418182f910221aec31883e31d1e0d8c30186ec801f0094010800b00c2003c01b80cd012e) (ReplayFast.packedGroup 6 0x840338abd1476001c560850d052a49441df8ab680cf001c4f3802114760a3c01080b5220611f404b82310fee11242268ac315760ddc56090bd157101962c0876a8047002c03d401f89b602a403880230136031406e8fb307f20ff4253801d00820034a098641003d008e26d802301c5018e157805c80c34714277920f026d01762198238805f146c04b400f87e201541fa800d00ba0fdc0058097074a03dc030806300a2003c15f8dcb1a3a37246ec802f182e01f48d4406187ea0fdc07c806080c703dc1c783f5001a0fdc005806301f2019474b8d4f00d20fa4768406587ea003407b838f00c603e400582511d0e3a2c110903c80c7002c6e48dcd0ab240f202ec0f7001a0fdc1fa84a701f2017400e4061801a0176005935700da41c40d38be30c82217a028c00500a1008602e8b05019e02e458480210892054c5268293010e0174580806101924a641ed85ac80c32c0c22689f68043054c526829300ba206c00584870f321e6c3ee87c70042001c47d88ff249a08bc33f857d0afe11d40f340218042017600384a7149a0174224908b019e1a9405c801d13ee2c242278b03077e0c6c57f8b010b02063c56a85f106d21f0c858835b15e1017606280cf08c63b7a02bc0c51a9501469f98096805b0194016806125b60142025c5830e4a1f2c3ef811d0b5100ae178918a804b14ac30f86230f710086002800c8017002c02a81e3004a1f92005c1e3004216ec19b85d302aa0ccc031841909fa045419d8067001a002c19a86130056169c086402180aa008407980eb03c63d6402b80c508de012c4834057804203dc0078d67001a078c8d682db0139012e48580570fb1008602a800d005600840f1804e8043078c01087e503d6001426e884702150086010804a80af086c0b0404b87fa078c0198f59009620cc181866707de0e8c3d383b30142106427e404b9eb2078c2d38159065a3f6c18083fb0d0a0acc1f782330886171a015c01d0a9e001a00ec01d161600ac1488b3e8057007458580b7000e005c59c8057167e001c286801d161602dc3c487450de21d04396802b0d6e005c59c8a0b02960b8402e8b2b00962b9421681bd077e011c8018b2080bb10ac6158e8f008e183c02d80bb1eaa0962025c01d1616005c59c8a0b016e001c06c8f79009500ae003801d16161adc00b8b39141624dc05b893305021e243a08731167e0174015850d15ca17cc17080d3077e2c844268881268200bc03c85c480bb007458580b7000e0a0400b8b3900af4944025c3bf164100ae003829b0e3e2cfa00ec0171fd62ce200bcb3f002e02ac20d85bf1f2e0f6c599802b1415005e59f8ae5050e2b9459f80b7000e054c00e81990a1a1c8c0588ac3083616fc06f80b7000e282c0158b332326005c34b834f15b245cc7f18b20803b2cfc23e8a5f00ae2b0c00e8b0b012e043c846818302b20a74025805d1d1e03642148b2a8097106c2df804b1fc9007602b8ac3167e17cc05b815308fa028c3a0873d0e620074094809304ce12dc590401d816e001c3fb83090d6a054c49b893304ca212400e8a0b00f2044c069835501ae046a02bca5f167e001c35a80b702a611f449b89330b06024402b8b0b0146099425e88490f9a44b439e85050a1207bc7f68735010a086202bc0b701222cfc23e8007018e106c2df80df02b20a7407e804700ae23e422481f10b8d031e00385830be60c2435a80b702a624dc499929101620cac5e687990f2a141428487dd0686186429585c10f7102ae05b8007167e4a443d087470f2a3fb40a980ab1f9e02c458585030a1a297c14b87931586024408c821881572cfc1498281016e001c59f92910f361f1c3ca8fed14be02ac0488219023a05b2055cac30f260dea02ec5f3016e4a443cc873108fa099c0bb810e8057001c05b844d05d202dc00386b527ae1e5439a847d126e24cc549802b1586025c2cd80ab211a435c0e18af9162a0422015c6b527ae1e6c3e38f6f0f2a1cd47f687a1020a11340a985830122090410c9009018e057c88291e1249a00ac27384c300b90476281811982ee06e2026c40d0099045e2c0817c8017002c25040078016001a087c00b02dd0436005821c81ff002c52d40e580162a3a04dc00b0135038e0059346813b002c04e40e18016127206ec00b2799033e00581de819b002c5d140ad801610f2051c00b08c1028600587ee813f002c9cd407580161bf2039c00b25cd01c600592a880cb002c566406180162ab202fc00b158d01460058aa4805b002c5674029836a010401083fd1c0200b407480f101ea019400d802900a201c4444847305960c1c6e44051836a010401083fd1c0200b4028855906921d2c365805f00e6372c76081ab1a8100861fe807501ea0afc0308515036a010470083ef07f6008407c800d013e06645e7409f90be158c5e280a11b9e37246e18175019e1d2c21c87791b9a027c8f540a19eaa378c38387791d5e39d42ec91eb1d5a027e200836680eb06d41fe802101ea01d403bc0411c0222247aa8d3f0a1e388203ac88904ad018607a806080e72f946e54061836a01041fe8e0100420afc00680511ffa1d2c3aa86cb0e22017c6c18dcb1a82107c760405f81f20ff416781b5008238041f7807300be158c76980611ba901ce07c83fd059e0fbc0da8d1d1a8a11cc030c46711121454146405f8bba))) (q (q (ReplayFast.packedGroup 6 0xea00cc0290076009c2dd8029003629740078011132a1c6400c402f802200dc0c24027803600a40138011006e04040d580c50065009e01380290075009e1cc801b002200a400783ed004e010c0928149071200ba021c209003600a400783ed004e072c07880e90b962dd414f80430b322c42021c01b00520044536839520a1009e00d8a5d003e0b440058011006e00cc08089950a1e178438c80271c55006e01b801b0382002c0cc8f55003e00f60088e7504863a1a00dc01b0052066401dc00b00223d544a4401b8036007c01480338022018a00dc03700160664008801b005203b4014800b00220dac38787531842252200dc3990036092c014804103320066008800d281a0e241ca801916dd009e6018ec480370fb4014800f0082006c008803701a1008e02081cd0411006e005836b0e1a1edc0088e830a06003440e8e7b0e320f4422d40138022094c01340118026004400f801b23960e1c00a401b80220e6400883fd0082006c0058011003e00dc01983f900460334026401380220e6400d801100260ff4019c0550016004400f8037041a016449883f90715004e009803500de00f2009c011003e004c020805f0047010401b8209149e16ac11c84b304d603c4022830c8037006c1cc8010803700441fe800b0022007c01b81c10082006c106806d07f205c200dc011003e00dc0e081bb04d24b7c034803a802300cc01480330022006c02d80748037004401b801b1262094c2e4401b8086002c516801100660104044800b0046081c0e5922b0035010e01980410016008c0088037033206ec0c182830b7601645c140338046004401b80430066019406d82070396498c53c402380c2008c0088071036a251403ac00b006e01d41298eb9068a3d5203ac00b006e096a038c0610046010400684cf00160044014808d0037006c129803713063d54038401b806e34f46918f55003501c66b0850f1c8501860118029001606640088bdb1705008e0158011006e019453c91cb0042003c931875f01b600cc52781bd040e0fec05f83ef03860184145802303ae0384147912c80cb004401b81c1036e13dc03285d109b208f405e80fb17a602bc9314065802229e2021c41b07ee010a00dc50f1c750046032801100364b7c034c6dd0589019600d8239055a004411e84a50ebe003c01b806504024164056874880cb004400d8239055a002c0078033006e06640328bcb1dde1a243f9910d132501960088037036e060c00d8239001e00cc17882f50116236a008c01b002208f496f875f00ca0b142dd800f0066013c0a3803d00ea0c8c03f403b847a12b496f819700760b12032c01b1f861d7c0078033039e0e741ff4011803608f43af800f002212b40c891d30b29004600d823d094a12cc7e182390ebe003c0198037036e004410183ff073a073c02fc04f00790116134826b0ab600a400780331622080436e80f11f9a1a2439588610551006e022801b04d20314005803700ed011600d800f006e002c7e68021008a3a1c7aa80c512a9006e14d803701f62f4c0e0800f1f9a006c18180a1009d006e00d8037036e0b640e0800f00660d740b4808a80b714d49b04037806e019401480690016017c1fe8f5500b501a603283ef07f6498c8e2800f006600a401b806903b20b5c0778207265e1a7a034c06507fa003c0198029006e002c02f8a51049a2e0a032c03701ea29e2031c67d1dcd00de01b83fd003e03d400a403781ea00dc005805f1eaa2994418403780aa002c02f80e7006e0eec16b8a5104a201945f1403781de003c00d869f006e018a02dc04700b609341218ef080cb01540f28c2680bf066406283dc80a7152c5ef402d801603fc52c876f003a274c43b887b188a1bdc523910705e211dc015c02d1476014c86e802a80bb4684161812d0221014e029802b80562ac2029c05f00560174559402b93ce053401584a7003a00ac25389ef00ca02d402986b705220c642f283bf0e8a1bc43a0872d00162adc083825880cb129c029802d014a27b45688065077e2b12032c6b726921d0c3e387450eea1bc40a8883926822db4801836f00c900ae5608abd0522014c05a87890e8a1e7411887f7089200ac35b809713ce2ae49eb80691575014e01680531475017602e802b005a28ec86e8abc80db129c00283fd051101a61bb90bc80cf032485e402b8056007202fc02b003a017635f802d0fe628ea015c0b513ce00ac8818ab08057001c37b8ca9005a28ec554802b14e100b60cc802c80af003c7e64043801e093a016ca3b005a010c06284b8808701a40338a3b0532015c02e8159008620b410480e90b95017651d806700d20a640ac802d008e01741788323018a22241cc8f6304ee13ec4af819122ca03e419f809880bb28ec0339339053201b4021900b040e41ac344805d23a63e1411e8249068901764448f630e4e023a02bc4ab26d60b02016c06900ce01c417882f700be28ec02e8079052634ec14c802d0a1a015a03cc9ed155e1bdc568405d80ce0bc417b8a3b01ea06bc073805d1112029c109407180ce28ec8e59109053201b407a855280db06d45d482c080bf01b403382f705e2017c7f5806680bf019c51d805f1592284c286829305320314749406d80ce402c02f8a3b1592143480591cb221227ac56582ed0bca3a940da8ea880d3002c5384067816a) (ReplayFast.packedGroup 5 0x302016c003146500ae0018a768047000c53f401b80062a6a00cc003070900560018a8080132a2c001c0090052000c01b81ad26720cb40168003018a22242ff81428013001c00180c503c600cc02184c5001e00f43078a5d125624bc32788890a0e00544aa803b00820024024801b007e0fb45e784ff00321014017401b99e201a4029874a802b17fc001c00f0062129c002800308de0054014807306ba13c41be84f309ee081c04b806300d6234c00d875f0c62017200ac003003e00c42538005033205a400a80f50112019200ac031094e001499a80310006037417a85328007003c00a8003006200a49de8013007a010c01b86150981000e00a83fd0332000c014800f0055000e01884a7002a00d4333802903720ff402883370005005601884a7000a4cd400a80f5050200c417b82c9094e001400680070c7e003c0cc8167007600f4021803302ee097430785a1007e193c58483991776008a00ac031094e0bdc40a82f50592001431f800f033219243278a0916122cdc57b8103261220a400a8449012a103c82880c904fe437a018c03100260154006820d003a00e43238029073a0a2a018c059001e066401883fd005213c4015c02b006d00c602c802f001e00f4018819900660154006805b003e027c01f83110075016e02a800d099600bc02184e50c1e001c00e892b0a9601b2018c16709e20164017819902ce00c40038117003a140c01985e500aa003432780110c8249342318b3680b30184007802909e206e41f7880500b2016a036c5e50bc624bc8ac406180aa00340308011003901862318055001a025c1d2839507620e7403040699f12126c3eb4065807e00ec2ae80308057010c01e803f070200ba011c023037500567498e97002a09e47434023804600aa008c01120e100e6008803880c7043c0154061802213a202fcb7d0055016e11a802a80b30734015404d80220952022c1d50055010e0088dd4807f00446e4403d8022374201dc0111a3900de0088dc4806700446ec4031802236b2017c0111b95009e777802a8037083c0f040198022373a009cdc700230154009801b002200dc00c895505ca30241094019801600640098f5500790066009801f07fa0052009c01b004e002c072800d003200cc00f850300520a0400885bb02e600fca068013005e25241a3874b0eaa3e0c374803b0086008419183210036004401f812526d60d642b4820f1216307c0188e5e8087426c25e8151010500ee00f8011129200dc08083470e961d5c3658331099e002c0b185810afa15fc4e592151f12487c5b785e306ca3b12019c029002200dc146824b0b9100660148019003e)) (q (ReplayFast.packedGroup 4 0x40058019005a006c2868003053200ac2fa91090046002616480130099000e0058001000e003c00c81592396169c7ed80690d12011c01b807100f6000c004806d08a2122c0af805e803300043f986bf003a001c000800b23161fcc35f800f003201ec03886890d4a0b2414e815908a2311433c879d024e012c47c80471796009c022811080330004005800f053a006c00a802b050e00da00ac001053a00f43f9868700ae3dec01b809f0c2a010a009c5df009d0026020829300b1000e00d829300590006000800b00d600dc00481b5004201dc009804f00050026000800b00de010a000c001094e0022000c19900c603d4000801f036a06c47fb806480030014006800f00c60a6c140803d0002010a004c00305c2004a000c00b00ea1684261806100ba00d400a80310032014402984490002141403c8067004a0022031c00b00c600da001c003060501ee0018300809f000c0274079800602ca03bc00305b901d600180e480e7000c0f6407180062772037c003019901b6001828480d7000c40840698006036a031c00313a1018600186ec80bb000c991405b80060b1a02cc0031471015600180d480a7000c53a405180062a42024c003153901060018a9e807f000c54b403b8006032a01cc003018500d6001889e8063000c44d402f8006) (q (ReplayFast.packedGroup 2 0xec002805b0a1a003414c8039003201542fa9109001200ba006c00b0006001402d803b052600da002c0010016000c01d829d001e005403980368007000c014804f001601c40018029002600140068017000e002c01986b500221794040845d007d004e00580030036004c02480198bca00a40194013800e) (ReplayFast.packedGroup 0 0xc7f580008007000c0058001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28419 : (runProg 6 (evenMask 217) (s28419,get4 s28419 0) p28419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1112,(R (R (R Z5151 u36 36) u78 78) u100 100),Z1112,Z1112⟩,⟨Z2189,Z6263,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z7254 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4236,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1394,(R (R Z5363 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2467,Z6444,Z2467,Z2467⟩,⟨(R u63 Z3244 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4516 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5711 u36 36) u100 100),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u113 Z2636 113),Z6667,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,Z7631,Z3462,Z3462⟩⟩,⟨⟨Z948,(R Z4763 u78 78),Z948,Z948⟩,⟨(R u102 Z1907 102),Z5982,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2814 63),(R (R Z6949 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1174,(R (R Z5190 u78 78) u124 124),Z1174,Z1174⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6328,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4276 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6494,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),(R (R Z7517 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4576 u36 36) u100 100),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1644,(R (R Z5767 u36 36) u100 100),Z1644,Z1644⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6752 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3528,Z7681,Z3528,Z3528⟩⟩,⟨⟨Z978,(R (R Z4803 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z1969 102),Z6026,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2860,Z6990,Z2860,Z2860⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1289 26),Z5241,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2343,(R (R Z6363 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3194,Z7352,Z3194,Z3194⟩⟩,⟨⟨Z390,Z4426,Z390,Z390⟩,⟨Z1495,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1495,Z1495⟩,⟨Z2541,Z6547,Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4636,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7762,Z3616,Z3616⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z4897,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6100,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2917 49),(R Z7192 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4180 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1357,(R Z5290 u124 124),Z1357,Z1357⟩,⟨(R u102 Z2382 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3219,Z7412,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4476 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1513 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2575 113),Z6596,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R (R Z7562 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z4714 u124 124),Z811,Z811⟩,⟨(R Z1813 u100 100),Z5870,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),Z6847,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3651⟩,⟨⟨Z1075,(R Z5083 u78 78),Z1075,Z1075⟩,⟨Z2121,(R Z6211 u82 82),Z2121,Z2121⟩,⟨(R u26 Z2969 26),(R Z7224 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3980 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R (R Z5155 u36 36) u78 78) u100 100) u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2209,Z6280,Z2209,Z2209⟩,⟨Z3074,(R Z7281 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u102 Z277 102),Z4244,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1399,(R (R Z5376 u36 36) u100 100),Z1399,Z1399⟩,⟨(R Z2479 u40 40),Z6456,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4540,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z6684,Z2658,Z2658⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩,⟨⟨Z960,(R Z4767 u78 78),Z960,Z960⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5991,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6954 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,⟨(R Z1180 u88 88),Z5196,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6343,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3140 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4296,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R (R Z5444 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6504,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4580 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1655,Z1655⟩,⟨(R u49 Z2701 49),(R Z6761 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3563,Z7685,Z3563,Z3563⟩⟩,⟨⟨Z985,(R Z4857 u124 124),Z985,Z985⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),Z7033,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3771⟩⟩,⟨⟨⟨Z153,(R Z4144 u78 78),Z153,Z153⟩,⟨(R u26 Z1295 26),Z5253,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2348,(R (R Z6372 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3199,Z7396,Z3199,Z3199⟩⟩,⟨⟨(R Z400 u88 88),Z4450,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1500,(R Z5504 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6555,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R (R Z7541 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5833 u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2753,(R (R Z6802 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3620,Z7808,Z3620,Z3620⟩⟩,⟨⟨Z1048,(R Z4903 u124 124),Z1048,Z1048⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4188 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R Z5308 u124 124),Z1369,Z1369⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6400 u24 24) u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3223,Z7443,Z3223,Z3223⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4494,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u26 Z1517 26),(R Z5645 u124 124),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2606 49),Z6608,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3380,(R (R Z7566 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4722 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5910,Z1871,Z1871⟩,⟨(R u102 Z2791 102),(R Z6905 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3666⟩,⟨⟨Z1083,(R Z5094 u78 78),Z1083,Z1083⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6220 u82 82),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u106 Z2997 106),(R Z7232 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3988,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z5179 u78 78),Z1141,Z1141⟩,⟨Z2236,Z6298,Z2236,Z2236⟩,⟨Z3086,(R Z7286 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4252,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1407 26),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2509 49),Z6472,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4550,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5748 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),Z6712,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3496,Z7662,Z3496,Z3496⟩⟩,⟨⟨Z965,(R (R Z4774 u36 36) u100 100),Z965,Z965⟩,⟨(R u102 Z1957 102),Z6000,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1238 26),Z5203,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2300,(R (R Z6352 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7332,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z354,Z4304,Z354,Z354⟩,⟨Z1480,(R (R Z5454 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6520,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6768,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z7696,Z3575,Z3575⟩⟩,⟨⟨Z1005,(R (R Z4863 u36 36) u100 100),Z1005,Z1005⟩,⟨(R u104 Z2004 104),Z6056,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),(R Z7176 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4152 u36 36) u78 78) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u26 Z1303 26),(R Z5266 u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2364,(R (R Z6384 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3208,(R (R Z7401 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨Z1504,(R Z5508 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6564,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R (R Z7545 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),Z4694,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,Z5857,Z1783,Z1783⟩,⟨Z2775,Z6806,Z2775,Z2775⟩,⟨Z3637,Z7850,Z3637,Z3637⟩⟩,⟨⟨Z1058,(R Z5062 u78 78),Z1058,Z1058⟩,⟨Z2096,(R Z6188 u82 82),Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4204,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,(R (R Z5317 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R (R Z7489 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4502,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1528,(R (R Z5653 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u113 Z2621 113),Z6616,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,Z7578,Z3397,Z3397⟩⟩,⟨⟨(R u26 Z875 26),(R Z4730 u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1894 u38 38),(R Z5963 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2795 102),(R Z6913 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3682⟩,⟨⟨Z1093,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1093,Z1093⟩,⟨(R u106 (R u74 Z2175 74) 106),(R (R Z6238 u24 24) u88 88),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u63 Z3024 63),(R Z7236 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4004,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z5184 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z6314,Z2241,Z2241⟩,⟨Z3094,Z7296,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4270,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1426 76),Z5411,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2515 49),Z6487,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4568 u36 36) u100 100),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1628 u24 24),(R (R Z5763 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2686,Z6721,Z2686,Z2686⟩,⟨Z3517,Z7676,Z3517,Z3517⟩⟩,⟨⟨Z970,Z4787,Z970,Z970⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6019,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2850 127),Z6978,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5207,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2318,(R (R Z6358 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7341,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4312,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1490,(R (R Z5467 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6534,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5785 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,Z7724,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z4867 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 Z2013 104),Z6080,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2902 104),(R Z7186 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3810⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4172 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R (R Z5273 u36 36) u100 100),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u102 Z2376 102),(R (R Z6389 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3213,(R (R Z7407 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,(R Z5606 u124 124),Z1508,Z1508⟩,⟨(R u113 Z2569 113),Z6572,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R (R Z7558 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4704 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1789 u36 36),Z5865,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2779 u38 38),Z6826,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3644⟩,⟨⟨Z1070,(R (R Z5071 u78 78) u124 124),Z1070,Z1070⟩,⟨(R Z2108 u42 42),(R Z6199 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2956 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨Z249,(R (R Z4214 u36 36) u100 100),Z249,Z249⟩,⟨Z1389,(R Z5350 u124 124),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6432,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7495 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4512,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5671 u36 36) u100 100),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2632 113),Z6628,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7593,Z3455,Z3455⟩⟩,⟨⟨Z922,(R Z4755 u78 78),Z922,Z922⟩,⟨(R u102 Z1900 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2799 102),Z6935,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3697⟩,⟨⟨(R Z1097 u24 24),(R Z5142 u78 78),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6252,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3037 63),(R Z7246 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3943,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1122,(R (R (R Z5152 u36 36) u78 78) u100 100),Z1122,Z1122⟩,⟨Z2191,Z6264,Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R Z7255 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4238,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1395 26),(R Z5371 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2475 u40 40),Z6446,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4534,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u78 78) u90 90),(R (R Z5712 u36 36) u100 100),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨Z2647,Z6668,Z2647,Z2647⟩,⟨Z3465,Z7633,Z3465,Z3465⟩⟩,⟨⟨Z949,(R Z4764 u78 78),Z949,Z949⟩,⟨Z1911,Z5984,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1176 u88 88),(R Z5191 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6332,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3136 63),(R (R Z7315 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4284,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,Z5439,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6496,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4577 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,(R (R Z5774 u36 36) u100 100),Z1645,Z1645⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6753 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3536,Z7682,Z3536,Z3536⟩⟩,⟨⟨Z979,(R Z4811 u124 124),Z979,Z979⟩,⟨(R u102 Z1975 102),Z6028,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2880 u40 40),Z7028,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4138 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1290 26),Z5243,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2344,(R (R Z6364 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3195,Z7361,Z3195,Z3195⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4430 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1496,(R (R Z5472 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6548,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5824,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z7765,Z3617,Z3617⟩⟩,⟨⟨Z1023,(R Z4899 u124 124),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6172 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4182 u78 78) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1361,Z5303,Z1361,Z1361⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6396 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3220,Z7423,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1514,Z1514⟩,⟨Z2594,Z6598,Z2594,Z2594⟩,⟨Z3359,(R (R Z7563 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5871 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2788,Z6880,Z2788,Z2788⟩,Z3661⟩,⟨⟨Z1076,(R Z5084 u78 78),Z1076,Z1076⟩,⟨(R Z2135 u73 73),(R Z6212 u82 82),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u26 Z2972 26),(R Z7226 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3982,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1127 u82 82),(R (R (R Z5156 u36 36) u78 78) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2217,Z6292,Z2217,Z2217⟩,⟨Z3082,(R Z7283 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u102 Z283 102),(R Z4246 u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1401,(R (R Z5377 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u104 Z2491 104),Z6460,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3251 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4542,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5716 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2660,Z6688,Z2660,Z2660⟩,⟨Z3491,Z7642,Z3491,Z3491⟩⟩,⟨⟨Z961,Z4768,Z961,Z961⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5992,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6955 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z5197,Z1181,Z1181⟩,⟨(R u76 Z2275 76),Z6344,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3151 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4298,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,Z5450,Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6512,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),(R (R Z5778 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2705 49),(R Z6763 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3564,Z7687,Z3564,Z3564⟩⟩,⟨⟨Z986,Z4858,Z986,Z986⟩,⟨(R Z1999 u40 40),(R (R Z6046 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7035,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4146 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u26 Z1297 26),Z5254,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2351,(R (R Z6380 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3200,(R (R Z7398 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z421 1),Z4452,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1501 26),Z5505,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2546 49),Z6556,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R (R Z7542 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5834,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2755,(R (R Z6803 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3632,Z7811,Z3632,Z3632⟩⟩,⟨⟨Z1051,(R Z5057 u78 78),Z1051,Z1051⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4190,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,Z5309,Z1370,Z1370⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨Z3224,Z7445,Z3224,Z3224⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4496,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u26 Z1518 26),(R Z5648 u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2608 49),Z6611,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,Z7567,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5914,Z1885,Z1885⟩,⟨Z2792,(R Z6906 u82 82),Z2792,Z2792⟩,Z3668⟩,⟨⟨Z1084,(R Z5098 u78 78),Z1084,Z1084⟩,⟨(R u106 Z2170 106),(R Z6227 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3008 106),(R Z7233 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,(R Z5180 u78 78),Z1142,Z1142⟩,⟨Z2237,Z6300,Z2237,Z2237⟩,⟨Z3087,(R Z7290 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),Z4262,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1409 26),(R (R Z5381 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2510 49),Z6474,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z680,Z4552,Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5750 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6714 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3498,Z7664,Z3498,Z3498⟩⟩,⟨⟨Z966,(R Z4782 u124 124),Z966,Z966⟩,⟨(R u102 Z1959 102),Z6008,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),Z6971,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4042 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5204,Z1254,Z1254⟩,⟨Z2303,(R (R Z6354 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z7335,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z364,(R Z4306 u124 124),Z364,Z364⟩,⟨Z1481,Z5460,Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6522,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4585 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5782 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2724,Z6776,Z2724,Z2724⟩,⟨Z3578,Z7707,Z3578,Z3578⟩⟩,⟨⟨Z1006,(R (R Z4864 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u104 Z2007 104),Z6063,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2896,(R Z7177 u82 82),Z2896,Z2896⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4158 u78 78),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u26 Z1306 26),(R (R Z5269 u36 36) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6386 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3209,(R (R Z7402 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z524 15),Z4460,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1505 26),(R (R Z5598 u36 36) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2550 49),Z6566,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R (R Z7554 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),Z5859,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2776 u38 38),Z6808,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,Z7852,Z3639,Z3639⟩⟩,⟨⟨Z1059,(R (R (R Z5063 u36 36) u78 78) u100 100),Z1059,Z1059⟩,⟨(R Z2104 u42 42),(R Z6192 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2952 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4206,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z5341,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,(R (R Z7490 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4504,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1530,(R (R Z5668 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2622 113),Z6619,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,Z7583,Z3399,Z3399⟩⟩,⟨⟨(R u26 Z878 26),(R Z4732 u124 124),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1896 u38 38),(R Z5964 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z6918 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3684⟩,⟨⟨Z1094,(R Z5127 u78 78),Z1094,Z1094⟩,⟨(R u106 Z2176 106),(R (R Z6240 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3025 63),(R Z7237 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4006,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1167,(R (R Z5185 u78 78) u124 124),Z1167,Z1167⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨Z3096,(R (R Z7307 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4273 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1428 76),(R Z5413 u124 124),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2518 49),Z6488,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4570 u36 36) u100 100),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1629,(R (R Z5764 u36 36) u100 100),Z1629,Z1629⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6748 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3521,Z7678,Z3521,Z3521⟩⟩,⟨⟨Z972,(R (R Z4789 u36 36) u100 100),Z972,Z972⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6022,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2852 127),Z6979,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4122 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1283 u90 90),(R (R Z5212 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,(R (R Z6359 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z7343,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4330 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1491,(R (R Z5468 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6536,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4628,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,Z7725,Z3613,Z3613⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z4890,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2015,Z6084,Z2015,Z2015⟩,⟨(R Z2907 u88 88),(R Z7187 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4174 u78 78),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1341,(R (R Z5274 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2377,(R (R Z6390 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3214,(R (R Z7408 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4470,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1510,Z5607,Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R (R Z7559 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4706,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1791,Z5867,Z1791,Z1791⟩,⟨Z2781,Z6828,Z2781,Z2781⟩,Z3645⟩,⟨⟨Z1071,(R Z5072 u78 78),Z1071,Z1071⟩,⟨(R u106 Z2110 106),(R Z6200 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2958 113),(R Z7215 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3859⟩⟩,⟨⟨⟨Z258,(R (R Z4215 u36 36) u100 100),Z258,Z258⟩,⟨Z1390,Z5352,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6435,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7496 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4513 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1548 u90 90),Z5683,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2633 113),Z6656,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7601,Z3456,Z3456⟩⟩,⟨⟨Z935,(R Z4756 u78 78),Z935,Z935⟩,⟨(R u102 Z1901 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2801,(R (R Z6946 u24 24) u88 88),Z2801,Z2801⟩,Z3699⟩,⟨⟨(R Z1100 u24 24),(R Z5144 u78 78),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6255,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3056 127),(R Z7247 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5153 u36 36) u78 78) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2197,Z6272,Z2197,Z2197⟩,⟨(R Z3068 u124 124),(R Z7256 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z272 u38 38),Z4240,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1396 26),Z5372,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2477,Z6448,Z2477,Z2477⟩,⟨(R u127 Z3248 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4536,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5713 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6672,Z2652,Z2652⟩,⟨Z3467,Z7638,Z3467,Z3467⟩⟩,⟨⟨Z951,(R Z4765 u78 78),Z951,Z951⟩,⟨Z1913,Z5986,Z1913,Z1913⟩,⟨(R u63 Z2820 63),(R (R Z6951 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u88 88),(R (R Z5192 u78 78) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6335,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3137 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4290,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1464,Z5440,Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6498,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R (R Z7519 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4578 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),(R (R Z5775 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6754 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3542,Z7683,Z3542,Z3542⟩⟩,⟨⟨Z980,(R (R Z4849 u36 36) u100 100),Z980,Z980⟩,⟨Z1977,(R Z6035 u82 82),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z7029,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3767⟩⟩,⟨⟨⟨Z139,(R Z4140 u78 78),Z139,Z139⟩,⟨(R u26 Z1292 26),(R Z5245 u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,(R (R Z6368 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3196,Z7389,Z3196,Z3196⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4432 u36 36) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1497,(R Z5486 u124 124),Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6551,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5827,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z7766,Z3618,Z3618⟩⟩,⟨⟨Z1025,Z4900,Z1025,Z1025⟩,⟨(R u104 Z2064 104),(R Z6176 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4184 u78 78) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1364,(R Z5305 u124 124),Z1364,Z1364⟩,⟨(R u106 Z2386 106),(R (R Z6398 u24 24) u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3221,Z7429,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z557 79),Z4484,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,(R (R Z5616 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z7564 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4718,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5886 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2789 102),Z6882,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3663⟩,⟨⟨Z1081,(R Z5087 u78 78),Z1081,Z1081⟩,⟨(R u106 Z2165 106),(R Z6216 u82 82),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u26 Z2978 26),(R Z7227 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5170 u78 78) u124 124),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2229,(R (R Z6294 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3083,(R Z7284 u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u102 Z289 102),(R Z4248 u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1403,(R (R Z5378 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u104 Z2497 104),Z6463,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3252 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4546 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5739,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,Z6695,Z2665,Z2665⟩,⟨Z3493,Z7647,Z3493,Z3493⟩⟩,⟨⟨Z962,Z4771,Z962,Z962⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5996,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6956 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z5198 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6348,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3152 127),Z7321,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z349,Z4300,Z349,Z349⟩,⟨Z1478,Z5451,Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6516,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),(R (R Z5779 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2706 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,Z7692,Z3566,Z3566⟩⟩,⟨⟨Z990,(R (R Z4860 u36 36) u100 100),Z990,Z990⟩,⟨(R Z2001 u40 40),(R (R Z6047 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2886,Z2886⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4148 u78 78),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1299 26),(R (R Z5258 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2352,(R (R Z6382 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3201,(R (R Z7399 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z424 1),Z4454,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1502,(R Z5506 u124 124),Z1502,Z1502⟩,⟨(R u49 Z2547 49),Z6559,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R (R Z7543 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),(R Z4688 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5853,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2764,(R (R Z6804 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3633,Z7843,Z3633,Z3633⟩⟩,⟨⟨Z1052,(R Z5060 u78 78),Z1052,Z1052⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6184 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4192,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,(R Z5310 u124 124),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6408,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z7479,Z3225,Z3225⟩⟩,⟨⟨(R u76 Z600 76),Z4498,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1519 26),(R Z5650 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2609 49),Z6612,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,Z7573,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4726,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5922,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),(R Z6907 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3670⟩,⟨⟨Z1085,(R (R Z5100 u78 78) u124 124),Z1085,Z1085⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6228 u82 82),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7234 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1150 u24 24),(R Z5182 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2238,Z6311,Z2238,Z2238⟩,⟨Z3091,(R Z7291 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z315 15),Z4266,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1412,Z5408,Z1412,Z1412⟩,⟨(R u49 Z2511 49),Z6476,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z686,(R (R Z4560 u36 36) u100 100),Z686,Z686⟩,⟨Z1606,(R Z5752 u124 124),Z1606,Z1606⟩,⟨(R Z2673 u36 36),(R (R Z6717 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3501,Z7665,Z3501,Z3501⟩⟩,⟨⟨Z967,Z4783,Z967,Z967⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6012,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2847 127),Z6972,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1261,Z5205,Z1261,Z1261⟩,⟨Z2304,(R (R Z6355 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z7338,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4308 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1482,(R Z5462 u124 124),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6526,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4586 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5783 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z6778,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z7718,Z3589,Z3589⟩⟩,⟨⟨Z1016,(R (R Z4865 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u104 Z2009 104),Z6068,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),(R Z7183 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4168 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u26 Z1310 26),(R (R Z5271 u36 36) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6387 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3210,(R (R Z7405 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z525 15),(R Z4464 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1506 26),Z5604,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2551 49),Z6568,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z7555 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),Z4698,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),Z5863,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2777 u38 38),Z6814,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3641⟩,⟨⟨Z1063,(R Z5068 u78 78),Z1063,Z1063⟩,⟨(R Z2105 u42 42),(R Z6194 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2953 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩⟩,⟨⟨⟨Z244,Z4210,Z244,Z244⟩,⟨Z1382,(R (R Z5342 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6420,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3229,(R (R Z7491 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4508 u124 124),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1535,(R (R Z5669 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2623 113),Z6623,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z7587,Z3451,Z3451⟩⟩,⟨⟨Z887,(R Z4751 u78 78),Z887,Z887⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨Z2797,Z6920,Z2797,Z2797⟩,Z3686⟩,⟨⟨Z1095,(R (R (R Z5128 u36 36) u78 78) u100 100),Z1095,Z1095⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6244,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u63 Z3031 63),(R Z7243 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4012 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,(R Z5187 u78 78),Z1168,Z1168⟩,⟨Z2248,Z6319,Z2248,Z2248⟩,⟨Z3124,(R (R Z7308 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4274 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1437 76),Z5414,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2520 49),Z6490,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4572 u36 36) u100 100),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1630 u24 24),(R (R Z5765 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u124 124),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3524,Z7679,Z3524,Z3524⟩⟩,⟨⟨Z973,(R Z4797 u124 124),Z973,Z973⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6023,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2855,Z6981,Z2855,Z2855⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4124 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1285 u73 73) u90 90),Z5236,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2340,(R (R Z6360 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3175,Z7350,Z3175,Z3175⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4332 u36 36) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1492,(R (R Z5469 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2539 113),Z6539,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3293 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4632,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5787 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7726,Z3614,Z3614⟩⟩,⟨⟨(R Z1020 u82 82),Z4894,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2029,Z6087,Z2029,Z2029⟩,⟨Z2912,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2912,Z2912⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4176 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1343,Z1343⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6392 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3216,(R (R Z7409 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4472,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1511 26),(R (R Z5611 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2572 113),Z6584,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R Z7560 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z792 79),Z4708,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,(R Z5868 u124 124),Z1809,Z1809⟩,⟨(R u102 Z2782 102),Z6836,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3647⟩,⟨⟨Z1072,(R (R (R Z5078 u36 36) u78 78) u100 100),Z1072,Z1072⟩,⟨(R u106 Z2112 106),(R Z6203 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2961,(R Z7216 u82 82),Z2961,Z2961⟩,Z3860⟩⟩,⟨⟨⟨Z261,(R (R Z4216 u36 36) u100 100),Z261,Z261⟩,⟨Z1392,(R (R Z5353 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4514 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5694,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2634 113),Z6659,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z7608,Z3458,Z3458⟩⟩,⟨⟨Z940,(R Z4757 u78 78),Z940,Z940⟩,⟨(R u102 Z1905 102),Z5978,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2808 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3701⟩,⟨⟨Z1110,(R Z5147 u78 78),Z1110,Z1110⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6256,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3057 127),(R Z7249 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3978 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5154 u36 36) u78 78) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2198,Z6276,Z2198,Z2198⟩,⟨Z3073,(R Z7263 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z273 u38 38),Z4242,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1398 26),(R (R Z5374 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2478 u40 40),Z6450,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4538,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5714 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2654,Z6676,Z2654,Z2654⟩,⟨Z3488,Z7640,Z3488,Z3488⟩⟩,⟨⟨Z952,(R (R Z4766 u78 78) u124 124),Z952,Z952⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R (R Z6953 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1179 u88 88),Z5195,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2269 106),Z6336,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3138 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4294,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,(R Z5441 u124 124),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6500,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4579 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),(R (R Z5776 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,(R Z6760 u82 82),Z2700,Z2700⟩,⟨Z3553,Z7684,Z3553,Z3553⟩⟩,⟨⟨Z984,Z4855,Z984,Z984⟩,⟨Z1989,Z6040,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),Z7030,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3769⟩⟩,⟨⟨⟨Z141,(R Z4142 u78 78),Z141,Z141⟩,⟨(R u26 Z1293 26),(R (R Z5248 u36 36) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2347,(R (R Z6370 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3197,Z7395,Z3197,Z3197⟩⟩,⟨⟨(R u104 Z397 104),Z4448,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1499,Z5503,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6552,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u124 124),(R (R Z7540 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4644 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5828,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,(R (R Z6801 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3619,Z7768,Z3619,Z3619⟩⟩,⟨⟨Z1046,Z4902,Z1046,Z1046⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2926 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4186 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1366,Z5306,Z1366,Z1366⟩,⟨(R u102 Z2388 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3222,Z7442,Z3222,Z3222⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4492,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1516,Z5628,Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z6607,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R (R Z7565 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z5902,Z1817,Z1817⟩,⟨Z2790,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2790,Z2790⟩,Z3665⟩,⟨⟨Z1082,(R (R (R Z5092 u36 36) u78 78) u100 100),Z1082,Z1082⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z6219 u82 82),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R Z2986 u42 42),(R Z7230 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3986,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z5178 u78 78),Z1129,Z1129⟩,⟨Z2235,(R (R Z6296 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3085,(R Z7285 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z4250,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R u26 Z1405 26),(R (R Z5379 u36 36) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2503,Z6464,Z2503,Z2503⟩,⟨(R u127 Z3253 127),(R (R Z7507 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4548 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5747,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z6706,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,Z7649,Z3495,Z3495⟩⟩,⟨⟨Z964,Z4773,Z964,Z964⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5999,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4038,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1236 26),Z5202,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2295,(R (R Z6350 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7331,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,Z4302,Z353,Z353⟩,⟨Z1479,(R Z5452 u124 124),Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6519,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z5780 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2707 49),Z6767,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z7695,Z3572,Z3572⟩⟩,⟨⟨Z1004,(R (R Z4862 u36 36) u100 100),Z1004,Z1004⟩,⟨(R Z2002 u40 40),(R (R Z6048 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),(R Z7175 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4150 u36 36) u78 78) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1301 26),Z5262,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2358,(R (R Z6383 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3203,(R (R Z7400 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z426 1),Z4456,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z5507,Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6563,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R (R Z7544 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4692,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R Z5855 u124 124),Z1765,Z1765⟩,⟨Z2768,(R (R Z6805 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3635,Z7845,Z3635,Z3635⟩⟩,⟨⟨Z1057,(R Z5061 u78 78),Z1057,Z1057⟩,⟨Z2083,(R Z6186 u82 82),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4202,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1375,(R Z5312 u124 124),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,Z7482,Z3226,Z3226⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4500,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1520,(R Z5652 u124 124),Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6615,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z7577,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4728,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R Z5962 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2794,(R Z6912 u82 82),Z2794,Z2794⟩,Z3680⟩,⟨⟨Z1086,(R Z5101 u78 78),Z1086,Z1086⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6232 u82 82),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3018,(R Z7235 u82 82),Z3018,Z3018⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z5183 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,Z6312,Z2240,Z2240⟩,⟨Z3093,(R Z7292 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z318 15),Z4268,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1425,(R Z5410 u124 124),Z1425,Z1425⟩,⟨(R u49 Z2514 49),Z6480,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R (R Z4566 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1627 u24 24),(R (R Z5762 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2680,Z6719,Z2680,Z2680⟩,⟨Z3505,Z7666,Z3505,Z3505⟩⟩,⟨⟨Z969,Z4786,Z969,Z969⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6016,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2849 127),Z6977,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,(R Z5206 u124 124),Z1274,Z1274⟩,⟨Z2312,(R (R Z6356 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z7340,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4310,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1483,(R (R Z5465 u36 36) u100 100),Z1483,Z1483⟩,⟨(R u113 Z2536 113),Z6527,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4587 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7723,Z3591,Z3591⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4866 u36 36) u100 100) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2010 104),Z6071,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2899 104),(R Z7185 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3808⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4170 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R (R Z5272 u36 36) u100 100),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u106 Z2375 106),(R (R Z6388 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3212,(R (R Z7406 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z529 15),Z4466,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1507 26),Z5605,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2568 113),Z6571,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R (R Z7557 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4700,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1788 u36 36),(R Z5864 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2778 u38 38),Z6817,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩,⟨⟨Z1069,(R Z5069 u78 78),Z1069,Z1069⟩,⟨(R Z2107 u42 42),(R Z6196 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2955 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3848⟩⟩,⟨⟨⟨Z247,(R (R Z4213 u36 36) u100 100),Z247,Z247⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4510,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1541,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1541,Z1541⟩,⟨(R u113 Z2624 113),Z6624,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z7592,Z3452,Z3452⟩⟩,⟨⟨Z917,(R Z4753 u78 78),Z917,Z917⟩,⟨(R u102 Z1899 102),Z5970,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),(R (R Z6932 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3688⟩,⟨⟨Z1096,(R (R (R Z5138 u36 36) u78 78) u100 100),Z1096,Z1096⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6248,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u63 Z3036 63),(R Z7245 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1171,(R (R Z5188 u78 78) u124 124),Z1171,Z1171⟩,⟨(R (R Z2263 u36 36) u42 42),Z6320,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4275 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5417 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2524 49),Z6492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R (R Z4574 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1631 u24 24),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2696 u100 100),(R Z6751 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3525,Z7680,Z3525,Z3525⟩⟩,⟨⟨Z974,Z4798,Z974,Z974⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6024,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2859,Z6987,Z2859,Z2859⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1286 u73 73) u90 90),(R (R Z5237 u36 36) u100 100),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2342,(R (R Z6362 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3177,Z7351,Z3177,Z3177⟩⟩,⟨⟨(R u104 Z386 104),Z4424,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1494,(R (R Z5470 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4634,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z7731,Z3615,Z3615⟩⟩,⟨⟨(R Z1021 u88 88),(R Z4896 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6095,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2914 49),(R Z7191 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4178 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1355,(R (R Z5276 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u106 Z2380 106),(R (R Z6394 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3218,(R (R Z7410 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4474 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1512 26),(R (R Z5613 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2573 113),Z6588,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,(R (R Z7561 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z794 79),Z4712,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1812 u100 100),(R Z5869 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2783,Z6837,Z2783,Z2783⟩,Z3649⟩,⟨⟨Z1074,(R Z5082 u78 78),Z1074,Z1074⟩,⟨(R u106 Z2115 106),(R Z6204 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2965,(R Z7222 u82 82),Z2965,Z2965⟩,Z3861⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4234,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1393,Z5359,Z1393,Z1393⟩,⟨Z2466,Z6438,Z2466,Z2466⟩,⟨(R u63 Z3241 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R (R Z4515 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1550 u78 78),(R (R Z5709 u36 36) u100 100),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u113 Z2635 113),Z6660,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7626,Z3460,Z3460⟩⟩,⟨⟨Z941,(R (R (R Z4758 u36 36) u78 78) u100 100),Z941,Z941⟩,⟨(R u102 Z1906 102),Z5980,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),(R (R Z6948 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩,⟨⟨Z1111,(R (R (R Z5149 u36 36) u78 78) u100 100),Z1111,Z1111⟩,⟨(R u106 Z2183 106),Z6260,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3061 127),(R Z7253 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28419 ok28419)
