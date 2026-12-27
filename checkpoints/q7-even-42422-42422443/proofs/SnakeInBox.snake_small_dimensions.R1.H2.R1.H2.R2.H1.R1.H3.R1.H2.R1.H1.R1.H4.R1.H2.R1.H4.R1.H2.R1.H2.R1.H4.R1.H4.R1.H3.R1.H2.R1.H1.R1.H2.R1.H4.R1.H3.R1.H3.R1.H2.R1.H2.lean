import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s26319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135002774548742190) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1116988373153202222) (lf 57727112241189) (lf 57727112241189)) (node (lf 761939) (lf 1062957271447494724) (lf 761939) (lf 761939)) (node (lf 8255332443) (lf 1062950674377408548) (lf 8255332443) (lf 8255332443))) (node (node (lf 9740061028098951421956) (lf 1135002771930857488) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 62125695688745) (lf 1135043453861691470) (lf 62125695688745) (lf 62125695688745)) (node (lf 778331) (lf 990866690986508296) (lf 778331) (lf 778331)) (node (lf 2105597) (lf 945864778902454320) (lf 2105597) (lf 2105597))) (node (node (lf 1220629) (lf 864793387331960856) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 1044912086343737356) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528037642343) (lf 1098955282677268492) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 8560181070686570725444) (lf 3522871) (lf 3522871))) (node (node (lf 990879889489084564) (lf 1134992876326453276) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 990896932522786854) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577896691) (lf 1098959680723877908) (lf 16577896691) (lf 16577896691)) (lf 3375473))) (node (node (node (lf 1597579) (lf 138551552344140) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 9298023804341949300790) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852498965) (lf 990902975072010314) (lf 7852498965) (lf 7852498965)) (node (lf 68727329366109) (lf 1062958370958917668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624369291) (lf 105560632983568) (lf 13624369291) (lf 13624369291)) (node (lf 11289920815357227327522) (lf 860278797419986952) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1876163) (lf 1062924286098276360) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1099005860212703280) (lf 3326217) (lf 3326217))) (node (node (lf 14429642899) (lf 119852807847960) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 882786897200971796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925227) (lf 8117396131735627300876) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 8707773038774536716358) (lf 3293509) (lf 3293509))) (node (node (lf 1564827) (lf 9297978760649094119464) (lf 1564827) (lf 1564827)) (node (lf 1630345) (lf 12818284592) (lf 1630345) (lf 1630345)) (node (lf 16980549875) (lf 1062930883168141332) (lf 16980549875) (lf 16980549875)) (lf 3473789))) (node (node (node (lf 10000343173) (lf 95660598820880) (lf 10000343173) (lf 10000343173)) (node (lf 12550791339) (lf 9298276008120105762874) (lf 12550791339) (lf 12550791339)) (node (lf 189124053745688) (lf 1098999263142862940) (lf 189124053745688) (lf 189124053745688)) (node (lf 139104664527069) (lf 8560118003799113007142) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3154255887) (lf 837755296490422296) (lf 3154255887) (lf 3154255887)) (node (lf 16376070322) (lf 945830694914506760) (lf 16376070322) (lf 16376070322)) (node (lf 7047258149) (lf 1044909887320457224) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 8117450199120411656248) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 6862945485923151052828) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265465884) (lf 12818186276) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68727060930667) (lf 8707773006888699510796) (lf 68727060930667) (lf 68727060930667)) (lf 3539277)) (node (node (lf 417827) (lf 92366493548584) (lf 417827) (lf 417827)) (node (lf 128657491845314) (lf 909832140035276850) (lf 128657491845314) (lf 128657491845314)) (node (lf 16577880247) (lf 9002920916466635718676) (lf 16577880247) (lf 16577880247)) (lf 95668450738200))) (node (node (node (lf 11208351879) (lf 1116978477548142608) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 9298140903429819285568) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810525) (lf 666607514057605128) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 1062950674377408560) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 819750793317302296) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 765688908842614796) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274567) (lf 8707908112678497615880) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 945863679390810172) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 9150404801462079504412) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 127550328922148) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911023) (lf 1098959680723779604) (lf 16040911023) (lf 16040911023)) (lf 3539291)) (node (node (lf 100617059377319) (lf 9150404811357684154414) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285601103884) (lf 107764957872188) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905775554745) (lf 97859890708516) (lf 136905775554745) (lf 136905775554745)) (lf 878307490923020316)))) (node (node (node (node (lf 155659) (lf 963877535123947578) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 9150566940944269787182) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241804357) (lf 909835982755938374) (lf 6241804357) (lf 6241804357)) (node (lf 16980599003) (lf 127550328635428) (lf 16980599003) (lf 16980599003))) (node (node (lf 1138699) (lf 100063074762768) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 1135043453861691504) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810593) (lf 747672308155727880) (lf 1810593) (lf 1810593)) (node (lf 2105537) (lf 1098987168514752560) (lf 2105537) (lf 2105537))) (node (node (lf 1946361877) (lf 102262098051096) (lf 1946361877) (lf 1946361877)) (node (lf 12416639145) (lf 1098955282677751820) (lf 12416639145) (lf 12416639145)) (node (lf 13282160193960349040680) (lf 76969840869388) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506491) (lf 8560199085085080240196) (lf 3506491) (lf 3506491))) (node (node (lf 270363) (lf 1116978477548830748) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 1098983323579875366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577880275) (lf 7453313349478921994260) (lf 16577880275) (lf 16577880275)) (lf 3506545))) (node (node (node (lf 1089541) (lf 138551552344142) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 1116992771199713334) (lf 101166412513416) (lf 101166412513416)) (node (lf 5839052823) (lf 1062960569982378058) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658419804) (lf 1098993765584617508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944059559947) (lf 7516815376) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282388627) (lf 860285394489851912) (lf 12282388627) (lf 12282388627)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 8560172053591711318066) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 117653516173336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 909808494965243924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181262891) (lf 882782497342455820) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 8707809069770579001418) (lf 3227975) (lf 3227975))) (node (node (lf 2214830105) (lf 8043618178033072422952) (lf 2214830105) (lf 2214830105)) (node (lf 15637979273) (lf 108864469516336) (lf 15637979273) (lf 15637979273)) (node (lf 16980549861) (lf 7748515297854340235284) (lf 16980549861) (lf 16980549861)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 5100470288) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 105560633081920) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 1099005860212703327) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703836) (lf 7453376409769309945894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222791) (lf 85769423388696) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1044909887320743944) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 7748515291257270468616) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8117477220718175928376) (lf 3490077) (lf 3490077))) (node (node (lf 12550643867) (lf 8043537106642709839900) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 6375833636) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 8560280119092047478796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)) (node (node (lf 1315073083908046852) (lf 1116985074618318888) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132458688581) (lf 1098983324385181746) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150697582724241866934) (lf 9002956945263654748180) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 5100560408))) (node (node (node (lf 13356032135) (lf 92364077334544) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 119852807864396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718605901) (lf 7231790284410349322248) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 120952453562416) (lf 2023663) (lf 2023663))) (node (node (lf 3422773267) (lf 95662746484760) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 828739303625916428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 6789068428839538032652) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 1098986069003108412) (lf 3162411) (lf 3162411))) (node (node (lf 85837127537679366701088780) (lf 9150422815860589019164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 134148203995172) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084153393) (lf 8707610881700160389140) (lf 70926084153393) (lf 70926084153393)) (lf 3195235)) (node (node (lf 127005875314855) (lf 837765195719196718) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107619411) (lf 127556167467068) (lf 6107619411) (lf 6107619411)) (node (lf 136905641238713) (lf 108856349163556) (lf 136905641238713) (lf 136905641238713)) (lf 1116999920441557020)))) (node (node (node (node (lf 1204357) (lf 107215269249088) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 7084387493895012302902) (lf 57727649128485) (lf 57727649128485)) (node (lf 761925) (lf 990900776048754758) (lf 761925) (lf 761925)) (node (lf 16846250203) (lf 909834881834975268) (lf 16846250203) (lf 16846250203))) (node (node (lf 5033517067) (lf 102259682131984) (lf 5033517067) (lf 5033517067)) (node (lf 11215908654132681310224) (lf 108864469721158) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 942181) (lf 9002758780282980319240) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1098989367538040880) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 105558351282200) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 860280997248581652) (lf 12953526441) (lf 12953526441)) (node (lf 16712016103) (lf 990868890009862156) (lf 16712016103) (lf 16712016103)) (node (lf 3408193) (lf 8707809066472044118084) (lf 3408193) (lf 3408193))) (node (node (lf 188431) (lf 7084333443002902364200) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 882798991828877354) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16309182643) (lf 8707691946493453205524) (lf 16309182643) (lf 16309182643)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 1135024766928781398) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 864793390553235514) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211594469526) (lf 1044950575089516626) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852565098911132447113276) (lf 1099005860212703268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9887797105876965343236) (lf 1117010363385823248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308920467) (lf 74773166522376) (lf 16308920467) (lf 16308920467)) (node (lf 1925283) (lf 8117396129536604045320) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 882806686598266936) (lf 3490065) (lf 3490065))) (node (node (lf 3825410069) (lf 1135024762163740696) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1044940126843371540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906726059) (lf 7748515293456293724172) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 9003056054142271029322) (lf 3195211) (lf 3195211))) (node (node (lf 4362346521) (lf 864783492532666408) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 127556167467056) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 9002893894868871446548) (lf 8121147447) (lf 8121147447)) (lf 3539327))) (node (node (node (lf 1543577607) (lf 7516389392) (lf 1543577607) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 105560633098304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139083) (lf 630578717038575624) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 8560172049193664806954) (lf 1007735) (lf 1007735))) (node (node (lf 26939175837705) (lf 819747494782369816) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 1098953083654496264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443580645) (lf 9002893888271801679880) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 9002956965054864048184) (lf 3473695) (lf 3473695))) (node (node (lf 12550627467) (lf 6862972507520915324956) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 108858027065380) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 81367081975828) (lf 16980484325) (lf 16980484325)) (lf 3342675)) (node (node (lf 1315106069256880132) (lf 981877085260431400) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688525) (lf 891817741928415288) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926621122665) (lf 8707908119275567382548) (lf 70926621122665) (lf 70926621122665)) (lf 13086867480))) (node (node (node (lf 22541129293831) (lf 1134999473395925008) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384938639) (lf 1117010363385823308) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241755165) (lf 8559955857719852957704) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 891820483057057840) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 1135002771930857496) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 891817738975625228) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257831) (lf 7748299120674179547148) (lf 15638257831) (lf 15638257831)) (node (lf 3211569) (lf 1098989367538040892) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230805) (lf 864776897878818844) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 860288695038050342) (lf 581699) (lf 581699)) (node (lf 13577380161132323209264) (lf 81367887380500) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3211625)) (node (node (lf 8486322024707362447522) (lf 7896071250339426730030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 909834883244310596) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284664) (lf 127550328537124) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 819750800632234030)))) (node (node (node (node (lf 1204359) (lf 1116999922857476160) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 864791189248278582) (lf 31339370061833) (lf 31339370061833)) (node (lf 565269) (lf 1062958370959122502) (lf 565269) (lf 565269)) (node (lf 2072701) (lf 1062957271447273508) (lf 2072701) (lf 2072701))) (node (node (lf 13624254603) (lf 105558217064464) (lf 13624254603) (lf 13624254603)) (node (lf 32439284424723) (lf 860268901815189512) (lf 32439284424723) (lf 32439284424723)) (node (lf 106994141370981130044981282) (lf 909801896485978120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1044956066809086000) (lf 3178761) (lf 3178761))) (node (node (lf 5838675991) (lf 1116998268757737496) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 860288693830090772) (lf 1531963) (lf 1531963)) (node (lf 136904835899561) (lf 8560090967907697573900) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 9003002007648207601732) (lf 3522881) (lf 3522881))) (node (node (lf 1319055) (lf 7084369471799921393704) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 1044940128319766570) (lf 1630405) (lf 1630405)) (node (lf 8389599349) (lf 909808493555843092) (lf 8389599349) (lf 8389599349)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 136352529055856) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 1116994970222952506) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 991319) (lf 1098993765584724050) (lf 991319) (lf 991319)) (node (lf 139105067180253) (lf 945847186716229670) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85771370446980) (lf 1135043453861691408) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443187379) (lf 891787499385962504) (lf 16443187379) (lf 16443187379)) (node (lf 1876069) (lf 882780298319200264) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 1098979471933276216) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 138546787516440) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 1098983322371915796) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 9002893890470824935436) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 9003074072938827055186) (lf 3391821) (lf 3391821))) (node (node (lf 1581217) (lf 864783494948585512) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 882810542271004722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 7748542319452104507412) (lf 16712130791) (lf 16712130791)) (lf 117660831105040))) (node (node (node (lf 9597689991) (lf 837755296490422288) (lf 9597689991) (lf 9597689991)) (node (lf 15839084684) (lf 9150548936441364922432) (lf 15839084684) (lf 15839084684)) (node (lf 990912328639266970) (lf 7231754255613330292744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 115457138689183988937637950) (lf 909828284765110320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035244958226898321416) (lf 963862685005709336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107957927) (lf 76972189581324) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547845) (lf 8707773004689676255240) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8707908139066776682552) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 9150368772665060474908) (lf 1286173) (lf 1286173)) (node (lf 70922862567473) (lf 115455096930340) (lf 70922862567473) (lf 70922862567473)) (node (lf 7584211023) (lf 909808493555646484) (lf 7584211023) (lf 7584211023)) (lf 3391835)) (node (node (lf 56628540203047) (lf 9298275998224501112872) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 990893079467360312) (lf 59928551661581) (lf 59928551661581)) (node (lf 8658034793) (lf 828753594659684388) (lf 8658034793) (lf 8658034793)) (lf 13087146008))) (node (node (node (lf 9739988966106397196292) (lf 95662612267024) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 138546787516492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853149) (lf 828737101985251336) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 1044942872669356080) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013756563) (lf 100060793061400) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 909804096918732812) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781927) (lf 76969035464716) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 1098999263142838332) (lf 3326259) (lf 3326259))) (node (node (lf 121506840682637) (lf 963856087936237596) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 909832139229970470) (lf 1630403) (lf 1630403)) (node (lf 7852679219) (lf 945837291111579668) (lf 7852679219) (lf 7852679219)) (lf 3178861)) (node (node (lf 1384489) (lf 95662746730542) (lf 1384489) (lf 1384489)) (node (lf 981902380672499858) (lf 990899676537126980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615731) (lf 882806686598234148) (lf 8389615731) (lf 8389615731)) (lf 981880387217866798))))) (node (node (node (node (node (lf 90117) (lf 878307492667850806) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 1135002771931119662) (lf 31339370061863) (lf 31339370061863)) (node (lf 680005) (lf 1098986074036666436) (lf 680005) (lf 680005)) (node (lf 8255135803) (lf 1098979471933243428) (lf 8255135803) (lf 8255135803))) (node (node (lf 11342520455) (lf 837769590141796368) (lf 11342520455) (lf 11342520455)) (node (lf 35737416622097) (lf 1117010363386036310) (lf 35737416622097) (lf 35737416622097)) (node (lf 778327) (lf 1044909887320260616) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 990900775847247920) (lf 17249050817) (lf 17249050817))) (node (node (lf 15944596496403) (lf 102259682131992) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279021593) (lf 1044940126306500620) (lf 66524279021593) (lf 66524279021593)) (node (lf 66528037642341) (lf 8560036924712169029644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 8707755023276515573828) (lf 3277113) (lf 3277113))) (node (node (lf 990879889489084556) (lf 981870486714171420) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357547602052) (lf 990883183862710310) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846332147) (lf 7231925398996240449556) (lf 16846332147) (lf 16846332147)) (lf 3408241))) (node (node (node (lf 1335443) (lf 117660831105102) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 100063074943030) (lf 128105521160359) (lf 128105521160359)) (node (lf 7852302357) (lf 1044946177043005514) (lf 7852302357) (lf 7852302357)) (node (lf 68727329366077) (lf 990902974870536228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624500363) (lf 1116998268757737488) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 860280996443275272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 1098953083654111240) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1099008059235991600) (lf 3178765) (lf 3178765))) (node (node (lf 12282159239) (lf 7516815384) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 891817739512496148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 8560117989505461846028) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 8560235114981610897478) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 7084387486198430908456) (lf 1237135) (lf 1237135)) (node (lf 15637995657) (lf 107756703440944) (lf 15637995657) (lf 15637995657)) (node (lf 139104933028069) (lf 1098959680723976212) (lf 139104933028069) (lf 139104933028069)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 100059182202896) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 105558351380544) (lf 11745452171) (lf 11745452171)) (node (lf 1794139) (lf 1062977068226936936) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 882796790993616934) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5301739535) (lf 864776894657298456) (lf 5301739535) (lf 5301739535)) (node (lf 134152768077972) (lf 990896930509520904) (lf 134152768077972) (lf 134152768077972)) (node (lf 7852630117) (lf 1062924286098374664) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957988797898440714) (lf 7084306414808068325404) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 105015306240036) (lf 1564735) (lf 1564735)) (node (lf 62129722712141) (lf 8560235083095773691916) (lf 62129722712141) (lf 62129722712141)) (lf 3359055)) (node (node (lf 1368227) (lf 1116985074618302504) (lf 1368227) (lf 1368227)) (node (lf 119860392116362) (lf 945860937054306354) (lf 119860392116362) (lf 119860392116362)) (node (lf 16577781975) (lf 8117513229723985657876) (lf 16577781975) (lf 16577781975)) (lf 107214597963800))) (node (node (node (lf 13355835527) (lf 783718697226534928) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 1116998268758130752) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241869901) (lf 666607514862911496) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 1098979471933243440) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 837765192095219736) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 105012756086796) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 9003056017858387312648) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 990899676335603772) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 7084387479601361141788) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 129755190755364) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407344877742) (lf 747678905225494548) (lf 131407344877742) (lf 131407344877742)) (lf 3318163)) (node (node (lf 96218610196615) (lf 7084387489496965791790) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879339945998) (lf 107758515421244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905775456441) (lf 101158828245028) (lf 136905775456441) (lf 136905775456441)) (lf 85767007526940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999922454822970) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1116988373153480750) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852417093) (lf 945864786217418822) (lf 7852417093) (lf 7852417093)) (node (lf 16980598971) (lf 129749620326436) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885787659) (lf 1116992771199516688) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 12818571300) (lf 62126769446953) (lf 62126769446953)) (node (lf 17181671584) (lf 6789149491433807593480) (lf 17181671584) (lf 17181671584)) (node (lf 3162371) (lf 990902974870536240) (lf 3162371) (lf 3162371))) (node (node (lf 1946329093) (lf 1116994970222805016) (lf 1946329093) (lf 1946329093)) (node (lf 16711622839) (lf 105013292859412) (lf 16711622839) (lf 16711622839)) (node (lf 13282196222757368004648) (lf 882782497342357516) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277117) (lf 8707773037675025088580) (lf 3277117) (lf 3277117))) (node (node (lf 270351) (lf 1134992876326748188) (lf 270351) (lf 270351)) (node (lf 12027664488512300269574) (lf 105014769352746) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880243) (lf 7748461254658811691028) (lf 16577880243) (lf 16577880243)) (lf 3539313))) (node (node (node (lf 872488965) (lf 981902379597906006) (lf 872488965) (lf 872488965)) (node (lf 127555698237606) (lf 1116992771199991862) (lf 127555698237606) (lf 127555698237606)) (node (lf 135804116164807) (lf 1098989367538212938) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 1044956066809085988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944059559941) (lf 136347495530512) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308953267) (lf 860288693024784392) (lf 16308953267) (lf 16308953267)) (node (lf 1892515) (lf 7305739390291907379208) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 8707746006181656166450) (lf 3375377) (lf 3375377))) (node (node (lf 2214797333) (lf 136347495546904) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 945860935041040404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040960235) (lf 1044912086343712780) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 9002956974950468698186) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 837761897184313384) (lf 2214830097) (lf 2214830097)) (node (lf 1908873) (lf 111063492804656) (lf 1908873) (lf 1908873)) (node (lf 1135043461982863588) (lf 8117450179329202356244) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3408255))) (node (node (node (lf 882786900221427845) (lf 5234688016) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15771984011) (lf 1116998268757835840) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439179) (lf 1099008064269221996) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204256988) (lf 8560235097389424853030) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 95667109314694) (lf 1116978477548142616) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 1062954524547579912) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852564517) (lf 8117450172732132589576) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8707773031077955321912) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 756690506821730332) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 107764957872164) (lf 516143) (lf 516143)) (node (lf 13429734148749317144652) (lf 8707854071681992327180) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539279)) (node (node (lf 1315106069458231330) (lf 1134999473396236328) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928551710789) (lf 101161445589048) (lf 59928551710789) (lf 59928551710789)) (node (lf 2039929) (lf 8560280123490093989908) (lf 2039929) (lf 2039929)) (lf 10939367448))) (node (node (node (lf 7305658333200028598407) (lf 963862685005709328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 136347495546956) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398229021) (lf 7453151213295266594824) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 127550328635440) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 981880382318559256) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 76972189777932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 666609714691473420) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 1044943972181000252) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280084) (lf 864776895462899740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441922720) (lf 860280998456541222) (lf 140750441922720) (lf 140750441922720)) (node (lf 13577380161132323242088) (lf 8560054943508725055508) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923)) (node (node (lf 100617059360903) (lf 9150422825756193669166) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839151123) (lf 891820491177246788) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185273) (lf 111055640854564) (lf 141303956185273) (lf 141303956185273)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335429) (lf 963877535526600768) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 837769591349788726) (lf 31338833158153) (lf 31338833158153)) (node (lf 958557) (lf 1044943978019749958) (lf 958557) (lf 958557)) (node (lf 16846250171) (lf 945863679390810148) (lf 16846250171) (lf 16846250171))) (node (node (lf 9597722763) (lf 102262098051088) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835161333678120) (lf 127556167467103) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 876647) (lf 828737101985349640) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1044950569250865200) (lf 3293443) (lf 3293443))) (node (node (lf 85771907383428) (lf 963875879145439256) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 105013292957716) (lf 16711688377) (lf 16711688377)) (node (lf 136904835915945) (lf 1044912086343614476) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614215221262) (lf 783718699239850024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 891817740988891178) (lf 15503909063) (lf 15503909063)) (node (lf 9224480056519836713138) (lf 9002839851673342902292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 119859854573658) (lf 1409392645) (lf 1409392645)) (node (lf 127555698237576) (lf 9150449853951027707962) (lf 127555698237576) (lf 127555698237576)) (node (lf 135254360342678) (lf 1044950569250971730) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792886373586534460) (lf 828753594659766310) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9887797112474035109892) (lf 1135024762163740688) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213598867) (lf 882810539452432392) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 990893079265771576) (lf 3522833) (lf 3522833))) (node (node (lf 2214797321) (lf 1117012562409111576) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026781) (lf 1044916484390510612) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943819) (lf 8117450174931155845132) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 8560280157574954451026) (lf 3244363) (lf 3244363))) (node (node (lf 4362346513) (lf 864783492666884136) (lf 4362346513) (lf 4362346513)) (node (lf 58829174317131) (lf 127550328922160) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986896983) (lf 8560181044298291658772) (lf 7986896983) (lf 7986896983)) (lf 13086425104))) (node (node (node (lf 2617319431) (lf 136347495104528) (lf 2617319431) (lf 2617319431)) (node (lf 15906201741) (lf 1116998268757852224) (lf 15906201741) (lf 15906201741)) (node (lf 121510733373595) (lf 630578717843881992) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 882803388063301680) (lf 1007727) (lf 1007727))) (node (node (lf 26940249612297) (lf 837761893560287256) (lf 26940249612297) (lf 26940249612297)) (node (lf 93696104730989123407855638) (lf 860268902083624972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638241477) (lf 8560181037701221892104) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8560280143281303289912) (lf 3490079) (lf 3490079))) (node (node (lf 14698111115) (lf 7084333436405832597532) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 111063492804644) (lf 1564847) (lf 1564847)) (node (lf 138554371817700) (lf 828743699055018004) (lf 138554371817700) (lf 138554371817700)) (lf 3227993)) (node (node (lf 1368103) (lf 9150566937645734903848) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 909828286174543928) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121131113) (lf 9003056024455457079316) (lf 8121131113) (lf 8121131113)) (lf 117658683621400))) (node (node (node (lf 13745036271621) (lf 819750793317302288) (lf 13745036271621) (lf 13745036271621)) (node (lf 855780147877691534) (lf 1135024762163740748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369885) (lf 9002677715489687502856) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 909834881834975280) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161191059) (lf 837769590141796376) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 891789698409218060) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040911047) (lf 8559955859918876213260) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 1044950569250865212) (lf 3244337) (lf 3244337))) (node (node (lf 121506572230797) (lf 9150449837458353291292) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 105014501015590) (lf 614467) (lf 614467)) (node (lf 13577380161132188991536) (lf 882786895388868628) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3228009)) (node (node (lf 8486285992611741450374) (lf 864786793483468846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092909203) (lf 945863686705791044) (lf 133605092909203) (lf 133605092909203)) (node (lf 1121531563521933496) (lf 129749620228132) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 837765199141748782)))) (node (node (node (node (lf 1597575) (lf 1135014321366990912) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 7896071254737473241142) (lf 57728186064937) (lf 57728186064937)) (node (lf 958485) (lf 1098987173548294214) (lf 958485) (lf 958485)) (node (lf 68727732084845) (lf 1098986069003108388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11476787339) (lf 105558351282192) (lf 11476787339) (lf 11476787339)) (node (lf 63225610002451) (lf 666607518017028104) (lf 63225610002451) (lf 63225610002451)) (node (lf 1892581) (lf 945830694041813000) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1062970465587003440) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 1135012667535654936) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 828743701672427540) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241449) (lf 7231952416195958210572) (lf 15638241449) (lf 15638241449)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567))) (node (node (lf 1564833) (lf 819747496258879528) (lf 1564833) (lf 1564833)) (node (lf 15637995717) (lf 1098983323848310826) (lf 15637995717) (lf 15637995717)) (node (lf 13724936103172250681444) (lf 945837291111677972) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 1135043458626453624) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380318601250) (lf 1135009369000869946) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 712729) (lf 1044956072647655516) (lf 712729) (lf 712729)) (node (lf 141304224719085) (lf 1044926379994775590) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1171471) (lf 756690501989793816) (lf 1171471) (lf 1171471)) (node (lf 16443138197) (lf 909832137216704520) (lf 16443138197) (lf 16443138197)) (node (lf 7315726437) (lf 891787497708158984) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 7305793459875714990136) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 1135043453861691416) (lf 3959660571) (lf 3959660571)) (node (lf 1423172670715281436) (lf 105014500835364) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15772246187) (lf 8560181039900245147660) (lf 15772246187) (lf 15772246187)) (node (lf 3440973) (lf 8707908158857985982556) (lf 3440973) (lf 3440973))) (node (node (lf 303139) (lf 9150449844055423057960) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 882803389875388466) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712130775) (lf 8117477200926966628372) (lf 16712130775) (lf 16712130775)) (lf 136352529055760))) (node (node (node (lf 10134560903) (lf 864776894657298448) (lf 10134560903) (lf 10134560903)) (node (lf 15839084684) (lf 9298122889031309770816) (lf 15839084684) (lf 15839084684)) (node (lf 1126020867820241050) (lf 7453115184498247565320) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105595) (lf 945857082320945200) (lf 2105595) (lf 2105595))) (node (node (lf 10035244966473436872716) (lf 92366493253656) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 101717107957911) (lf 860278797688422412) (lf 101717107957911) (lf 101717107957911)) (node (lf 1099008067021611204) (lf 8560235080896750436360) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227941) (lf 9003074058645175894072) (lf 3227941) (lf 3227941))) (node (node (lf 33537051025429) (lf 9297942725255005323292) (lf 33537051025429) (lf 33537051025429)) (node (lf 96716463925156082222497824) (lf 120959097602084) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7584210991) (lf 945837291111481364) (lf 7584210991) (lf 7584210991)) (lf 3440987)) (node (node (lf 88858040197222780681601030) (lf 6863008546213539004462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59929625468941) (lf 1044940129259290680) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121032761) (lf 882796790993436708) (lf 8121032761) (lf 8121032761)) (lf 136352529055768))) (node (node (node (lf 9740061023700435124228) (lf 963865983540641808) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1135043453861691468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103053766813) (lf 74770817515528) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 1062957271447273520) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161240211) (lf 100063074762776) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 945860934504169484) (lf 66524279136281) (lf 66524279136281)) (node (lf 15503777959) (lf 828739301008506892) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 1062977062656868412) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 981870486714155036) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 909818390569893926) (lf 1663171) (lf 1663171)) (node (lf 7986896947) (lf 990873288056373268) (lf 7986896947) (lf 7986896947)) (lf 3244397)) (node (node (lf 26940786663461) (lf 95665028431918) (lf 26940786663461) (lf 26940786663461)) (node (lf 1089988771729391762) (lf 1044942878508122180) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615723) (lf 945857082320945188) (lf 8389615723) (lf 8389615723)) (lf 95668451278894))))) (node (node (node (node (node (lf 90119) (lf 1116999922186387510) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 963865985285799982) (lf 26940786663433) (lf 26940786663433)) (node (lf 958547) (lf 1098986069003329604) (lf 958547) (lf 958547)) (node (lf 16980599027) (lf 107756703416356) (lf 16980599027) (lf 16980599027))) (node (node (lf 11342520453) (lf 864791188308672528) (lf 11342520453) (lf 11342520453)) (node (lf 62126769446959) (lf 9298276023513268551766) (lf 62126769446959) (lf 62126769446959)) (node (lf 778319) (lf 1062924286098178056) (lf 778319) (lf 778319)) (node (lf 2105593) (lf 1044943972181000240) (lf 2105593) (lf 2105593))) (node (node (lf 1946329107) (lf 102259816349720) (lf 1946329107) (lf 1946329107)) (node (lf 11511308769138242404392) (lf 1044912086343999500) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66528037642281) (lf 8560054939110678544396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 7748542345840383574084) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 85769423798300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1044940128051331110) (lf 1630279) (lf 1630279)) (node (lf 16443662547) (lf 7231952420594004721684) (lf 16443662547) (lf 16443662547)) (lf 3457393))) (node (node (node (lf 1597587) (lf 13087146062) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1116992771199696950) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 1044946171204460618) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 1062960569982205988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7453250302387237781643) (lf 1135012667535654928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 105012487651336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 7231925392399170682888) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 882803388063383602) (lf 3244301) (lf 3244301))) (node (node (lf 14429642887) (lf 136347495530520) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 891794096455729172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 8707691942095406694412) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 8560280150977884684358) (lf 3162439) (lf 3162439))) (node (node (lf 1564823) (lf 837761894768394280) (lf 1564823) (lf 1564823)) (node (lf 1908933) (lf 107764957872176) (lf 1908933) (lf 1908933)) (node (lf 16980582645) (lf 7305793440084505690132) (lf 16980582645) (lf 16980582645)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 102258473893904) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 963875879145537600) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357961290) (lf 1062977062656868447) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975708) (lf 7305793449980110340134) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5301985295) (lf 85767007469592) (lf 5301985295) (lf 5301985295)) (node (lf 16376021140) (lf 990866691188293640) (lf 16376021140) (lf 16376021140)) (node (lf 7315693637) (lf 1098953083654209544) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 8707746009480191049784) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 756690504405811228) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 105015708942372) (lf 532543) (lf 532543)) (node (lf 68727060930661) (lf 8707809035685718540300) (lf 68727060930661) (lf 68727060930661)) (lf 3408207)) (node (node (lf 1400995) (lf 1134999473396219944) (lf 1400995) (lf 1400995)) (node (lf 128656485138570) (lf 1044940128856637490) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577781943) (lf 8560235087493820203028) (lf 16577781943) (lf 16577781943)) (lf 107214866432024))) (node (node (node (lf 11208417415) (lf 837761893560287248) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 1135012667536048192) (lf 61026049810471) (lf 61026049810471)) (node (lf 8389369947) (lf 6789068426640514777096) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 107756703416368) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 864786790262095896) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 860285394758287372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449927751) (lf 666609713080860684) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 1044942872669356092) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569869) (lf 837755297698627612) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115624272032) (lf 129749620613156) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129856946281) (lf 7231871355800711905300) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)) (node (node (lf 127005338443943) (lf 837765193303277614) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339913230) (lf 108864469516348) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956283625) (lf 4026925092) (lf 141303956283625) (lf 141303956283625)) (lf 85767007789084)))) (node (node (node (node (lf 1106053) (lf 105558217089088) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1135002771931398190) (lf 31339370061861) (lf 31339370061861)) (node (lf 5570600981) (lf 945864779774967878) (lf 5570600981) (lf 5570600981)) (node (lf 16846315739) (lf 134148203708452) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033271307) (lf 1135007169977434128) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 105014501302310) (lf 62125695639569) (lf 62125695639569)) (node (lf 843877) (lf 7453232278088559411208) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1044946171204288560) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 1135009369000722456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719529) (lf 81370236092436) (lf 106115288719529) (lf 106115288719529)) (node (lf 13282196226605860044840) (lf 891789696731316236) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3350935) (lf 8117513256112264724548) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 9298275991627431346204) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 860285396771553322) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315731) (lf 8117396136133673811988) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 1409359877) (lf 117660831318102) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 9298276005921082507318) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211661586583) (lf 990907379560972370) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 1062970465587003428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 42333143965709) (lf 138546787221520) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824083) (lf 828737104602660872) (lf 12550824083) (lf 12550824083)) (node (lf 1990891) (lf 7453313342881852227592) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 8707773027779420438578) (lf 3440913) (lf 3440913))) (node (node (lf 31337759285257) (lf 138546787237912) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 945837291984273428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846266603) (lf 1098955282677465100) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 8560280153176907939914) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 9150422822457658785832) (lf 4362346525) (lf 4362346525)) (node (lf 127556637982856) (lf 115461539381296) (lf 127556637982856) (lf 127556637982856)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543)) (lf 3473791))) (node (node (node (lf 1105927) (lf 117653515730960) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 1135012667535753280) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139091) (lf 1099008059235991647) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 8560280133385698639910) (lf 1056891) (lf 1056891))) (node (node (lf 26939175854093) (lf 1134992876326060056) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508531) (lf 1062924286098661384) (lf 65424767508531) (lf 65424767508531)) (node (lf 6778560549) (lf 8560172030501967134728) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 9002920936257845018680) (lf 3359007) (lf 3359007))) (node (node (lf 12550627475) (lf 9150341751067296202780) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 107758515421220) (lf 1581247) (lf 1581247)) (node (lf 13429788191944845590604) (lf 8707908114877520871436) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162451)) (node (node (lf 10773348921001831055364) (lf 963862686750916648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 882810542673657912) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440393833) (lf 8707854076080038838292) (lf 66528440393833) (lf 66528440393833)) (lf 5100822552))) (node (node (node (lf 1122313) (lf 92366493253648) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 138546787237964) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 7748299118475156291592) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 129749620326448) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 95665028186136) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 882810539720867852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 7231790286609372577804) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 945866977925742652) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 864776895597117468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 105014500917286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577312605488510992432) (lf 8707628896098669903892) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3342691)) (node (node (lf 127005875364007) (lf 9297996778346138517550) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 891820484734795844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284712) (lf 115454224236580) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 92364077334563)))) (node (node (node (node (lf 1597573) (lf 981891934036115520) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 9150422830154240180278) (lf 57728185999397) (lf 57728185999397)) (node (lf 761877) (lf 1044943972181205062) (lf 761877) (lf 761877)) (node (lf 16846119099) (lf 990899676335603748) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403029131) (lf 1116994970222805008) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333628944) (lf 860264503768612872) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 942183) (lf 74770817613832) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1062964968028782640) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 981890277923356696) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 81370236190740) (lf 16711622825) (lf 16711622825)) (node (lf 15638257833) (lf 1062926485121531916) (lf 15638257833) (lf 15638257833)) (node (lf 3473729) (lf 8560280149878373056580) (lf 3473729) (lf 3473729))) (node (node (lf 1319067) (lf 783718701655769128) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 891806191083634730) (lf 14430036103) (lf 14430036103)) (node (lf 2007157) (lf 882786895388966932) (lf 2007157) (lf 2007157)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 1117012567442522202) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 9298023806540972556346) (lf 1400875) (lf 1400875)) (node (lf 135254360244374) (lf 1062964973599031378) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105067245805) (lf 882796790993518630) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537246859) (lf 136347495825424) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 882780300131205128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1044936275599523896) (lf 3277077) (lf 3277077))) (node (node (lf 3825410057) (lf 1135026961187029016) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311931) (lf 1062954525352886292) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943787) (lf 8560172032700990390284) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 9003002015344788996178) (lf 3293515) (lf 3293515))) (node (node (lf 12953329821) (lf 7896071247040891846696) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 134153237332016) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986667575) (lf 8707754996888236507156) (lf 7986667575) (lf 7986667575)) (lf 95668450738192))) (node (node (node (lf 4764803079) (lf 138546786795536) (lf 4764803079) (lf 4764803079)) (node (lf 1392780) (lf 1135012667535769664) (lf 1392780) (lf 1392780)) (node (lf 138003407855819) (lf 6789032397843495747592) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 101159096746032) (lf 1007711) (lf 1007711))) (node (node (lf 82208726765350394861289480) (lf 864783491727163416) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407757334) (lf 666609717040283660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443613413) (lf 8117477194329896861704) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8707854095871248138296) (lf 3522847) (lf 3522847))) (node (node (lf 14698373275) (lf 783712102170083356) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 111057050353700) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 81367887282196) (lf 1957999) (lf 1957999)) (lf 3342681)) (node (node (lf 30239724216359) (lf 1116985074618597416) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 945857083193573432) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528306077753) (lf 9003074038853966594068) (lf 66528306077753) (lf 66528306077753)) (lf 117660831105048))) (node (node (node (lf 22541666230281) (lf 837765192095219728) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260774) (lf 1117012562409111628) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718491165) (lf 747672307484622856) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 945863679390810160) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 864791188308672536) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 909804095509356556) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 1098993765584617532) (lf 3162419) (lf 3162419))) (node (node (lf 88521223348365) (lf 9298023790048298139676) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 882810541465698342) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 891794094777827348) (lf 1990771) (lf 1990771)) (lf 3309929)) (node (node (lf 8486322021408760414342) (lf 9150449847353957941294) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361344659) (lf 945863680263340100) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410315186360) (lf 134148203610148) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 864786796906020910)))) (node (node (node (node (lf 1204363) (lf 117660831105100) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 864791191529979958) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852499013) (lf 1098987168514957382) (lf 7852499013) (lf 7852499013)) (node (lf 68727732019261) (lf 909835981346619428) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13624270987) (lf 963875879145439248) (lf 13624270987) (lf 13624270987)) (node (lf 63225878437907) (lf 105012487553032) (lf 63225878437907) (lf 63225878437907)) (node (lf 1925349) (lf 990866690986606600) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 1098999263142838320) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 5235114008) (lf 5838921751) (lf 5838921751)) (node (lf 67624059232307) (lf 105013293056020) (lf 67624059232307) (lf 67624059232307)) (node (lf 16712016041) (lf 7453313345080875483148) (lf 16712016041) (lf 16712016041)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 819747498674798632) (lf 1269911) (lf 1269911)) (node (lf 13356277897) (lf 105015306240048) (lf 13356277897) (lf 13356277897)) (node (lf 139104933028083) (lf 990873288056471572) (lf 139104933028083) (lf 139104933028083)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 85763786211344) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1116994970223247418) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120885273) (lf 1044956066809110620) (lf 8120885273) (lf 8120885273)) (node (lf 141304224719069) (lf 1062940778772693030) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1140973579) (lf 783712100156669976) (lf 1140973579) (lf 1140973579)) (node (lf 16443187349) (lf 909801897895477256) (lf 16443187349) (lf 16443187349)) (node (lf 7852597349) (lf 909801896486076424) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 7453367412465659838520) (lf 3490073) (lf 3490073))) (node (node (lf 6107144219) (lf 6420223628153316507676) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656265465914) (lf 91265840758820) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9224444023324234301610) (lf 7748542315054057996300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 9003056064037875679324) (lf 3457357) (lf 3457357))) (node (node (lf 319523) (lf 9298023796645367906344) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 891817741525762098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 8560199058696801173524) (lf 16712130743) (lf 16712130743)) (lf 85766403489816))) (node (node (node (lf 11208302727) (lf 85767007469584) (lf 11208302727) (lf 11208302727)) (node (lf 1933452) (lf 981890279399964736) (lf 1933452) (lf 1933452)) (node (lf 1126020867820175514) (lf 8559919828922833928200) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105591) (lf 990893079265738800) (lf 2105591) (lf 2105591))) (node (node (lf 10035244966473436872712) (lf 1116985074618007576) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 101717107859607) (lf 747674510333100044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 9002956938666584981512) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 891820483057057852) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477269) (lf 7084369465202851627036) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268288241712) (lf 120952655151140) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449731119) (lf 1044916484390027284) (lf 7449731119) (lf 7449731119)) (lf 3473755)) (node (node (lf 88859811120685952419553314) (lf 7084369475098456277038) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12249052438445024641036) (lf 1062954527768805432) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 113643749955258445950943288) (lf 1044926379994693668) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 138551552344088))) (node (node (node (lf 9740061028098481635332) (lf 95665028186128) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 119854284357710) (lf 35737416622121) (lf 35737416622121)) (node (lf 16980353181) (lf 882780298319003656) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 1098986069003108400) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161436819) (lf 1116992771199516696) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 945832893937762316) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076870068535266164902) (lf 76969840771084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 1099005860212703292) (lf 3424567) (lf 3424567))) (node (node (lf 720662262378037388) (lf 85769423781916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 945860936248999974) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 1044916484390125588) (lf 8255332403) (lf 8255332403)) (lf 3342701)) (node (node (lf 31338833174565) (lf 1116988373153185838) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970752647314) (lf 1044942872669577284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 990893079265738788) (lf 8389615707) (lf 8389615707)) (lf 1116988376039227438))))) (node (node (node (node (node (lf 155655) (lf 878307492936286266) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 9150548926545760272430) (lf 57727649128487) (lf 57727649128487)) (node (lf 679957) (lf 909835989198389318) (lf 679957) (lf 679957)) (node (lf 16980599019) (lf 120952453562404) (lf 16980599019) (lf 16980599019))) (node (node (lf 92368171745412) (lf 100060658843664) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688721) (lf 9298276025712291807322) (lf 62125695688721) (lf 62125695688721)) (node (lf 2105565) (lf 1098953083654012936) (lf 2105565) (lf 2105565)) (node (lf 17249018049) (lf 1062958370958917680) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944596496389) (lf 981886979388424216) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526455) (lf 1062926485121916940) (lf 12953526455) (lf 12953526455)) (node (lf 108807751488355205487820840) (lf 828739301008605196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391803) (lf 8117477227315245695044) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489035404) (lf 1134992876326469660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687948871) (lf 1062954526560845862) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 136352529055822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1135007169977614390) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839151175) (lf 1062960575552520266) (lf 5839151175) (lf 5839151175)) (node (lf 68726792364093) (lf 1098989367538040868) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1155085) (lf 117653516156944) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 74773166424072) (lf 12550856883) (lf 12550856883)) (node (lf 1990887) (lf 828737102253850632) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 945853783786094642) (lf 3293453) (lf 3293453))) (node (node (lf 14429905047) (lf 138546787221528) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 909832138022010900) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255266859) (lf 9002839847275296391180) (lf 8255266859) (lf 8255266859)) (node (lf 3211591) (lf 9003056051943247773766) (lf 3211591) (lf 3211591))) (node (node (lf 855771900466610318) (lf 837761894902612008) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613961) (lf 107758515421232) (lf 1613961) (lf 1613961)) (node (lf 16712114405) (lf 7453367392674450538516) (lf 16712114405) (lf 16712114405)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 105557411430416) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 981890277923455040) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 1099005865245966440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 8560172046994641551398) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11745222795) (lf 981870486713761816) (lf 11745222795) (lf 11745222795)) (node (lf 16376070292) (lf 1044940126038065160) (lf 16376070292) (lf 16376070292)) (node (lf 7315693605) (lf 7453367386077380771848) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 9002893914660080746552) (lf 3473693) (lf 3473693))) (node (node (lf 10537361547) (lf 756690504540028956) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 12818284580) (lf 516155) (lf 516155)) (node (lf 68727060930637) (lf 9002956940865608237068) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 1466531) (lf 92366493564968) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 1062954527366152242) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577650871) (lf 8707809040083765051412) (lf 16577650871) (lf 16577650871)) (lf 107215269134360))) (node (node (node (lf 13355901063) (lf 864783491727163408) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 9298276011418640646208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241869853) (lf 666607515668217864) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 111055640952880) (lf 2056383) (lf 2056383))) (node (node (lf 3422740499) (lf 95662612267032) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 860288693293219852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 666609713886167052) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1062957271447273532) (lf 3309863) (lf 3309863))) (node (node (lf 85835946946058649289785356) (lf 837755300114546716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 140750441922744) (lf 134153237332004) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129722695729) (lf 8560036929110215540756) (lf 62129722695729) (lf 62129722695729)) (lf 3162467)) (node (node (lf 100616656707719) (lf 837765193437495342) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 108858027065404) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 107756703318052) (lf 141303956283577) (lf 141303956283577)) (lf 963877533110681628)))) (node (node (node (node (lf 1138821) (lf 107215269232704) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 9298276001523035996206) (lf 26940786647049) (lf 26940786647049)) (node (lf 7852417045) (lf 990900782491205702) (lf 7852417045) (lf 7852417045)) (node (lf 16846315707) (lf 891820483057057828) (lf 16846315707) (lf 16846315707))) (node (node (lf 2885902347) (lf 864793387331960848) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446929) (lf 107764958093380) (lf 62126769446929) (lf 62126769446929)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 1062960569982206000) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 105558217064472) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297257) (lf 860278798225293332) (lf 136901614297257) (lf 136901614297257)) (node (lf 13282196226605860028456) (lf 909804095509233676) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375425) (lf 8560235113882099269700) (lf 3375425) (lf 3375425))) (node (node (lf 778267) (lf 6862972514117985091624) (lf 778267) (lf 778267)) (node (lf 12027736550504384708614) (lf 882810541734133802) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315699) (lf 8560117993903508357140) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 1117010368419266646) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 864793388137316410) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135254360342726) (lf 990907373118521426) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792889672121417788) (lf 1062977062656868388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887580933094851559428) (lf 117655261069328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308986035) (lf 105012487749640) (lf 16308986035) (lf 16308986035)) (node (lf 1925315) (lf 7748461248061741924360) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 8560280139982768406578) (lf 3457297) (lf 3457297))) (node (node (lf 1677893641) (lf 117655261069336) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998013082) (lf 990873288258060308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906726091) (lf 7453367388276404027404) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 8707854105766852788298) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 9297996775047603634216) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 120959097602096) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 8707745989688981749780) (lf 8121147479) (lf 8121147479)) (lf 3506559))) (node (node (node (lf 1006706695) (lf 119852807421968) (lf 1006706695) (lf 1006706695)) (node (lf 129205167055019) (lf 981890277923471424) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439131) (lf 5460866824533992112136) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 891806189405732906) (lf 1056879) (lf 1056879))) (node (node (lf 26939175854089) (lf 783718697226534936) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 1098983321566609416) (lf 30239992635415) (lf 30239992635415)) (node (lf 15906709733) (lf 8707745983091911983112) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 8707809059874974351416) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 9297915703657241051164) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 108864469516324) (lf 1564859) (lf 1564859)) (node (lf 16980484331) (lf 9003056020057410568204) (lf 16980484331) (lf 16980484331)) (lf 3195219)) (node (node (lf 10773348921001831055364) (lf 9150548923247225389096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 882806688410271800) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147497) (lf 9003001981259928535060) (lf 8121147497) (lf 8121147497)) (lf 13086851096))) (node (node (node (lf 13745036271623) (lf 1116985074618007568) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971407) (lf 117655261069388) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389369933) (lf 8117233999950018412552) (lf 8389369933) (lf 8389369933)) (node (lf 1153058960071049406) (lf 134148203708464) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10403094675) (lf 1116988373152940056) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 882782499154460684) (lf 1515577) (lf 1515577)) (node (lf 15638257863) (lf 7453151215494289850380) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 1044946171204288572) (lf 3506479) (lf 3506479))) (node (node (lf 86322065875085) (lf 8043645193033766928412) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 860285396503117862) (lf 565315) (lf 565315)) (node (lf 13577380161132323242032) (lf 828743699055116308) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178857)) (node (node (lf 6715398561535624495238) (lf 864786791067549742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 909834889686761540) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302812360888) (lf 120952453464100) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 92364077555752)))) (node (node (node (node (lf 1138823) (lf 107215269527616) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 864791189114060854) (lf 57727112224777) (lf 57727112224777)) (node (lf 958533) (lf 1062958376529264710) (lf 958533) (lf 958533)) (node (lf 9298289549712696230074) (lf 1044942872669356068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476770955) (lf 1135009369000722448) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 630578720997998600) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 882780298319101960) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 1098993765584617520) (lf 3326211) (lf 3326211))) (node (node (lf 3691192343) (lf 105560632983576) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780456) (lf 860285395295158292) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16712016101) (lf 1098955282677366796) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 8707854102468317904964) (lf 3506497) (lf 3506497))) (node (node (lf 1319063) (lf 9297942731852075089960) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 909832139498405930) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121131123) (lf 891794094777925652) (lf 8121131123) (lf 8121131123)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 1135026965952036954) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488267) (lf 102262098198586) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108003719927611542) (lf 1098993770618060882) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245789) (lf 891803990382477350) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537246853) (lf 138546787516432) (lf 10537246853) (lf 10537246853)) (node (lf 12416606357) (lf 891817738707189768) (lf 12416606357) (lf 12416606357)) (node (lf 8929278100447367282850) (lf 9002839845076273135624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 1062950674377441336) (lf 3293461) (lf 3293461))) (node (node (lf 84626873552489231146975240) (lf 136347495825432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 1062930883168428052) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 8707745985290935238668) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 9003056058540317540434) (lf 3342667) (lf 3342667))) (node (node (lf 1319069) (lf 8043645199630836695080) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 134148203995184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130803) (lf 9002902902068126203924) (lf 16712130803) (lf 16712130803)) (lf 107215269134352))) (node (node (node (lf 4765048839) (lf 756690501989793808) (lf 4765048839) (lf 4765048839)) (node (lf 1933482) (lf 963875880890449984) (lf 1933482) (lf 1933482)) (node (lf 1126020867820241098) (lf 630578718649188360) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 974959) (lf 882806686598234160) (lf 974959) (lf 974959))) (node (node (lf 10035172900632860393480) (lf 92364077334552) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730988573316399126) (lf 105012755988492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15906676933) (lf 8560199052099731406856) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 9003002001051137835064) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 783712104586002460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222010417) (lf 115461539381284) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584211051) (lf 882786895388770324) (lf 7584211051) (lf 7584211051)) (lf 3359067)) (node (node (lf 30239724199943) (lf 1134999473396514856) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458639373) (lf 990896933730746424) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121131065) (lf 91262686642212) (lf 8121131065) (lf 8121131065)) (lf 119859854393368))) (node (node (node (lf 79790579942186610048679940) (lf 864786790262095888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 136347495825484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353243) (lf 74770012209160) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 990899676335603760) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161207443) (lf 100060658843672) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 909832137485139980) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577781959) (lf 9002677717688710758412) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 1044956066809086012) (lf 3195187) (lf 3195187))) (node (node (lf 121506840682645) (lf 85767142080540) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 882796792805621798) (lf 1614019) (lf 1614019)) (node (lf 7852679251) (lf 909808493555744788) (lf 7852679251) (lf 7852679251)) (lf 3342697)) (node (node (lf 8486322024707295297670) (lf 9298023799943902789678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 990899682979577924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410180968632) (lf 101159096746020) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 95668450983982)))) (node (node (node (node (lf 1335435) (lf 136352529055820) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 9150449851752004452406) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241689621) (lf 945866978798223434) (lf 6241689621) (lf 6241689621)) (node (lf 70926889492541) (lf 1044943972181000228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11476885643) (lf 981890277923356688) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 74773166325768) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990885) (lf 1044909887320358920) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1062977062656868400) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 117653516156952) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 882810540257738772) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117020816129425576) (lf 7748461250260765179916) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 9003074065242245660740) (lf 3195205) (lf 3195205))) (node (node (lf 1269903) (lf 9150404808059149271080) (lf 1269903) (lf 1269903)) (node (lf 1908935) (lf 105015708942384) (lf 1908935) (lf 1908935)) (node (lf 16712114419) (lf 1044916484390223892) (lf 16712114419) (lf 16712114419)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 92361661284368) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 1135009369001164858) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 991257) (lf 1062970471157170268) (lf 991257) (lf 991257)) (node (lf 141304224653533) (lf 1098969576328527910) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973575) (lf 819740897712504856) (lf 1140973575) (lf 1140973575)) (node (lf 12349489300) (lf 945860934235734024) (lf 12349489300) (lf 12349489300)) (node (lf 7047258181) (lf 990866690986704904) (lf 7047258181) (lf 7047258181)) (node (lf 3277083) (lf 7748515317645549535288) (lf 3277083) (lf 3277083))) (node (node (lf 3959644179) (lf 6715371533333206204444) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064114716) (lf 105014769303588) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1941613) (lf 8117477196528920117260) (lf 1941613) (lf 1941613)) (lf 3490125)) (node (node (lf 352291) (lf 92364211847208) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 891810589130145842) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880279) (lf 8707773011286746021908) (lf 16577880279) (lf 16577880279)) (lf 107212852920344))) (node (node (node (lf 13355786375) (lf 85769423388688) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 9150566950839874437184) (lf 1433647) (lf 1433647)) (node (lf 1126020317460381850) (lf 8707493781512778776584) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105583) (lf 1044936275599491120) (lf 2105583) (lf 2105583))) (node (node (lf 10035244966473436856328) (lf 1134999473395925016) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 135802102669479) (lf 860280996711710732) (lf 135802102669479) (lf 135802102669479)) (node (lf 7449944167) (lf 8560280116893024223240) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 909834881834975292) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 819740899189112860) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 127556167467044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 1062930883167944724) (lf 16040943791) (lf 16040943791)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 819750797209681966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153036) (lf 1098983324787834936) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136905775554793) (lf 1062940778772611108) (lf 136905775554793) (lf 136905775554793)) (lf 783715955829489692))) (node (node (node (lf 9740061028098951421958) (lf 1116988373152940048) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941189333009) (lf 1135026961187029070) (lf 26941189333009) (lf 26941189333009)) (node (lf 138553297944732) (lf 909801896485879816) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 909835981346619440) (lf 17249050873) (lf 17249050873))) (node (node (lf 7748434236364146507923) (lf 1135007169977434136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 990868890211549196) (lf 66524816023593) (lf 66524816023593)) (node (lf 1908841) (lf 1044912086343516172) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 7453376426261984362564) (lf 3506487) (lf 3506487))) (node (node (lf 8117288054694580748428) (lf 1116978477548535836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 945847187588923430) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 1062930883168043028) (lf 7718199347) (lf 7718199347)) (lf 3285391)) (node (node (lf 22542605918217) (lf 1135002771931103278) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056095482002) (lf 1062957277017636932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 1044936275599491108) (lf 8389615675) (lf 8389615675)) (lf 1116999921649516590))))))
set_option maxRecDepth 524288 in
private def p26319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a34bc7a90d2d1d5e3d487568e871ea43a147058f521c1237dc7a90df5050e3bf81428f1b1dfc3c6470b8efe1c2a381c77f0e051cce3c787328de71e3c37946a58f1e1a92378c7990de11b563cb86d48d171e5c345474d8f2e1d3232cc7ad0cb11db63d886588ed71eac32c47698f5e19623b3c7a70cb112663b484988dab1d9c24c46d38eda1262368c76b0931064e36981928d9f1b440c946cd8daa064a35fc6cf03251a5e366819282871afc0a1400b8d2e002a349c69300151a3e347800a8d171a2c005500d80920e0a190c34706410c8e1a38322864b0d1c19244478902111a1f2c48507c90ede1b983b687770dcc1dd43b586e60ed2628c41918a140161bb90049fe30d3c7f84dc386ee370a7ebc34f1fad3fa61be8fe89f4713ec7d14fc18a523f027cfc37b1f3d3e861bd8fa09f0f0dec7c34187868e061a7c8c37b1f213e061b88f809edb011c7b6427586a609d213dc35304f50e0e1bb838287870dec1e143c186f60f02173c35105cd0bae1a882ea85db0d4417643f786fa0fda198c34f06610cae1a7832a86530d3c19441f5838607d20f8c1c303e107de0e181f687ff0df41ff43f986fa0fe20f7c1c303dd0b961a882e485d30d441744f4b818e3d2a15ac1c7056909460e28250872f0de41cb43c586f60f121e3c37b078d0ff61be83fc86cf0d341b34365869a0d927ffc3791ffd3dbe1a88f6e9ec3070c7b0479380921cd235dc7930d75402e7a781f509e20eb237ec7930df940261208328a00f05240be500589ae0e0a7b1c1531ec5400e02e8069075940063378271034d3ffe03484fb072d3ff60e3860b0c0a0ad27fdc0c9018e009a7fcc4050836105c6d4447b8c1211ec32243fb86fa0fea7fbc1ad066604ec0b54ff58846103c78746cb8e361b2a7f9c1410c060fa42234ff18c160caa3c8c7930f2123467f88ff311aa0bd44684ff386020bec4cc4ff186060be417f88f49fdf13c428f4fed80ba0104043499f9b62101c78943fb8b220fea47ec99f11f9051e0a380b502f93a5e73e8d81081a3a5a1fdc0fd07f53fae48c833312150cb61a7832c933f3fac17e82f3133d3fae4dd82f7143d23f647e88dd05e224627f4c0f307f93f9e02081131fcb00640434fe382a20cba7f0c4f909ea19ba7efc24106550a8e0e082a29fbb0d5c4518a631fb70a1c4fa4fd986fa03cc1fd4fd78c160cb251cca4b12fe0ccc51c4fd586fa0fea7e9c4e100aa142c03e87750d3f1d8c34f4fd18cd63d227afc1c309e207c2376cf5f0dd93f3e0608268865f0d3c1974fcd869e182c1974fcb8292060a13cc35304f13f261a681b506c93f1e25f850a9a9709d469fc5610abe12da69bc397075934ce69f8d371a660f2c6a54d379a7e3f1c1e48d369f8f0f3c69fcd411a7e0f546974fc59ade04bc6494fc38cc6196c2fa469586e614a434a8fc09e2f0f441e68f169f8306fc048823e8e431d8c39046b78ec61ada7a7c4fb1e9d0da61a6868903720da27dfc6891f7b06e41b54fbb8ab60d2c14380c104cd3ee633b835e8c9702d43258061004d3ede2618fb5805e3dc22f5c5e30bd619ba7d9c09104791bd63cb86f49f6304bc6b94faf85020a2c43b4fad841e08146ed4fab9bce07fc71a42d386920b4a7d4c69b0e3d3e9e01883809f4b0de403183969f470b647a74fa181320f0a7cfc14b028e0f0a7cec125004e05140d34f9b8e1e3e663d486ec8d871e7c3614f978ae23e567af87429f27181c30284b683e7070c0f94f9181320f127a7c1c31e9d0db61a6836c9f1f13442f4851e9f1b063406d4f8b827a11227c4c55b050215c27c3c099078d3e161a481d50ab609a40c882d4830f180c0a08322830b06140ca81869f070bf417b8a16839f13040e74f8189d2015c1c744ab813e12ac25484a504a205340134f7f839a3df603d8f7b8db21a6e3cc869a8bef06ec36b81ce8be717dc32e85f29ef31dec36d4f778d1a1c727bac211039907460dd803503a13dce291854a9ee306ec0e8477b8f1e1dea7b7c5c7024e0ba2397c72f0f2e1c727b6c4b3093e0e0a7b5c5c7024e10ca35ac6dd0efe1ad27b4c72f0f2e1a8a7b3c5df0bca19ba7b2c199032e09e433482ea9ec7182422d4f4186f63d027b0c4f104460b7403281f49e8314ec05183c481df124c28440ed81de03b40d3427786a609da325c16f02ea02d40d380ed1e811926324865b0c953d060e180b9004e05bc0ba8f408e571d8c3954f5f8f521e02392c7970e5d1a3634687249ebb1c943cb876e8e7b1e1c39e473586ee1cd2374c7970dd13d6e1e78e768ee313841c646918d221dc2393c6910e4d3d662e98d168dd7174c28546e58dca1e6437b469587721a5437547798a9a1cbc3cb87789eaf19d42b8473589b20e0a139c35304e51a5634a87348dc71e5c3714f5589c6142a357c7870d5d04960908125004d3d4e091811f004d0dae1a6836a9ea3030414180dc9e9f01a40fa4f4d8e0a1ea43cd4361868a0d827a5c6610cbe090c13b4ec9832e06740c14ebd9d7a3b041e68ec89d7b0f441eb8ebc9d973d2c76583d91d793d2e1e983cd1d893d260b88177034d3d1e0e1801b095207da204c41d08123b420e6c1bb03993d16142828f10e93d0e0308f4180ca069a79fc285051e21fa6e1c0470705314620184111b85313e0198c4f005600bc6724c4f8066318401a8c4e806700b4019803918a1) (q (ReplayFast.packedGroup 6 0x26f2895c5670a9544a604580b28d4b1a9436d512789c201541c751258cc219ac2fa512389c23f1a890c6610cd617c288fc4d900860e0a88ec21116d9446e1078b6ca23316147f451178cc219ac2f6511586a20d4c02e81eea1a7156c8695113868e17fc3b351118df61c3a81ec67d03660a3c81e510f8e321db2886c1c5038609d2885c3f3086d162e2c7858aa21317fc3175107804e3fec85e5105807207220b6c0ad035605b2881c27704f209140f284b6a20313fc2b390c7075943fe2988552a103031484050fd80fa43ee7bd81cca1f31a142f850f78d0a403a80bd01706c50c8e09d85ff064543d62e282eca1e711d481950f18a8e235a32cc56b0f0a1962877ce9f19c2083c71750ed842637c2819c337206543ae875821b041a38ba875cdf3042a3a7a874d0e921d637fc1078e5ea1d7087410b8de2a1d3324c659821118f1439e7a9802705520ba2872c1250869402617d81170b620b52797c50520113c1e093843681f734cc3d48f0707b23cba07bc0fb01ee069a871c6770bfa11a482c45b582920cba1cdc39d073608b208ec11d0b691c1e3838710a16342c41c050e18c0640ba86fc1b31f7619f47cc870f06c543760d58675015a41ba7c6c1ab0d621b247c650db84820cba86cc0c903d609e2367c6cf01b51b1609d834703561b140b380cd01a2435e35f86bb026d1b1636286c10d761a5c06781368d131a2424550d58bfa18ba869c2870add4306860816aa1a3198c2e085c71fb2116a867c12708694336380876ca1973fec13c445986fa0dec22c50c9829206022dac5b505a51d2e366874aa18f01b406e50c5a0020372363c0dd0d8e05aa861c30d06da42de32e865f216d40c6818816ca1831b243845033827617fc819816ca17f40c431650bd848609da85dc3470e0a1a5c1918115052e0ba285cc691093142ce0f0827504e619a485950b783c242d613c90b383460baa354c6a90e4542c628590af8d221c7a856c4ff046142ae0239004a153184c124832ea14f01047d78026a14b3ebc04350a3829611e40c15067a0ce0f8a850c10902d1427e3868448a13b0d840b6909b8d921c5a84cc0c301b541be2a3906ea12f418c120836b212b06540cc905ea077199481d50158d02405282ec13b20b9424e29f825ca0bb0cdc82e50918b0a3f62367c6af0d9d423e3ac8744a11b197433186468efb1aa43be508b8d02182c32350899a22342c1e48d0ea10f0f3473d50858b7e19ba841c3b1210315741f1458b8b1619ba83fc55d04cd41f6285907b8d221b62830c14920c141e601b80b287a341e41eb83d11ce541e673b83cd1d1541de29c8250a0eb184c19750738c1211dc32350718dae3dc2837c0c10ab63e9a836c2412076067c7e6506b82760ccc0b65069867219dc1b05067a002036a832c0c10506036a831c2410cb6197c197819f20754186120905fa0761994197505d8bfe0c9282dc67720b30d8482bc62f20ab1dfc3884573817606342b95053831a40f2828c6e10e45413e7cc86aaa09b11dc245504b8c060ec4224453d848a14f2824cf5305d5411e06283e4a08b185422f504383a60b52809c5592025410614180c1207940fe02280b8a07b0d8480b80daa073156c1429038a077090413b5039a03a40de3c5856ea06b151c33a8475027a17f41d8862f204a1122819c62f20631b2c3d2502f82821122816c25104b13e367c6816ca057052c22e50298ab20f8a813c5fd0891409638687a2a047055430a845ca04304240b5501f8cd210d22b9c325046a09da2b6c5730c9e15b280ec1ad203719f41b050198c5e194c2b750178d621c5a80ac47d201d404e06183e2a0231e142b8478b8e321e2a807c1b70915402e1d88e72a01315642b850018e861aaa7f9c55d04d13a5e7fc8e969fbf03747c585708d8f1abc3634fcf8bfa111a7dcc20b1be13ece1d88444836b06d41b64faf80b2016c0d34fad899e147a7d5c1930ed13e9e06d856f1f171acc3c54f85802e021a7bac4cf1fdd3d962fe87709ea3030c06e4f17818e09ca325c0450c95352e26485f6933f0d4c80048fd8386402a468c3531a950a061408f848f633fe44cf47af9f5a3eaa3d6c34f20111eae2408ff28f530f4c78b469581221a523d3c34b1f9d1e7e1a98fde8f3b234447e4799851a3eba3cbc3451f711e3e1b78fa68f0f14a47d9477189023e2a3b2c19b1ec91d8e1b887708ebf132c7b841cf8376073a38dc4c11ee90a7e0e0829e839306ec0e44363868a0d8a133c34b04cd08ee0df823a847f06fc11f423d837e08f21dec37307790fb60d98f5087130dc41c4438f86e20e3a16ac34905a907760de81dc83bf06f40ef41db837a076a134c34b04d10ee61b983b885af0d2416b42d186920b420e5c1bb039508e60df8238854b070415242a183820a821afc34506bd0d761a2835c86b70d141ad438186de0e021c5c37107150e361b8838c87230dc41c8437586ea0fb2224c48108910f8e24283e2888b120422246cd8e361b3238cc71b0e311c0638d87008d671c6c35941938eca064a364c7650d911cfe3b2873e8e931d943a4470d8eca1d7a358c7650d611af63b286bc80171c3400546e18e1a1b82354c70d0d511a8638686a08df31c3437c46938ec61a4a353c7630d4d1e163c387848e8f1e1c3a3477f8f3e1e723acc79f0eb11ce63cf87388e0f1e7c38347678f52) (ReplayFast.packedGroup 6 0x5c00c805d04a20ad488d85771836311c5e48b6718962e6c1b884e1038200bc29281cd0dae1a3436a838f0afe10947ea8c368aef0d3c1a882b506a6094488e8bbd16862f145c68bc706e213840dd802f0a4a073436b868d0daa0e3c2bb8b74a23b069433581c10af210d47ea912d223a1014605511d8ba60d3c1a9825109c241f42858b3f223a1dba896c4051861447627083710daa14a429283c5184d446e5678acb156e2b1c54e8aa3155214941b884e10ba606ec2bc90b9a172142a848d07b0a1141f6270850b0eee1b845c24b87898208545c35005851e0a1c4f74fc1924a2f065e08a2497bf1b840e74bc3913221e414288a897830bcc17d8a4a972f129c15a40e581ca0a525c4c4c1170f41f40e74b85805e073a5c0c4c10a162df63bb86e103952de642182f5108d2b9634f8adf825e01f2072cb71069e0d441a98383001a003c00880290092010c02381ef03ee07e425284a709ba145412883c5069e0d4415a81a50cd62b7c5728373011a2de45be80e518262e4c5a78bbd098206fc29481cd086a1b5c7ea86d50afe302a5bec373069e0d4415a81a50cd62a745518ac7155206ec29484c1086a07347ea86d715ee2afa5bcc373069e0d4415a81a50cd62cc45858b11162e13040dd8529086a07347ea86d716562bde2bf86d481cb01541a78351056a039459f8b43037e038c345812f0d3201f2072c055069e0d4415a81bb15ee1a34345838f01ca038c5bac4251faa2f0a57bc6d722092b965938c07172e2aec5a98bc106e206fc045805501c61a4c8824adf96062b4c5788ae515ee2a5456b8adf06e2070407180550122073c349c6930dbd2dc61a8835316df13ec03481f6961f2c3c2ed85d7188d2c3e5ed85d317bd1e361a8835307820f0c252801703ed166e2978f86852b166c587829516ea1e4c5c4878d08262e0259dc01701710a563c68b810b362c3c14a841d16e11e362cd8b0f0f1a2e1459d8b7516de166c58781a50cd610d4201841716fa42445c44b73826a01f25b8cb89057a44bc5b84b6f8f1a0e7c5c24b3b89a640323c6c78d16fa166c587840316ea1e4c898478d9676130427f859b161e1984335878d201a2dd401e8f710dbe1c841c0841717120af42c285f51fd216ac225864116f20f2c5c3438989c20e225b5c64105811e362cd8b0f1676130424f8fd91fd2112c5bc878d16ea00f47b886df0e422cec01e84c10702105c1e58b8909aa2e1a3c6c1a50cd60e6421a459b8f1a166a550c44b1f0d1e368a18aa1167600e43c686df0d6e043420c8b7516da451a550c419025e2dd488f8aa0816702340594adb8022007405c49638aea0a923c6cb3b00723dc426684c116ea2e141d48aa11676446c8824295852a2dca2cdc41b17110a5659d8295170a13042cd80391ee21b7c3538101069e066c0d08353069a1e345c4900516de3f0456d817d02be258c18d8b6b223a14c4128800f0112028c05984d516f20e0c8a5511d84ba3f062cd878d17122db47e05005a27a2df48028b3b052a2e143c68b8905722dc4260859b00723dc436f86b7228604040cd81a106a20d3456d817d02be257408682fb224a25ca802c78d1712166c2068b7516db13646e1478d8b3604042ca913f0589166e14a8b85161e2db415e8b890ba62cec14a8b85098244740fc81cb0dba1e3436f86a7161e2db418a82bd171244dc15b8b6f16e60d3c1a9834d1466166c18d83370c462dac4b98b870a62094c088900504a22b6c5ba8089014600d405983cd16f144765878b6d057a2e2489b82b716de2dcc59d8295170a13041a78353069a450488e81cb225a268c36f86dd06361a9c3c68b6b0b3614c4129833704a22b6c0078089014600d480280b316f2452e1e68b74a23b0a545c2911d1675451636e878d0b35450615e85d317112db614a8b8516e2176c5b6513593ba0bec4724b6d96da2cec14a8b8516e208541a7834d228a268a5b6d14105762dbc5b88b3b052a2e1410a8b73069a0c6c5b591350b4a169c8a28b6d1372159c87f8b86a28b0a54115513596760a545c28b71042a0d3489a514196760a545c28b71042a1984335834d171217bc2ea9135845626ea14ac2951676133489a4fc188322dd214ad1411712134459d829500723dc436f86b7228610645ba8fc1021a370c8a251498b0a16aa7e0c12f08323f028a2cadb228a0a528a3cadb228b057c5b951378af244dc5b7514381ca038c5be913d16dd450620d8294a27f44f42078b7ca27b0d3c1a8913b81fa164415a51398a5e154a89bc34f06a215d42bb82b501fa2df214ac295161d44d61d28b74852b0a5489a8b6e9f833f045505135869e0d4407882b50b222df415d9131880a2e22866c77b0a910a561d582949f830ea45ba4295852a2db2546ca6305f6287214acb3b154200bc5b98a8d069e0d0c1a88353069a083c0e486db0de63f0456d80d110ce223c4428877052a08a418e855b062a211c45185b1201219e48664fc196762a84017820f03921b5c3748b7322622dac12b831b1f822de4899c52f1f2144c65b98b3b1542083c1a78353069a094c04b8b8704a2129424e9131225a44d489989a2a26b26f42d2851ea2670d3419b8627128605ec5c0512d970e2dcc3338661069a44b45c45131970e2dcc3338661069a08a415e83151712190c311891b087e299a897cb7306ae2db2896c6430c46))) (q (q (ReplayFast.packedGroup 6 0x105458f4b4f89aa2d3a565c0e518062c7c15e85db17992aee14a80e503820a6c5b8803d039a1b7c36e87210e160e0455d8c1b07662e4c5cb8b2305762b2c5de8be5181e0c6c238846f067d2e5e26a840d083e302c60785850ee92aee20c829501ca0a6c0e0854309c200f40e686df0e420e0434f86d70d1a2aec5cb8a99053a176c58c4b97972e0a7415e8ace972f2e5c1a8835300ba07dc2538bdd05822b2c20885db17ad2f761a78351178f03c415a4b97959e2b2c56183c90466451a55dc05522591bb614390d30dda1e9a0e0c29b1696070455d8b0b082e2d9c5658b8d88222d6a5a7c5ab095a154a57bcb71053a0eb2565c4d506a20d4c15e86410b56129c0f881f700ba08ca55dc40d0846107c5ab8b6716b6161426a87758c8216aa0e0cb71169e2d7c1a88353224a0a7418a8a9d03de07c454a800d002e006425284a716860d3c1a98251167e070402a84e106de1dd438e868d071e10941e28fd516a62d5c2948af68eeb1e3c3ba8b67057a1e3620c8b0a8eeb1074205842316b62d5c58583fd0226112c0bd8b53079a2b5a2a1c03d0a86073238fc05500f91b4601c812d042643f22bbc0d100f50ece129911b15e20f34603429d8442445214dc29d16e20a6c5f58bfb16962ffc27083b31566085c017909103990ece5b88beb09c2445411081f9174a2f342b385d5039641ec283429b853a2dc45cb85790e3e0a6c5a78c170766085c3ba43b396e2305c89f914b1576149488d8b9285371c7c14d8b63007a0ecc5659115044207e45ee81cd0baa150e36c869122450ece01e84e10af207041b78055042e44745c6868d0daa0e041c6841d08160ecc61f8c35184e112c3c6429b8e3e13842bc834f06a20d4c2a18bc7153a0154018857703f207bc0f88017094a0a6a2bbc4e103820dbc2bb8b5322362cfc292912f0da12f1e2ca86610cd60d4c1a6911504422d045a285ef0ace17545058a63050622d22a1c579069e0d441a9854303f2085c0f781f1222a452c00b84a50a4a0944551471f852e1c7a5cbc29d172e2f1489e840b18612e5e5b88b97177a44f42058c0a972f2f1c89e8b97081630d25cbca9503f244f42a18b8b88162d5a54ac34f06a20d4c0f781f100322e5a2a1c03d037613841b781cd1a961b7c36c87210d220e0489185090b2e150c36a429d96e20d3c1a88353053a2a545e38b8b0032017415a84a70b0e07c46018c1b159e2d9c62581f90062310a5c5cbc706a20d4c0f781f703f213747c38b4b17162ffa848c6d90d2214242b38ba49f0f0d3c1a8835303ee129c15a80f1227a2dc48488f87181610345915091986a103459a4f87869e0d441a981f7094e0ad4078801d094a07bc0fc913d1f0e2d5c833c40d16153e1e01e81cf20ce44fc1e28aba978f2dc41a8835317722ef45a18bc7007a3e1c0f781f9039e07e427086d90d2214242b38b9c9f0f00f402e8aa9042e310e83381cc952b2fec6238bc5227a0aec618840d16610a7614b829d17f61c7e5af871f152a2b1a5e4c09704a12a565af803d18862ec410781cd0dbe1c843c783cb1846446c12b471f807a310c1a883531e8e070c0d281a1222a01740fc81f7094a073436f872107020f541ec83cb18762c0c611803f01323e1c01380b9089605ec07f429d8e3e0a748a18a9515662ffc88a81f917172e942b3909103952a565b8803d152a2b2c60b9115044207e45ee81cf0db21a442ed9122952b00f48a1913f1576446c54a8525154644545c5856703f22ebe8488f70952b44fc55d914b0aea15fc54a4abb807a450c55d911503f22f2254aca9503f2451a54ac03d06a20d4c5d78abf039a1b7c390838107aa0f64561913715292ebe01e914306a20d4c02e81f7094a073436f86d90e421a442848567175a0e041ea83d9175e2a84571514ba27e00f41b7914303821b4c370914703f2073a8a3c35106a607bc0f89115002e12941e28abaa2872dc41a8835309ba13840fb805d156d44fe1e5803d1ee23dce36f872107010a7638f8b7106a20d4c5a58a9d169e2d8c88a805d09c207e45a081f70ace129c284876f0ee61dec14e8b5307963dca14ec36f0382446c59f85250daa0a742a5471f869e0d441a9871f03f2085c0f781f116962d8c0268017094a1374018829b84a22cfc14d83c516a50a762bf913f16ad0a6e292836f03820d3c1a883cb01220e0438e86d50d160a7414d8a128e3f2dc438f8beb169e305c3bac03d16e2073436f86d90d3e1a443ba856717511dd61a883530a12143c26e81f7009a10fc03e471f96ea2d2c5b185770eea2d4a2bbc03109c201541e583810e3a1c8c38f868d0d4215da3bac03109c201541b881c122362cfc292912f0eea1b4428585750afe2d5c89f83810e3a1c8c34686a122830e3c21e807ca27f0d441a983d507b22d6c56b9137889602641fe83c7003244c625281f6a25f00c427080550e561a7c896c38f087601f2833c0310dbe1c843c783d90796419a5bac4e100aa00bc5ba4b8d805e2e32833c4e100aa1b5c36f86d90d1a1a7c348876300fa01ec28481af0186159c2b29066a23b00bc36b81cea2370d3c1a98bdf8a76028c1284bc9839a1b645d586911737159c2844b8d97be1c8a5bac1cd0dae1b7c36c868d0d3e15de348838f00fa10f428540e5852a2dc41a7835106a6039424d84b9093a127c26984d909ae07c40fb81f9009a) (ReplayFast.packedGroup 6 0x2e942bb8b8f009a06f4330826104ae1e1c5f7859b0132154c23d80b88aaf0aec89e85568b9b0bd418088e08aef0d3c1a98bc88aaf105c2018c368a97151c7d3450788062caa264c2611749116e1a783530a622f221f5c40f163d0ece37e86ac863f072c18ecf790a950a862b38506853b13842844295956601545f54237850e0a3c47240e59ef64412067c5851fa901ee1a7835305a101de7b981cc809b0a541a8835301ca033c7af8225046e01dc150829d009a00f40188a9c809b0d441a984f103ee005c0068f5f044a0d341d98b4116ce134415d8b43168e0d5c18e804d017205ec1f589ef050e2922026c35106a63d7c11284f103ee00345a38a9d002e01340fc807b0d3a1c2c18f43eb86a20d4c7a381c30cce06845ad83d507922d8c5a9859b0a5e116c2c284b6863f0d3405c889902b205ec1a0846f16b50c765a08357153a2a2c27f834f06860d441a9834d063e2b5c4428877111e2264166851d063a0f647ee88a10cf2156c32c43b3899a0d441a984f103ee01347af81f9044a073436f869f07662dcc55243b3899a0d441a98f5f03f2073436e870b0dbe1c8434f835106a613c40fb804d1ebe07e41f5807d0dba1c2c36f872106a20d4c7af822507650fae1a883531ebe089409a83b3959e0d441a98f5f044a0aec55484f103ee006400b800d155e0d5c557834f06a60e04089815906760d0418d846f15462b0c128817b0a62097214ec23706a20d4c7af81f9044a2dc45f58b4b156600bc14e81c886df12b412842a1846e0d441a984f103ee01347af81f9044a0a845a58ab3163e00bc096807d0d361b640e442a186a20d4c7af822503f22dc43c684cd007a106454c8b23039a0a7636f869f053704d438f4077846e0d441a984f103ee005c026800d1ebe07e4112829b00ee0a742118b0a853b0a7409a813115310a76264803d039a1b7c34f807d08462a6203bcb4b15662e9458f84cb005e04b40e686df0d6e1a7c03b80d115da02e40ac840f021a2fcc071913d17710a6e11b835106a613c40fb8017009a00347af81f9044a0a6c5a58ab3174a132c01781cd0dbe1a7c150836f01a20a7457642a189962acc01781cd0dba1c2c5d28017001a2fdc1d980b902b20a845f043b389962acc01781cd0dbe1a7c5d2804d15da03441b7c13500ed0a6e2ca835106a63d7c111829b083a102c6038c2c863f2d040688ad685430d5c312834085370d441a984f103ee0064026800d1ebe07e4111822505350a760bd80b8853713242ca840b05360a7401e81cd0dbe1a7c1508c07157d0b4612e82550a620942150c2c1227a2bec2bb8bac853b301c5ab429b82f6044a11bc35106a613c40fb8017001a3d7c0fc8223044a2dc45a28bcd1556133401e81cd0dbe1a7c11b80b906a20d4c7af8223044a2aac5a2803d03f22dc426681cd0dbe1a7c11b829b02f610445eb429b86a20d4c7af8223044a2aac5a2803d099a13c40fb804d03f22c6457286df039908de5e88b9f15ce01542bb41ef8d3e1c7a067c0e5019e07060e084c1097e2d2a0e0cbfb099a2d7a067c0e5052a2dc414d81c1037607bc5fd8c13007a0a8414e8ac700aa0ecc0e686d70dbe1a7c03e807b176206bc374829516e2304c0728bfb053a2b1c02a82ef06de2a4c1a7834306a20d3406780d11606094c5cc8be9063e08dc18a89991346045c168431f85061e1c8998c22846f2a4c14a8b71034a0d3c1a8866b06a60d3418f8a1106362f1489e89dd046e10dc618868b07d6286a18fc34f06860d3408b82d1087e28ca168c31b063e0b4437e86be87672b1c1078bb085432f6c15081f90426445456342a197b600f45b88c13069e1984335834d039a1b7c34f82a1158e0154368807b1662155c2f782bb178a2fa45d8823301a20d5c58189a304a60eca2abcbdb06a20d342a1c2330f390a861a8835300ba07dc24d84a7224a0a821d9c31b17310a8620b8411188e1dd461d41ef852a03940e0829b0cc219ac0f785cb076617bc26a85a50aae1bb42ab835106a6150c2e6806d0542137411981f08b9b2dc41a88353156e01740fb8597894a154a2abc1f9042a085c88a8aaa87670a540728af6854300f40e686d90d223f1a0f7c29501ca07040dd829b15762b2c1b7803d03de073436b86df0db21a3437a869f0e421a4454a878f084610742058b0f15e23f1c28485cd0ba2165c36a8557054201548a042a185de0a545b8834315220ecc5918b93056e149c5de8be50eda0c6c38082a50542039c16a4af196e20d441a984dd09c207dc5918c0f001a013400c8ba9022601ec068817b15e12c3e2ca8b71161e13846058c07a27a0b02587c595161e3f1a54ac1c103de16541a88353152a017414e81f7094e2e5a54acb71156e174c2a141ef807a0dbc0dd834f06a20d4c0fc821703de07c488a8a952286005c2528aa904a215e45518f710dae1b5429491469597039414a8acb03961b64348829516e203945f586eb89c21baa5cbc2c717ba0b02565c1f9042e445455946ed852a2dc40728beb09c206ec29f835106a6072c36b86df0db21ba434f86910a16142433c8553094a14bc29881f717de2e3c026805d0f0e2acc2ad802f0dda01ea55dc29501ca07045658b7d15752b2e1a8834d03f2085410b9115062e2aaa55dc29501ca2dc455d8beb09c2142c14a80e505362e5c0808aca972f300c5a7864117ee)) (q (ReplayFast.packedGroup 6 0xa9c7eb819d05d91a3e34d868e88bb117422b814f1fa93de623b845c9ee713845c44f4788de18ca4f7c02f13dd3c1e07c81a69d973b2c6928d1b07963472670c6270c463b5a30dc61b0ecd335e6708cd707a63172720c4e9072138b60aa814d07f915f62be829c96fb2df414e4e25824e0baa711c31106d1387601e81cc80ef00f403b4e15a19a1b6a369c4e90da51bc637886d9039938460d68e0f86721e5a6a5c7590e211246332865f0921320e23081b898eb00041c04c4b8606245a623c06503e9081e6238cb3040e322a623c21d040a3902621c8db13720bcc4ce4c3f8432080c63a4be997d2389470c83c91c5930ee03481f2986f31d41038c82985b01946164bd1818e2f4260dc67b0362306a61ac65f0cd217d2618c05d00b60bb2395c3cb0f1d1b9e373872b1f0130b616e81f4984f0f4c1f14c239c1e0f2c70e4c1ba01244441af4c178bae38c2609c68d071d303e0168c7c97a3025c13946019e822f421ddc6010775302e32f86690bd9301e35380b097d32fa470a83cf1c212fa61e583d51c452f9615b817c97bb3ea43c74bdb82920cb25ebc26d0ac52f462b18f170789192e0e1864a95ef19dc57b4bc5897e42c218fc4c7063d0a562bf8294977b44348834ba99a7e440a59fc5bf167d284e1078a128dcb12ec3724b9b8cfa40e25ccc1b320812e4e01a81cc971b00e40e6415d898a05725c5c28f21bd2e16062908296cf05048254b63836641925abc4cd16ad2c660918b18859f00f41674b5f8b7e442a191c33706452d6e0d690688f0f06dc85142f9837e1e1a140c2f90b620a025abc03d07012d4e25f878e968f43a4106821b19052d0e22583c6967f12d42598125004e0e5421a4ac7897e00f45634b358b8e433a598c4eb09da19ba595c2410f292c9e04b809304ed2c8e00e801102f202e258ec063034d2c660f382ea962f43a4588c219043e43b20efc4e303bd2c3e02681ff03f62a923eac1c306f213ec7c947d38fa61f5425b4b0b835a06cc0d8883c8d13030c2ac83e4837306e43444b038b0e16aa57dc67f0bd92bde23485fd21aa438c3d18189213d2bc60d6906a95cf0e1427f83ac95cb1cac36f4ad780723dc2569c03f159f025c05c4acb8b2a0b02563c21503992b0e350872c957f014c87e4abba15e0e0255bc0a704b11c6e01a871a955f029c12e46c783561b1a354c6a907011d2e3a583e295573ffc1d64aa98e660ee2551c4d720192a461478a9095330ba417582ab152b07a425b4a93818a41fa548c67d0ab206cc547c3631517404438a4a1ba0aa18b2509c02b01a227be87d808092c703cc1fc48e18a5e0f0243bc475015a06ac33a8339051e414c84e47958c2a0554197478d86720cdc48047798cee17f482c43d187a24222372c21d17351b4e02b81de8c3f182422b461d8a5e0f122f7c53b078d15f683d81cc8af708746fa40b1811a0f4c0584577841e35f22abc21717090ee6046852307711486270838d80aa0e32264c4e10a150ee61e983b8892f198c32e84918b52190a22dc5c71e0d0d0e046852307a61de41dc42cf806a00bc62c42a1848e0544194429581d60a9414a8f70853f112c7f442958dea1b5a0eec2950dae0734248848d05461b940ee42958dc61bd42ab4265803a0942131c1ad213908ee26681d9807a3dc2074c0e917c2106458e40e981d22bb420c8ad282bb0f2c291854c828701340de834f06a607640eb86d30d161484044825081d317bc23d8143163e00e45dc8a8f009a0afc162829508b62ffc2638f710dae1b7c36e86db0db21ba437a86b70ef61a440748b8f0aee12742568ba50b5607ec2e585e917f6138c15040e98e160bbc071804d06860c6c292815d054a0a7c11d823f0c3e18742bd82cf04c20994131808f0ed21e540c981a901d1116e22d84d5171e0c6c5d280e3009a0d3c1a981fb04c244144c786d7062a1bd44b185aa852b2c7c026834f033606841a98619052a2ffc22d8641171e2fdc0c0831b02c613244a8429580722a3c02684c71ee21b5c36f86dd0db61ba437a869f0e161dec0ae8b8f0aee14845d2854903f6159c5fd839f07560a5456f8ab282bb038c02683430636149411d823f054a0cf419f829f0a920994131808f0af615f433e815d059e3eaa0a1c2bf058a050c20c8b16828700f42668f710db61dec36b86f50dd210640a18b112236116c2bb8b27166a148424e84ad16260f2c2a6912b0c322cc42f485aa82870c6c0a1823b0472125c19dc0090549050e3c6804c81d30c6c385833b036219dc1b187170e1e064c3b380e9011e17f40a14795869e0d34086833912011e361308b128cb31c643ca45ef88f62d2c2f78b4508322c2c15e86588eeb19ec1b146ed8132112c1e145ef95ae1e342f78b43009a0b2c32c86ed08062d5a380c49d095a16aa376cb8d0b0a03cc1fe8b6302f6112c5a983cb168e1b561a78351069a1a764af8a170666284a2f7c5ef1685196620b8b668bdf116c59f804d05960d3c1a8834d168e2d0418d83571421174617782c08aaf077424a82a288f744f423d8b4b16ae155c5b382bb20cd155e23d913d17162d2a283c34f06a60d344f7833513c911ee89e847b099a132c5f98c030576101c58f447b88f6155c20c913d0a0d166e19b8a108aaf11ec58f913d080e2fca23dc04d05762f74256849f056e155c5768bcd008a07f40e586d70dd2) (ReplayFast.packedGroup 6 0x2e4a224c3b10ab219d42a384690bfa15ac3c4870d0e9211248e7c18d07c5250619a8940a39b250c4de83371345262e19a898a9d1b39e468983cd1d19437614390dc9fc7091c7f14bd78a6a2f5a717c4cd1c5d38ee0bd8e3aa2e706bc8b94f798c123de28e5c683213942c62e090b0a08f15748234b93898e2e4a5edc60f17b538962e38e24987713ec61d51718a663e425afc12116bd1d2e242874a9a6f45c469b51c59cc2395c1ec8d06a36346c48e591c51495472e17f8303121d472673184171cad471e2eb85db1d41471617e89249f733ee420b84191b0145b68b68944a387292451b833312f945b64d2833313613fe641683e9106537268b68d3e8f631ec47fc8419080637228e0c40f1a6124f64c7893d066626428dfcf37081a374a8dec1ad1bb93fae7f588ca993f0ccc4844c37986e327a6eecddd231d46ee1538ff0a373466c4dc4bd789ea2f5a8dbcc931cbe082c719499b91ae26c4179899aa36b328410b8df2a36713cc2b14f63a03637763c5918c991f3d8c30e4c379bba323c61b4e298f623fe42018e28a363235c4e18301136146be6c28d930816362a644c2131911414611d905116ad46b6163918b058146ae16382d9058946a601780791ef63dc2717c4c5097e38ba8d3c4c1098e133478d51a589ea07ca8d1c4e3234308045c444918aa212428ced19d08461034768519d9d8e103c75f4cdd99ba31a4636840b18e533768ce8423081a33728ceccd1081e33227dcce7d083635ca71dc04522b9327e71d8c9f233a31da71dce3b1f72375a71dc21703fe38ea8cfcc9f042a31da6bdc12f1af5467610b82011911466e4d58333129528661998a18a333169457d48f985ea23e28cbc65f0cd2440a79ccf391e3e10147884f398806105c79c4e41838e39025bcc05500a638da2c8c59116f1465601c8c68a327131c0e6501d868e4442545c67d1516407250cc13b04c5258617d8a18903320644b051918cda22fe07b83f890330c0445f4803900620628c7c67d06c501de2668076a2d30bd418088f6900745a41808802a31b19f42b7518b81e2044a850c1a9214146263648166a1231e2c80d4a998612438c54c4a958612438c0938e2521222a528b8c37906ee0eb28b6c241055e3fc2223c5fd027a11b4223496192c20bcc4654a418482095a50acb6714bd26362b0898d0b4245b24c6c6650cbe190c24885a11a7d16d612085b49217242c1798a14903320643ed4969931a0cd419c8968931b26341998a409a6724ec1798a2c93ef14cc1e047a9a2e20a3c4fb40fb9a6603ec3d483db07ae3c2a766cbe51d99461e23c900ea30b1cfc1f05183887a296a8c0c1c504a94086239902090b3216442d8337111d45fe2a391089e9b3d3482e517d832e122a8bdcfbf22f308dc21f8f3e93bb1684162487393ba21ca8bbc479205545d601f80b8948f291c5264859866a0ce442c5173836206a442d517193ee0a0c5065147a28e45be295855293e327c4452516d8a563f6e2a884b693bb27741478fda9c833c1c0134b7981fa0ff24eec9dd14392b3e567825693ef299414389f69113015c7204873910a21cc444488b91162de418082fb1109222e451885305e6222a4eec28713b93f6e14189de90e70a144394a0593f60a0c52449f191020a1445b487b93e23f6c43d49f193e20a1c1418a5693e327c41478a049fb7227414288ae9e7f45b479f8a630506282a79fcf3f1fb545b68b688b4846f45bc11b8847050a21028b7c91710a20a0c476516d9e7e228a00fc013003e02e259dc00d167545ae087817ca0d7121483548bf91860bd445f48f392020bd4479516990060bd43e1481990320bcc4025167854e0a825f2c14917ca0cb28b2c4d50aa5458e2d082ab05813c1e33680f581ea3c1a8b0c67b06bd457e19a8964a2bb03cc089515b879a36ba34ac31b0d2945664b5854712e93dfe0178f7e951b23ec17a8916945728ac5465157898e1b428aac54714952c6658c90e6a2a714d412851478936451a8a8ca6512e20cdc51850e5a15e43928a7c1c504b1453626389eea29714d412c4d379a6e13cc1d65147893a158a8a1c5330789450604a8093034d44fe006800f019544f67f081f6a26f0a5c0c35133854e3f5c0ce82e8a25f00740894f4d9e9a4422523c46d148d2f6e1578bda90071f1c17d8802a25b157c2b0866906fa1d9469f81c305d944ae1898368a23b1d2438b511b87de164a88ac4a7095a158a888c48516ce180c3b5510b85d20b9c09181f2a20f06541b551038b4a17c287dc14921db0a9c19650e38386071c17350df8cca197c321476b8eb21daa275c4eb0a3d433e2398323066e04ec8604f7d805e3df42ab50cd855e0cb26e3cdc7080636ba858c30903c242c2861c045022542c615582e6a15f0df41bc842ea147049c1768f6b0ecb071c1be8591096d0c3618690c303c21d9284fc51d0be942761888366a1230aac174508988fa1912841cd571ab20f2c6af4b47968e0864874507f866a17fc2cc862c992307ec1078c90a0d70ec43a55011886a40442174c8f842207ec6474ddd843a08141078ddc9e8f19cc2cc8f46a0d30c2482c506785de08ca832c01d0032032a82cc2a71edd414e09382eca097083c6ae504183c208aa373c6e70da540e615382c494570c041798a2aa02304841fe4fdd83c23ea6184822a9f4f385c1078ccc9f0f)))) (q (q (q (ReplayFast.packedGroup 6 0x12962898519096d128e2c8911905810fae0ee914e86e713342608ec28677100c20b8d46815f00d47b886a5015d0c7e26781df0aa50c7617f8c4a863724dc17e8a62853310e491e426187622bda11cc23914e210ec49242398872247a0efc4a5093a147a0eec4b10946154a0edc4af0942154a0e0cf6b1e9d05962de82e8828f0aa41724143828e095c5a58ba502862bb40b280d1156607740ed8353069e2f7c5f7814717fe0f4c291804d1726070436b85670dc62fec369924c82cb05940eecba5009a07ec5a541db86a60d3c5ef8bef028e2ffc0a18aed07a62e940268351069a076c13e81d5142d076e1a9834f17be2fbc0a38bff02862bb41e98523174a05941438b4b0383131c18e8b9282cb050c5768353069e2f7c5f7814717fe2d2c5c98035180e1b7a0a1c14717fe0d4c1a78bdf17de148c1b98ba5009a029c23d8be1169603a45dc81fb098e072c36b86e10dea05940e083cf17ee05ec5698ab3005e38ec5f9857f028507065d2804d03f6051c5ff84c703961b6c3bd834f069a0c7c2a682850c32189c5fb817b22b206f619b8a2e82cb2e940268b4b03f62f840a38bff098e072c36d877b06a60d3c5ef8bef0a460594283854c82cb2e940268b4b03f62f84053814717fe131c0e586d70dc61b4c5f580e906a60d3c5ef8bef03a60d341e78bf702f624f4569839f0459051e5f08ba5069e0d4c0ed82610a62094c1288aed02ca2d2c01a804d03f6072436b86df0db21a9c34881dd1772051c0de8159225d050e0758143242d06f65a5803506a60d3c1308bdf17de023402681fb015e03441438ab307562fec0e084e30a11051e1a9834f04c22f7c5f7808d06e601340de819b06a20d3458f814702be038c057868b0506075c4ae41dd869e0d4489d82b9056e2fcc1f58c0282cb0d3c1a98ba503b609842988251003a094c576835123c22e940268b4b03f600d45f08bcd03921b7c3538357069e0d4c1308bdf17de02341a8834d03be02bc0b28bf703ba2ee4165859b009a0d441a6829705962dac51041df97c22f345d28357009a0d441a6828703ba2ee41658a1c83bb0d3c1a8913b05762fcc2028c0283b72e940268b4b03f62f840e9834f06a60d3411c8b8f17be14c41298bef04a22bb41b9808d03ba076c5e68357132208a41d5822a83bb00d402681fb069e066c1a9834d163e051c0af81c912a6254418d828f12ad076e5768035174a01340fd82b71772077c0e481dd0dae001c37181da83bf2bb401a8ba5009a07ec0e486d70dc61bd414c81df057a15e46014299809a07ec01a81c90dae1b8c3698beb0532474c1d08ab286371b6c37986df0d4e0a4419980ae83bf2bb45d2804d069e0d4c4c782a5000e077c5fd82271566034443a4239974a01345a581fb069e0d441a9823504aa029c23d80e917720c6c4ed82cb179a0af460184cb0af2072c36b86e90dea0cec11c524d87462faa130c04d04c22e3a6e3cdc70832101c788524b9fb6190a924c5250a99491e213912681ff053c07f507d8982085c83e5245829606dc23c8180a48711943d5524181821b3a91fc5bb085d48c61a985610cdd054e0a99230a06340c431650559ede16447b54361a0aa0d8291ec43f12610c1e1838368923f10fc48f523982aa41141fd9238a477055491cc615065942fe19c90be8cb319642ee44b5894612d42d550bf88e642fc810523789a216aa90fc37b09aa487a91aca81087e24b2919c41b166548c60a78026a45f105c209840517f2112c5fa5057a0ae0d7a916d09b06bd41160aa90448c1b183430884b68027004c0118112a25f003c89745bf89da16fc25b522b808e026405c4003890a1204001522988262fe2913c389157148962ab8b5ca447155c5ac47558dc21d52910c41b1535487e29784b68a53155c5a64091890a12040488529077948763428f68876f006408940038e521a34399871d076e000c1c05219890a120490c521b890a120429183b4871312142418388a43302341db423f81e6009a09fc0550715023e374808f047e04fc34552178afe0a8a90ac68306cd484e37085568a93188c26185488abb03142ae521186a216f433745ef814617ba907cf4303ed48362e18434a18304ec860905c9b9b37346d783c91b7d482e06481f4a4133d0437883c4a40f16342c4866ea40b16fc337858d086d480e30e8f410de3031c13b42938de20a4a900c4f103e9160e0d481ab109116062c185810cdd47fe2fe84650c5147f608781111ff53fce0628ff2a3f716e42db84b69fb7153c7ed51f98a3a0c5411941b58d0e0c4c0da456f8ab215ba80bc1b3202d47de0d980c30cfa15647ef4f698b7617b2058c0b11ed20ee28fac1b300ea0a2480bd01701b947ce147918ea3e3144428b8f9295f715640618fde932b167457d43f58b7610d2040c3f508bd01fe040800100fd218e431899510da0a0c4dc51ef9d3a104473e51ed89ee19ba431d1ed051e0a1443151ed93220a1c43351eb8d0a122a8f4d10d004e3fec02e8278a3cf26ec437828f13a9475e0d983608abb157484091d704d1479680b80da8d6b00e40e686b50219478e2c283f6a37f46fc78e51e1858e0afc2c382b4a3bf3a4c73c840d1af9477629b83c0a3b72f2412b51d98cb6198c2f651d78e921bba81bc67d206e0d728eac4cf094a14b42f5851ea3a706ec0ff80530d271a4c0e451d1841e) (ReplayFast.packedGroup 6 0xa3c08c454b8ab2030c2a580db10621aac30f874310560ec4814445b879a3bc21b6c36d08b61fac3f3901510621ffc57a8119066a2024418837b104206dc803881d105a076c15d85471d592bd6418837706fa20b40ed881d106b151c79c47ff8ffe2086936882b103a0ec441147ff86ee0dec1be8eed08063b7a3f5c36d08b610ec3f590150f7d1fae1bb837b06fa20d43f5926d106e20841f481db10520ec47828d3d07b21ffa41ac43b17ba10ec40587be904f19dc314480ba4da076c40587d706ee0df41d8882507d2151c6a283cd1e21202e1bb837b06fa1ffc2a38ff91a7a0f6478247ff86f20dec1be8f29084e3c8222dc45b08720db41bb837b06fa1ffc418861f103a20ac3dc8d2f10451ffe40e87b9163e20b222dc36d08b620bc3ff882702311ffe1bb837d0ffe202c7708ea51b2a101415d8ee8904f0ce441885a5103a2bd405687b888b7116c08c833902b2009400a8113106a209a57ac37706fa0cec69884051a7120d61bb837d08761ec42d287dc904f10ec3ed445b88b6202e1be87ff0806105c7538d9b05763bd23ffc37706fa101c20c8ee08fd33c142138efe88b70ddc1bc837d1dc2109c76e436d86f20df422d90af086249bc2d6865d022a065c1b687c305a61bec3878e1d0ffe1fa408c8e1115ea20ea3ffd26f06f20df4218837b215e209c0ce866308be20d42d681150f860b4c37f87490e1a118440f8b8516ce1ffc2da880a9c3b42bc2d6837906fa116c937865d0862065c1b681150f860b4c37f870d06f60674331845f08c212cc2508af51a8216ac23f843f0fae1f743e88b670b320ec476687c49a8310fc5eec0250036008400a859a900b0ec47b247c386f20df4937845b0f8610fc4024b1f90ee04621b6c2ef06d92bd61bc837d08620dec857819d0cc6117c08a845b004a006c01080150f761f5c3e187d1069240543ec87bf0b361ecc2ac813d076206ac061874a8f770de41be843106f642bc0ce866308be49bc0128015087e20d4413901502261fa440f87bb021202b41d88cee82d706b409e816a903717f433b862c902f16f487c4815899a3872409c5bd05cd20460a483289007120c240837486db0db440146878d0e0d9a407c2a705ce0b943318b1e8e571314395480797ba01f23f0c6630cb617c23e3c67f22051ede33186428c3f11dc30f47718cf2030c2ac828d0a0a3f7a08ccfbf0231187e1bd837d0c3d1a0e34191071fad115e814908f0ee1046640787b71022205c010801506f60df493a8807202a1f8405c8119102a182423b845682331edc056855901860de41bd837d076204f457a874b0f8e045408c84311025201e4078811102e0ddc1bd881b03b619d42a3880724da49e440a83b11e15201e40787b7004200541bd837d0fc202e423a80ad2066350440383b124e549e640b85470cea1edc40880c324da20542fe83b108d240a43a2877f082e18a2936c47924d949de35880d89a5f0ec40568d3d080634ba93ac1af0f8d49ce8228814a4e306740cb8180a4df16ec857526d82961162383c2a702c9061e3838186a4d705140878180a4d30c0c17f891aa0b30c2c82c5259a4b2270231fc63f0c7219ba7a6c3371e99499e2d385f2a4cb0a9c1765109866a4422931c6850be949862268616a4bf14ac296866ea4bb1614162525b84fe0daa2cbc49b0b2d49668a7828f10d1428e2e390a29c5f38bc146828b108d495e4dd89ad066a276292ac5a1169d22de45b828914c9494e69f84b70a6209da8d3d1a711b5454633f85f49317169c26d4967a2a2262c4b38339147d262e199898aa43f450c90f525185160a24454514f9132453c4d8524f821e0b12926c87b1e7e10f411b523d8332197c13b521f9e8209d2541c43b1505479e1228256a34f214414489169c5f20fc46a828f11b538662c283fc8b47469c7178e190976385a2cec59d0b4612da45ad1e7116a0a3414588a2916b22d41448a629b47487c6ca84171b45487e20c841b1dd1485e0908432a3bb199413a51af9d7e1014763519d9b62104c6d5517f8832105c6ea4a05940a22a28acc4f70b760e5a866cdad16e7106c78e4799895a2dca13ec79904fa43328a7c28d149109fe0cc827884fb09fc13e88a0a19b21f414489f296072c0c15f50c586f20e4c090843307e612da829cdff0ba6380a81ec585243d3ffe08780b89f1f02d48974f7784ba3d6e04b82569b9319048b24c898d0a312e2dd85f4980f16ec2194c039eee2d5a5ffc5c720a52dce12288d088a7014c5b940a188a602841e141c183823ffa5b9c20916e5027604e83c288a311448ee4bfb83ea3d7c030827697ef174c83e41ef83de1b7a5f9c58517df112c1fe4beb85e60a146ee4be197c221c414789bc97c30a2c14688a4979b2db40be4bb9899e154a5d2c44b22312e3e2c582b496d7214c49b828f16d5152e33a854a96d73efc48c4b4b893e154a248c28f1ec508fe2488dc8831728ac49b40df808208fa06cc0d90316037a366c349022e1b3254ec04d153a08145a04b1f833a0cb257bc0c320792bb60d9828f1567030c862868894e30f2c7ad4a1d8a7e0f7a4c8c60f2199263e33a917e92af3e545c2495383fa07fc6494951991238ca49ec6650cbe2cc47c7491f8b7a17d23e7c44d07ed1a9e6c8840d1d891a968ce91ae8b371f3c3e580268a9b03ac90b45078982072a258c52f078d)) (q (ReplayFast.packedGroup 6 0x2bd633a854721a52b7e2dd85f088db17f4236835c953b151c6ee45d988da176254cc06716392a5628b8511096d2a3e0568f8c9437055430a90ec932b3bbc1e78ef6931b16f43e3449792a6092424b84b692af02dc05a81248d2738b47eb45d9827a3f3c6a58e108ad31824321411988d2156408c450f83761a4a286c4f1038613442f28f670b0214e425b448d8a1e12342864133805a2b7a069c5690bb2143a03fc0d3026601fa279c4f323d9005600a92528b3b00542ce4953802a3f6a4a8c015219524f600a898c8f3300543cc40df802a037a252c0150949234600a924a8c1b005430645bf802a16fa0a9c01502a5218e00a91e8907700548f84839802a47ea41bc01523f920d600a9048906700547204831802a2a62417c015152920b600a8b18905700545de4829802a2ea2412c01521cd208e00a8d3e90430054853481f802a2342325c0150c95207600a8f9c903300547c94811802a3d4a092c0150249009e00a8026896f005425b480b88d215642a386750bfa04643d186288de33d041e189f70de120265ff83168feb19d43fa435b83660d6a2e8c6770ba1187e209861e900b11a440248078cee4422222c55b088920060fd89528fff19b449e47fd851e47da3fdc06d162d1c1e18587068f9f16343e7475f961e2a720a7c0350ebd051e0d991f2823f047c0a34081829e02023fcc5b713291fde00a825f02ce3fea3fac28720dd1fce1aa88188fe306a481047eb842e3df23f4c67720fd05160a2916a8fcf0bcc60d4209895e375c6f1820918ed193e0d986ab0d5e3e6438a87a70c9e0d6e1418362803f007c80a835a8fbf1a0483947dd832e0bb23edcf9b04d11f6601791d28faf030c80b47d185fe14142cd47c1834609ea3dac65b201d1b0e2ff8469076240ba00dc1b30035174619a91d687d70bf48fa416782ce44341f5801e88af0ec422b43eb8cbe403c23e835b83ba071412b43318d861c441ad41678662059c80a87de82cf0cc432687f307d61f5c3fa87fb0cfa071c0d6813b06660b14160810105de0d7c38b86c902cd12d63048644866320043eb87f5096a1f7c19c81ad07d6071c2e88e0f0e2e1b2416281010f6a1fcc19887f908da05aa3dac7d70fea0ce40d6813b02cf059c05391808ba31f5c3fa81c703860bbc3e0830105e61f443fe44b587d6071c2e888010fba1fcc2ff87d70fea0cd43fd867d0fb21f040d887970e221dfc317846f0fed0fae3eb87f50fb620041f58339066a1f7c3ee87f287d71fec3ed88010b2a1f5c3fa867d07d61f7c3ee87f30fb217fc31587a50e3212d43cb81b30f6912d63eb87f5038e070c17787c1096a0bcc3e8c8130fe10fae3fd87db100216543eb87f50cfa06b43e887f9027a11b42fe83ea8fa31f5c3fa81ad0ff61f6c40085950cfa0cc43f9813b0bfe1f441f5d031014e0faa3eec1c7038a20423edc5a50ffa10fc3e047d78fae1f7c3e081b5087e1ff23ecc5470fed1f5e0ac801e8fa706bc03a81368fa311d43fb433182aa0cc2326c1c7038a3fc2319c6330806101c6c246339b16106475f46318c661934318423f802a08fa3e2c3111f911f0e2ac859a8f7705ec3b5c099207d1a3e2038dec86bb19dc50d835c8c3f105c2028f0c8803104c20884011e250cc60e381c50c2a0cc200fc01f230109f613e88628bf7343c73983d91d1d16be8a7925124b1166e33e8a8e8a9738bc8d344b38ab6255c8c644918ab61242257c95312a10fb61f6904f0f4d12a6332864489431a1484f449183a609a222cc031100d0fa62fd85f909310df675e8d2086f73a6c5388e8a83b70d1c33c81da86f31a3c03e43778b5e1dac3d5436d860206c48f941db8ab244420cac2a7057d04663a4870d0762473c813401586f20df408c8015215e10c432e917c804b31446d584071e19006e2ac8490802b046425984a1095e12a400d87d3002a43dc21f882e802b006c3f384af0952128425987d3023200941bb801506fa044c0848c511b5600862008da880370464012801503b60db408986850916065422c843b004a006c01080150fae1f441bd859a83b7076c1b6c43b08721f6a0edd0f702331f0c3dd811906da008400a80b902f649b480a81db06ee0df46e3861f06f620dc2a3883286f70dec1be83e90762152c20c8db88f871eec08c843b17b91eee1b684b309420ddc1be926f0f7605ec80a85ab0f611efe72b8e59079639823ddc36d0042005405c47b9a35e105c2018ed08f67105c73a44458cfa0a142b8436d888a0db230fc8290a8e20922a5c37706f20dec1be87e8852b130414a44458876009400d8021002a0dec1be87b30b361f4422290150c3e1efc3eb80ad07d20ec469e44458036005401280210b361f64212837706fa1f740ed880b0a8e044c6e3436d823249bc1b68d41103d0db608c926f096612841bb837d06da11140ed854b0fb21f742a385ab1e71152e93781db096612841bb837d087e16ac41d88351071111680a854b0f7d0db608c836d052e0564222854b86f20df4218819d06f642bc331845f0f7611fa222c379215e0dec1be8431033a198c22f87c3069216b493784610fb61f5c3e887d90cf21564888832d0f89046608c87e7202a20c4936882b0bfa2074230837706f60df441681db0a8e19d479c859523fe1e8c3868821088a100c7854119905a1ee440e8823023206ac056854a8233) (ReplayFast.packedGroup 6 0x80c4cd43139f0646041898f83075617ca8b5d16b23dd453e1598fe510c609f2189d14f1f060c4c2d750e98cfe43a28c6c1c501fa44ec1238026a29f3e0c8a791818b4a446a8a7c3ab1f06302c1d083a71fca0acc8a782550a62460402082b7010e218c02d825107ea0c6491d83f9052a414420b8df4a3030e9c7dc517d84aa14c45dc516b882e104c73b4e398d1e35426b1cd63080e38e28b4c4e304022ef45c4803519cd17862f385e09cc7471c72f85d31cc5456e6fa90511cf9456641182789f073efc7c150d98602275275fd0d910550a566858de7006a0a52729cde520a239925f2c317056601047298fe7010e198c33481b717ca3afc168514f9cf241446f8510d83da12da7c1c3a7221a46c42d78f82a2374594888c53104a9443618b83a1166a08e2884c4ad1695440e42488ab087a229a7f2c0111fc93a4651c91c30a0a45b2729cfed22050a566f38e53052a39d272cce7d1d220f3468b4d079cb2341c1e68e56a20f0a9c1955103856601040438835056e30c260dc19702f92fae10b8c1a802b007c00a4b4583622faa0eac28303a908fe326823e8c9f0a0c3274951a21a254249ec01f12791e6624e8798905f171c4174829803e20a240fc01f103d07f60fe8b4482a3031c0a843c7889612741e3801d093e0ff2873c0850106438e00f80269fc3074c7f050bf8cee42fa259c28509652fae2ad8bea811f06fc0474f2f8cf23cba1f6c28307d9430619b90c09f0b14ac8ea4825a1c6209258ec17902e62c7223dc0a7058e0b040ba816f08f62c727c1d0e71bc50c0e18188a28567003c7c2414d829a0aca6e7c4111b9d3ce679c919c8ecb44ec12487649b9f105c6e742039f06080a83fcc3120fd43b618581649c7f38fc63d821d1c1143161808942a0af005c0f94835a1c620d2812c30105ea23fa159c01f05660cba101c90f05e223da0fec04d03fa080c5a04b45968a0132778c00f05a126be65483d91969081e10391b6928326bc4a042f785ee246a4d0c9a111bd26be8e68339066626ba4a0c94f1282250a196c67720ad0ace12482b3065933662568539204a19ba62fc125086528565258a33142a294a62dccd918b60f2c62f4cd987b20f3466c4dd9813e0942011c0232189322e89d82c49003083c71544af9de219ba102c20d1bc631e41028dd8841b12bc400820f041a322a874c8391fbe18d43374b45973e07ec5a250e7a0a2395a86ac1ad06c5432e3328646a15f043c853c111004d427e63d90511971087e84f821f1c12084c660421f842a087c63d509f9d6a37dc10b8ca6a11f00445c741f183a607c47f0c04d1fc14216162905f87f61ec22f0c5e120bd41fe1a88811004e069c07c82ec8103009c30e8080a0e7007430e506f858a401c15a42f7937a0bdc510505fa4be2c62720cfaf1c81286633d8a1896232c44874504fa40a483425b4d478b86351a826cd0d079a39fa824c811062d40ce24d84a70b5540c618182fd12e540be6f28e6b042e3252813c1270b8e4992812c4ed0b9123363c688cc977b138c5de458f8b1e0b02810c5bb02513f0601d8d509af735ec64e4e0f9f822f048b4890e9783383c5e04ffb826204d46314f6183463d8413c4b3f967e43145af460f8c26183c54a4dcf9e72373a2f8c6690cbe17c27fcc4ef24193fc633581a508693f7e41c85ec9fb716e40fb4fcfa40e3f527cecfe1241d3e6e116823306122dba7c9cf290cdd3e361a9827504ee01847a94f7d80c207d275fc0171d7d3dee1088b889ecb3d3c1d64f5584d60bb24d0c2f313413d4e7f081f49d7f003475f4ef1a10a170c25b4ec79de2299a6a3c39309f91f9e455884911321f9c4434cf18c1a446a211c40d0846351a676cced19ee102c6784e0f9c1e3b1a67ad15b1b7d33be6768cf5079633ba763c2fb142d10867a9841f08423b1a7a9cec108463b5a20ec41d1b193ce620c841b082a3c62794c5c50b8212da790c67f04be059c2f092310b3914de29b866e9e2717842f3866e9e2314c425b4f0d8d0a45642f64f0b8136032a2ebcf0b0bb6175c77e49e193c20bcc4774f0b9d72174c75a4eff89fa206277aced10cc64542778ca2105f6246a777c01f033e066441b817c9ddb10646334edf83a601342c582e324be12da5b7cb6f07593b462d28ecd8cfe190a75fc01910c53ab60cf819903013a9e0bc8173034d3a961118fee9d1716042c582c49c8304a40d342b3856612da71fc211041e3302717c2af058115f601e84cd042215f23bbc777053938b61848b6e951b0ab40134a2b81e2009a0c5ca2b151a062a514ca5305e628a270ec125086124c63c689309c1f0bcc1808a2483ab0bc40ea864e9baf1e542c8424da1aa40947e74151849a054482f4db99a8a083c1088ce29b531a04826427b8fee09ea25ec4bd1ea9362e0b781a69a8b37d47508217194520b6184882c9a8309b48a94d3f9a7e04d40978d529a7f31e40988c6096230bbc5888b47233d34be0d68333245a3fda687c8390be1335e36c8691053931de24f851e983700bc5c44abf805e07fc55f405380a6155a5eec3d900ed014e7bd802f00a607fc03e4bbd807246823bbd2130eed2ea61a786810c1613ca460c2150426335a3c6c78d11820cd44614b859046254258fc83b23312c7601f90a49633169c2cf84b6962f14ac58b8e3f0c822ee258bcaa3082e38d2587c3db1cf5))) (q (q (ReplayFast.packedGroup 6 0x104c78e510b9dc634c479e84171e291e2e3c5918e9e6b10442098ee89e3319748834ef983a63d3c02684350cba407a30fc61f1e32100c79a4ee39df2105c771456d8a0a15b27c4c5051f110ede00683b6a20f198c33484ae86970d2c92050e9815a03623c5c78b0ad943261fc8fcf08ee451a713c3cd1c4d3e167c28bb89feb198c334866b095d375e6eb913a912b164492e83fc90c32254199886091970bfc4654d3d8c26441a69cc40d07960f6469e440ba37e3fd46e2840b1b5933b6306845e884733b421191c11a7134a665c80d11a51429640c86429cbf050c03b8b409b270bec50843038606397a670ca4d144e0bcc4934b4b99c23b6c3128ed48b1f163c58e447b869a11ea051c0a3169510860bd903e883b10846c2841d1b2534964d78c5492bb1fcc4ae88c305f625ca690cd2107ae0f6476a4d219a4a0f5469046a78d4e3b3a546cfe3151a0caa83fcfe312813fee15a913b242d3fe605b80b510693ac68a080b89d1f13bc2768ff9202210bc7e88197089a122a70ad20707ed37de2c09236860737dc17e83029bef211c17f8852978f2b3c12e4b1d85822f1c1634969821e192a486c2e3057d233670a81cc8f1b3ac403b8df686df1e34466891b0666243217bc96916390bc617b82f106dd134e2698382987f0f24747420d838a14e458c4209a40208161048205041a30fa7e2cb31096d397e41f886f0602219a719cffb1f89014e7198c931bc63f140298e5e97f713c45fd42e79e520b9a82fd10b1ebd3f96018803b18c93e56268851e9e732a5429cc5350a723d9a27ccb3509f13cde76886630f8d3b8607a82b49d3701d40d787709b9f15bc7ca8688988f06c48c744f99e9e311c1fa44319ed63d3c217843109f2311a698c94112ce3b842828b1d963a28cc19b8a6698a3101c78283d31a61185e92a8e9a804b16948ec8ed08043314401284150041179e2f385810c2d28ee6e78f38930328ec5268333130124c652c8969087210fc4984ee19282259c28289689d7b28dc524833514f13a6e26a88230b56153c1594baf898208042718bae9d1b3a3479b84071ba53a36202841b1b8905de020817702e2429252cca59087210ec48c4a5994b210fc48948d9887e2362702c5ed240e2a5230bc6171e2512c62a784b09a8f3ba420b84051dc1306e20c84031b352ef66aa84191c092c764b4897293bb0aac4ee42b38c7618d47c94295833a306a02ec3ab00b9017e0268b1317622ef45a0405d852a00fc7f2805d0566449458e805f02250ace159805d052a00fc05c8b1d00be19ac33082bd0bd92c7614a803f074e0acc05c805d014e03a458e90f680bb0e9c02e4d1d81ea009a67acd47103101767df805d052a00fc0438b3b02f6017c330900e88f70d443ce8b9e80bf00fc0b781752149017602f8cf5052a00fc0438b3b052a029c074805d1fca2c7423d82bf0b0e0ad45f2c1b72191017614a803f010e017402d8be505d533d602f8cf50f3a44fa67ac05f052a00fc043805d00b60d44175865d19e9346e0d987f499eb0a5401f808716760a5458e900e80bf0a5401f808700be06dc59d405f852a00fc0438b3b052a00fc0438059062e0d4402f8b3500ba0acc00f8b1d0916197483f82b920bd247e342891e86fb3af41be8d1b07923472677ccef0a6f33d41e983d91b4d0f0629b83c097df12b41e04b43968612b45f74d119cb2174c7464d0b887a29da587cd111a162c3c73b4d119a220f541eb8d149a233a6c1ec8d108bf708d45c543ff87fe17ea27ac4f521d1453e20c84031af12aee25f9123006e2aea89fce57083235ba886d1150b0114de2998536a10f0fc46034c2da46230b44cf505ba4223d4a3fcc7f9104643a2827c6bb0fa541361a885bd24bd0a561d38294a03f407c8274d1b9d7a346a7f8c65320b50c4e33f8644852b0a541b483129fa33fc42574f9386a23e4a178c2fd05e223fa189c31304b9343e7a0825486270eac14a8313230217ca189c3131a0f22d430ec43f0a950c4e189829507560e8468382b30c39341e6838e8d0bb6343c10a84c103961b64348850b09c23e0e8268e709a1f33e46f383cd1bd531de2d28c318cfe343a5f2c669229d2d2e90f8c7690c72b947c043ff87fe421c68a42959f7e0974431804117ca460414a83ab1816453a4d0c7f912a5218e5f29181052a0c2c1d58fe5169609f2258c55121d10ffe1e589a0852b09741d083ab1fca0acc5f283132302218c6188041056e021c02d83f51f0609541688531063248ec2a984b1093e3a3472c83ff082e0a527c1c041010e016402d91d90cfe46643228fd11fcd30c65f282b31fca0eac431918106160b1412a83270c3a172c7c1831307a23f9434284890bda42942dd913f1c81218e8c08c0b0616218c0208b4b86a6302c16282550a6209045c782b50cfe2d2a5f2cbe507420c5c618910d04b930c602082b71861443659a827d003e0d4412a8245210a135488d863b0c6a24f47c94be584ba0acc1898be50c3a0f447dc8641223526861e98d0a86df268417b4327864e0dbc15a50d9848a4432412c5bd104926964d289b1066a271218ec439125d0c6e18d88db21b226e218dc31d06353dee2708f7a9f0701345d89169168131de2f7923b17bd30c6618827c86270c4c12e4c319fca0acc04388630cd230c2253c4a718ed266e0cf827691a7234c19a88de8407) (ReplayFast.packedGroup 6 0x427a0a6cfbf0046145400f89530b42133c40c86810c8a11dc28e854f029a19b41a7839f1fa2258a0a6c02304aa145400f89530b42133c40c86810c8a11dc2f783090a3a088c0fc854f09fe0bbc1cf814d084a16fc5af84af085e158c44a815703b6321c21f88ab147233f20edc10104be11840ed8b170dce3e0a0edc25f03b6108c20b8e430dce3b720edc86106b2076c5b58a3312e6287c5298a1522e604ec24280c30d9a1d820edc43f12222454464890103b623d21acc359051e232421f8a3d1a5e2622430c861108e10fc451486190c210fc41e83331089053601182550a2a007c4a985a1099e2064340864508ee17bc28e896302ae05348648239249a07724b1c2550bde08e48428a5912c632060ee827f1a0e0a3c4648a83887e2a0a464cc811191341e430843f1a0310e44264b3f8b7e2cfa67ac0a7218603a2678c4171769337642b894b1522251a64fc3531f0931f67b082ed056e0aa402589508f5f1ebc63e4c9199223402158c5a10562493a643c91d1092243c54889229903327c48b40239f7e008a2bdcdb91c6215ec6434c3b9eca30da616c81f16be1fde3fb827297bf08741088c8088bf007c13a825308bd2dc61fb87b08fab33d425745e18c7e3bfa205c94d015a21ba0f5c27d1c4e27042ad899283bb0cec72c84051ce905c67d28278819308741088c7c815f2a24533828f1171008e057802303ba032405382bd01d21782064c40b015f07ac057822d019209f4011859702e23ee422dc17b22d505c661b822d16760fcc4a083ad072e409c7868316819307ac0578253004607745e8827304ea067c0d180c90cca0cbc3348c37045a302c18b82ed056e0aa401380b71282368a057c7d5015e09f401191090b2e07ac12a853108b606dc3c3814503e60ff474b8171075a2dc400b807b15312dc61d68487072e3da48cc445b84aa30dc13e845b04fa45ac7dc847f0ff30adc91d445b97be250422d40af804644243ea81eb03ba1e642a984b904aa090c7a082410ff206dc3c3814507fa2dc40ac80af1d2d2dc615b811112a219a4605831720920bb23fccc3712821fe422dc45b1ca51fe61d6854b1b4610fc8a288b48fab07ac116445b9a1239941e68e668847116c774440b8046446a1f9ce65082e39ba0f5c1eb084507ce0c18fcb1bb107ae0f581d3009a008c0ee85e083d70fcc8d083f3062e46ac0f9802303d609545b889691a6107ae1f9831703d607cc011840a83e70fcc8d083f300460c5c16f82dd03d646ac5558487091210c40f9910908f23fa21f9c1d3009a008c0ee85e107e6008c884831503c21f5416287f904aa2dc415a80f915b606dc0c04b71a0c6425424547f984a609040c28ee28fab0fcc18a81e30046102c12a896909e9102e129824104da102c77143f38046074c02681dd0bc21224011910903c2078c0ee83f308be094c4b4899e88bf095483781450486429a1f9c4871556008c1d6831503c244240e9847f16561f54901847f1656442422f86630a5a16347fd8433058a048486183f28fab19a41368ffb04aa0b1427acadb2185117e595804d0cde480c215845f033e09dc12983f3a30209fc67e87e684ff0cec6a3423f9e823c5a0abc23f20d9008e00f83ad0046153c2a8815704fe46cc1f985a509530acc18b43f3875a153c13f868104fa007c2a88fdf062e0d44794919d22d509fe00f854f0aa20d4c3fc83170c2e15442a78681003e40541f9848b095209fa1f9c3530ff20c5c79483ad0c7218fc2798d371045055e340801f075a4054011854f0aa230ec27a8fa303823d3c5558b7109f61f544d0879f085a10ac89683f319e212a42448c2d02ae44bc6838fb88047008c00f854f0aa20eb48d9822d16e30eb43408aab16e23372011c54f0aa2007c11689a1045a078400f8353202a1a041d68aab0faa441c01184af1c5209b484fd0c3133d3cae018803b18c138a61d6801f06a61a0412a822d155609b466ec7d5095d108e3f583ac88173cac0c240af9c52108c66e80d1081600140574d299bce39e410b8c9699fb394c84f8d2901a2414467e51bf87f6442c1624f2b821e04444154d1d83a601340e2826b03c6090c68e45e18b2e17845a74e2d816a02dc01349a18c6a18ec2d08f2a92d3074c02689688fd738b461d44f583a601342a7855109e9102e2058cdd0fd638a227ac4f5134146f633e8d2e90b3259c4a08be1051a21622c9c9531032164a8dbc1e1045946be0cf819902f9469e49688551236006c49c51a186163d928cfc7f704ed39de6f780771ced41ce6f78e99042e3272647cc8f07592d1652689ff124e2d1451341db8b62076a680cd011c3541be0a2906e991f497c8d9866e8953197c25448e1991e238222ec3f71faa41cc22e4f2b9fc2254a696cff508650cee19d8403082e0f34795445b88b634b28cec6390c7e13cc2b1458d8c72163493050a38366377269bc01f062e27748518d36814b02940925145876e3c32265c4cb228a3dc24cfc2c51bae1ec20f9c59708fe07cc227844d133d466615b88089a6f0c5c1db8d371f25389e4a289b1237a2702680ce271a013cd65988fac9dc7460479a8ee2a3030dbc21f82f69dff007c2a88efea2d320441764eff8c8a199477f513f82be352267ac66519e9442e9038fd88c3f187c23984711389187e4a7846f12891006200861e9a63442c79a8d310822)) (q (ReplayFast.packedGroup 6 0x13f40498681003e0b1c160852b01e22a8c7fe864508ee128c3dc44fd803e153c2a8809309fa007c3ce852b8aa2153c7949133058e458c8d6912f12a60114168856103da42d227ec68105820b1c07891ad225e430c020807b04aa08a41198515096e0abc6a0858a89db42cc0f0824304520bac042881089d73efc04944d789ae273c21d88dc89af10e446c43eb872610ba167ca4712d50a8616782a112e9064633e836307d61c4c0c8904e89631b5c27086e91c9e0be473f44ab915a29341478a7883d72c9c13b8ead0171024e049801f03d6445c60584b10953008426b85530a62117e855825488bb0a3c8cd40158aa6165c8848799241600521e8c3a7074a08b20f5c09303d50b3e235847514c10a86234896e84df0e9c11641eb84de008426b90ab03d60b3c15042f797c222dc4eb42cf862e40e426b8383001e42ac00f854f13ba3ca48d582d112a6208c1cc84fc85630e6459a426f8042135c855826f054344442a9427f851e25aa137c3090042135c1c18043045a004400690ab03d6007c16282551ffa1a040e9804d227a3f84468826d1d1509967ac8d1281db03b474c41eb954600820eec1e3105503b664e8def20fa3a0a049c3a50041008e0798e1c8043008c1d5802101da451c04940ed812603b4010802303d60174110808508460074295916522121994334801f21ca117420040ed812614ac010802300ba0884076825322ca4424184914708462b6c23c82ce81db008c01080930a5645942cb825500ba088433684890ac6108c1378f0701d903f62708bc48127008c0408092814714c418982650569024e0108b4f004601741848093010a020c16287b1227603f48c687951129024e15e802300ba020c00f809301be3e3c011805d0106021404980f310560adc00f80df05420c44184822103f20084884853f04aa14c4051917907e607748ad8ebd168a189473b8fe90b1a45dc8ae41dd87a234447f4858d22ee0bda049c02300ba024c7c7833a81270adc011805d04420954051809303ba0ac48ad40938042095415b802300ba088405183110612021404181eb04aa1004244827f012608e213fc01f1c3a090c8bc4093a212024c22f924c812709fc200847f01262cac498415382a633b2211c08521ce090c3fb423f847e450a1fcc65d1a590fde897915d18bd0cee0428fff21cd0c4e12382ad21cd0ac620287b2829b39e403b8df0812744bc8ae847f208a0b42010c0210046020618a805c804307ac0119015012619a42a8805d04420214040825322e202e4158809522f644547bc901107ee3e3c01086411f7102062a7809303d6008c0408563222a01748bd8083010a19a412a8f4109563de4808823907ee0f4432081dc81030174110801f0aa2208c0a68083010a007c12a826f0486154441186650102158432f8313127a1912189c6690aa2190424491911066164a158c01f10462f4415887f6829b02146168b5f0486439a049c1eb0046007c80a86810a9e154402e81f9044202140a68313067602e456d8cf50126025489787d51c823f3c24480208677153c2a882551e820cec0a18ae317560f3472f433b803e1f5411c83d10c8246fc0ee431383d6008c00f8fbf0d020174110854f0aa20cec3ea831304a609d4926433b803e0d4c3338fd124990c4e011805d003e09547a08fbf0d02088480a854f0aa21f549268a59047241b413c819f03323de42458e150c823202158c2b1017107ae1d0802281db03b416241db8f5227c20a6c54f0aa20d4479482b30bc1008e011814d177214c429684cf22de076c34285e90a3a17ac8268f8d03d5076e0ed8023029a2ee42968531099e44e48bb9109063e2d3c1848255059f267c0bd8fe90801076e011814d03b617a45a741db829a008c0ed851d059e3e140f5c34d03d50b3e011851d029a327a0edc1db04a6008c0a6831f09ea0c244cf42739f62325a0edc02322fa053680a80230a9e3efc0a681db003e133c2f487ff0951076e0ed8b3b15b6094c0538023029a007c340854f099e0b3c2f1851110760c4c23b8273218603a42b1866e84e70cec1a987f704e601140d187b107f20e7c80f433b861623f2167c1db15b6094c0a68fbf0046133c7d68f7509d6129c27682cf04ea09f48b583fd0c7e2eb42018142859f1a046d4860903362cc20edc023029a007c0ed883b0a22178c2f48fbf0d02153c19d866f059e158a1acc43b14890b3e01181db0bc61a040a6801f10763efc2f48255067619bc136831308ee17bc2a78a950aea172c30c83590b7e108c20b82cf0f5d16fe2df8e5922b516fe64885ae8847132c20b87ae86b3008c0a681db0bd23efc19d82ef0bc61a0400f883b0cde3efc2f484ff062612241cf825504da0904137824304be155423b85ef08c2153c54a85750a22172c30c84cf0a7e0c2c1ac8591117e0b14212901f167e040408a8029084616fc58b8e270dce39642658de88b7f16bc2a591730b7e337414780ad237226ac57586c48b7f26644db894313660d2409e80c320d5108e42b886d10ca46f443343598f620adc2c9433b86a607ae0a1827d19e1076e011814d1f5a13b425384cf09d63dd400f8fbf0a9e0bbc12a81db062e31f4159827d22d5076e7a084ed003e1a04267853f0c8218e423b863f1d1e48c40a1875f07ee0cec0f5414d804614540a6801f12a6094c56d85a10612) (ReplayFast.packedGroup 6 0x3b048288dfc806f00dc3549078850b0a1484884448b27197c8654589844e01722b5c22100b9159607b8bf28aa700bc87e42cf92aa2174141896a85430a84167452d9afa085c63144f799f2314c10b8d1282d306ac0568168896301dc73d44a98d023ff4321447d880a37b20e5c1cb025e33ba23dc42b09ee16242e4445f8bde095a21bc60b0d02190a1cbcbff21ea0e5a0e5cc5b039503260648d2887af14fc27f8ef48767359c725840d1c8d0df60e18069004d0dae2c9843686cb43ac7308ed9042238021acc3591a6a35341ea8d4886b30d6478d83d71e750d661ed83d91e29014e5ef805285af159430d42b390d221b42a388708523092412b424b802a095a064c0c91f4d081e125825a83d70f541e58dba8397333c66383d318b1051658588c2810b0c54276406391f22442029c80119bd005600f8063002a02140e5801f00c6005426a854f0c6a18ec02981450b3a20e4918414580a6018c00f861700ba018c00a86350c76014c1a98f35010a48543ce921506a618ec2a7864109aa14fc19385a1127a055c25a8207103e48240cf819904a6060c0a2837d0706423c30c4085802a018c0108053003e021431a854f1e42008431d84d503d60acc79482b908be15ac13687dd06d507ae31a854f1e4218ec18b8327127a496a029c063002a153c26a801f03d6014c2ce88390a224542029c1eb002a018c00f81cb00a507c6119822b01063f840fb41cb8a9e0c9c2d083650455014e00a81eb242a018c31d86350a9e135400f827d08f63cd41488793039601743ce81f100a50a4631a863b08f63cd402e84d5242a153c32082911e52323a148c79d1cba104472b41eb80c600542d2801500c6008400f81eb010b153c26a83270b420e0c1b28085045907ae00a802100c6153c26a801f03d6072e79484d5064e3e1c0e541eb8042135418b82b90d06072e8558ef10705054e2cf8a94802b018c5a784d52212165c23e845f002a09547c7903f084243da00ac063169e13542a9852d2212165c23e913922de12a42ca853f003e095405380e91ece00548fc8083010a2a3411581d323f20214041806d03f20afc14b8255014e44ac2e5801f0742247c6eb81f702a648fc12f882903d602ec23084a10b5a0a4471c91df0982072c2588b80852318cc16b829106af243c491828f10910a461488357026236521abc35706b10b5e16b83b306ae469c31887a3183646121d9c9151222245c405891a85af0a441f0873b0e821cf437e86b30f4218a416b8885111a201c44142d7822e0b5a148c3b304760a441ab8c1a876704c4182c4031ab50a4636e86db0e061bcc1828291022e18a41d982d68c5306bc06b401580c613548b785530a5a2d3c884859708fa095405380e91ece12a400a8255014e44ac02e8b110c51005600f891f002918a602e827d1c66235c46f88cf11aa20fc68d88da8c130e9430446258ce618a230ccaa3057d18261d3823289f713ec1d645eb841e08740688cfe8b87101c77943f387c218bc39e87a080c70fcc03145bf8422087463043f387e644ac04943f3803e0fcc2a785511861163e7c7842087e70b1c2f991210be20fcc1d290f90d0a16ec88584008b1b09ac78543f38d0e007c87c84ed0be616f4267801504fa0fcc1d28fb887e71f84342801f09da17cc26790f90b7a00540f886871546007c267801504fa44242cb847d0756095410283f302f641fc210456b8c2e0c5a29acb03058d14c6003807c89db14742f9431f863e28a2193c1c31341027e04f832689d70c2c41244b5803e45621f5c5c307d5048609090868947007c3cc4497838e28aa23ec1c51e21116e29a8cd88813071c76f43f98c9a125a1b3c1b1217d0d96267833b8a2a12da035c39f00d50aae1558f2905d6208c3e0431f86022582168c9e113e907ce1b3923d06c902960ce81a3014905168b689b1137e270400d8868814701b40e9822e81371a0423b84b480cf0784712406389d6128c1b4809b00c61e740338253016e0b1c160810f154625a40bd8dd70fee09f472b84091cb9019e1b4809b00c61e7425182c700ce2c742c791090d024222033c25506d2090413e85be80c7026c1b484a300c6094c05b82c7021e2a8c4b487f704fa116a031c4a3036e007c16382c102220954298806308fa13b40f940638946026c163805d1546165c18f82c7022206dc0a28351014638941d6856100ce018c7a482eb03d3197480740a384aa0b0415582a705c22f5c1718ebf0b19026e25181b7003e0b1c08781e90136405412a91090ad6091c58e409b84aa14c416082c706a20a9c15583f905a2028c6ec809b1772069c170822a83d325a405a833b0451028e160810f12a62e5c28a8233045607a40f2864b014609522f1c287111d17860e9804d0c9516fe55191c88ad7439c2b545938cba3fd22c6cb1d05a2415c17544ed85520aac276458b96223fbc10244ed8aa2208c75f43f989da42cc82090b70cc619a4298851b1f25049662f812507f115d6794883089473efc251456ba2fa08ca251c4a301260b1a2b0c3970759128e2b0805d1546128c2b0831f012644241608b110ad60a9c4a085d7116a0fca2b5c0f10f3a0ad48e4856384fa0544120903f04a915860498561010a46b22b0c0930466128c0498bb90a620b0407890c304a9128e3408fbd094514ae455828f14ed13f633c856a8947))))) (q (q (q (ReplayFast.packedGroup 6 0x33c70c8e51084a1134244823d1d62097c093842d1f3a3c047c08e468937202c263862f07960cfc666802f1ee220640bd8dad1cf2333401786df02b21a7c107812f0a621ad21a0c62f07960cfc1a0849a8a931b44761449b883636b21a0c80710310cfe40c8b6d1016131c19f83a719c60d041cc8f2700aa36e42a9434196da04bc2c78740867f106c1cc88190b1e0cfc1d38c70867f202c40c858f1b66011c3178055067e00bc2638523003a35f410787b7039a02e436e86db02b21c2c3bd8d9f0a92188c1478340867f20647b6880b0b1e2db424d81591b3e3edc31186dd0e16101419f8dc506323f5459a8c8a893720646e1849b1eda202c263858f1b66011c5b6862f0a4620ac2128b350aee00bc0e680b90dae022400b80970dd21a346b5823d1f02097c0fb8d6690573f5474648198c5e0f3c40583cb1e2a20643c98f3d074e337c017882b026a3b4c4ca8623056e3abc2bc843f099520ae31783cf07963c5440c87931e7a202c1e98d49098e2afc72683991e4a01542a981f9104a10147994825808e03cc1c1849b093e3f6459a85e1167607d240cc62f07960f3c78a83d31a92011c6e5838309b2106c79e480b8c5e0f3c715862f0796385c31783d319fe011c403862f1aba0f4c67f8b6d083638c2317d0930c5e3c241ea8f2d0b1e10646de480782f61e62317c04707061364798862f08263cb23cccadb022518be20d858f1b7911162d284448c0307143cc40318062114a2c6c1b10c5d03e6340856880c301842c6409f81f2027a2c5c1750aa2362a155c1c70555064614581908a6707e42c543f78a661802009c01307ed070e0e18ef88beb071486c4445862a11122dcc5b90be9200634285f5123e3f6a3ffc309032913de62e84f7041e33fa19dc51b06751fce0d481ab035a211a3eec1f900b91eae3d5867d0cee29e23d5ca490cea29323cfc79f1b6200546ea84c50f5636043f98dd30fba33dc1ec83810e461b8438d8d608fbb1fcc6e98d81002a37543cf8db11672358410887dd00ed1fce1d58c731ac2360400a8dd50f3e36c459c820f17ba01dc67b87dd87961ec451d8dc10fab2a8422584ad013a0ff459180f68f571e7c6d8803d1ac11e7e1d28741074e31ca3a0cd811ba600546ea8567073236dc3bb8d608dab085c5ba469d826a084c2a9466183a6013459d806100ca3a9a327c1a305d23df2091c12305c918861ea8c3e8867157c2194603a18a25322cecbc3200a28122a8c6610336163c2454519857a2e7a254cb4b1d723acc3108eb684a344c4128433d8cea19f419e40f581ea3b843a082e122810dde01a91a2869711bc4c7427ba0761e7a0dec1bd012609ec199890e859f1564521427b8126240a0eac5510a9e31da0dec85d12d60d144b281bd1302470c33e82cf14721a0413d834b0fbe25ec240860307ae1b5434e84a90c0e191c23081d506ee25e42e3914b0cdd0dde301848106ed12a60de8981069614642d484a90c9114664b591c3059e28e413d81bd13020d2c3ef897b0902259430183d70d3a0a3c0d988c5060210e42cd8979105e3a421ebc67d068a0bd42d8910f028d0d2e4b591c3059e28e413d828f036614fc1a58ddc859f00541eb81bd13020b3c79b43d7837a0f5c4c044a983aa0972222c5191de90b3e4b584ff05de470c548897684f715644bb409384f606f44c0801f0b4a0b3c76885510a9e20e404987c686b716941ad83d7802a00921adc0150b390b3e0de89810cc6007c58f41d5814e25ac42e81d503660bbc16789450512470c0a387170d62036c0618976859f0c54462827b887e28e20eac96b037a2604053885d059e251413d895516c60d6c0ea897f131a1a72167c2cf07ad09ee1a98adb037a260413d8421058e0afc31b85a10c7a169449e82b50cde171c11c427b928a2b6c59d81bd1302003c04b844512fe19fc2d283530fc2465c82d827a888b21744b582890366029c33d82ff06c61c5c35880d900ea23121ebc3d712aa08a45e8917487af21744b581bd1302029c5b186b10f120d6c4bf91c3088a19f41eb90d286b725ac053885d16c61abc38a867b06b60d2e18088c4859f25ac42e81b315b625940de898108c2029c0e9804d091211dc4bd8481028212a4167895506962d8c08a86ab0c9e45043ab84210f560b1c44a89790b4a3dac3f944a9837a260400f81e103ca12a42d486410b4224f425b82570a7610ca254cadb0582005425441bd837a457c4b541bd867206f2217cf19085d1f06003806f0d691ede1078f7e8f671324893843d0e3d1dde26082170eed1ebe2608cd7171914f6260821700aa154a219c6070a790bae7fc8ec905d50a56219801f12ae0a523d4cf7721cd1e6641191528efb09ac12b4519803e19fc289851921491d0601381e705691c0e32e87b68b3b007c2ce46f3802a0972366c63d0c6e1694598851e8b0318f431b85811f891ace05b83828d5309147c640d583660352343d01116e11a0e26388cc83d737340f58dab079e369a336c22b00b919a60fc805d1621199e894877d24911936231901c8c97414c2ed8c168c8b3f5420043058c8a106418246459c26101c6ab46439d36293a31fd26324ce20e231cd211204118c61d890128c5f0a2c17e83628c3716f425046198cea151c2b746178ab22a722e4cddd0e2e1ac43a48c2701b50d461a683510f39167641d8ecc8b2f) (q (ReplayFast.packedGroup 6 0x9fc0d7835303f20d4405d81370202041c0818259012628bc09d8255046a090c8ba80cd06421c241ee8192864304ec1908297057d033606680bd017e143c67d4255827606bc521848501861a5c3558629014e095205dc357022e0d2413f81af06a21ae435d86fb0e0a0f1c05d82598482054412c40bb822e0d241a88093145e04ec1ee86bf017615cc13c865120850f762428a42878f1994521848501861afc09c813b21b628ba12cd17504b109fe4be827f10b90e6e1a9835107360f1c16382bf0466161c268882904d6092a1e3c22906a50e6e1a9822906a20d4c00f81e3073642bc41b90bc8737157c80a823317720e364b4825c870f005452043778b4a0b1a0eec1dd12a10dd621e88c486a73efc2d743519f7e16721a7c43f14950d368258c7080130024013834e80130d3473c83a700120d4420a907286a300a42038e9280130d3473c83a71afa1e4c6a280091d3200a42028e9280130d3473c80151d3e37c418f83db001225a4915434d869a0d3e00a8e9e869b0f641ea8d131d3202643dd83c31afa112c2068e92818b35f4062879e867f105c20c879e863f07e402e8c3685ab0cfc6cf831f05a90cfe00a8da1067e0d346338d55063e36541cc87771b2d0d3618f83a71b290cfe2b38d70863f35546b8833f1b3e0c7c63380151b42159c2be83a11b2d0d0629d83c4867f0c7c1d58c66863f35546b8820f009a00546d0807708062f741ea83cb1b3633ac6ce87d51b310b561d28d9484f70a3c5ad41fd9abe35442b38d5c834b11ac22b419f84820ca40cf827a834301340238eb08337078c3fb406b875601aa0a2cf7722ea09720a1c0271e35018e18f8063125503a62638abe80f710ec542405f8fe645cc0a2404d80be03a402681d3034a19ac1a9834d00f60e6c21a8237087621ea03dc05f06a60d3413e405f809a2d0402f8201067e2ec202fc05f087e0d045da80e916820b5458981fd173e0ae45ce807b1762130407186b502862db4571407b86822ed416a8b1301d20ea4552812f16da0b540d0819b06822ed40748bcd162607f45cf82b9173a038c5a0804d15c601ec0a180890f7a1f6202fc2d5162607f45cf8341176a03a40cd81a100be17a45d08bcd07522a941a7834d025e3faa02fc2d500bd0d0616a841b16250cfe07483a90ebd0b5619f82d517690cfe0fe851885ab2d042a8833f17620b54571433f874a03a20fec33f17620d040fe82ef224107f619f8bb105de03a41a7834d06ea07f41a883a9154a04d446a85a511a62e821a8c33f17620bbc074804d03a60d421bac33f06822ec21a8c3a904510d0617780e9009a074c1d4822906a10cfe27f82ef224a013427f82ef03a608ac1a842d5809a174c1bb4259802a0962074c6f3014e03a20a1c143162503a62a880e8821b038c086429b89e2417a140c67d21a909a610584bc82c709a40b181611a5509a689f8ef6847b0a2422e41f5835a1dd20a1c15f1741039e3c08f990df60a02065c55b04d1000627084c917121dbc0008c12818b032c0628d72819713643cf85d31aa20e641d38d7520fa318a062c37f0b2a3ee204ac07f018a1e4c04a8399074e334c0978e1f098e284c74240c580fe0e6401383db018a106c04a8f25201a0f1c2028f22818b0e647934095873236ca03fc00919fd00a61e38383001e00445a14009804e002467983991a76131c1d3802900aa3172014c3991a7600a41b881bb16020ebc1d3900d18ba1274017869d1ee2348c36b86df0dd21a3434f838b1f020e3c15b849309ca34647a083c51a0a0224047868b047a039c2ae80c5041e01fc3a54029884a109c6a18fd9093e4032004c3991a760e9c62e805500121cb435084f7026500262638027073234ec1d38c5d00aa1b441bf83af0052125427484e700120e2c21284270852350c1fd8d1901c6025437a82a305aa1bfc39f841507b9025601c907080130e6469d84e9074e317402a812f00720ebc1c3855303f2083c2ae90711e8234141cc8d3b09d2340c24a84dd09261ba43a6823d001202241e283c3093a12b4221838306ea00340088d4303ea0ac47ea4029825e015401c8371098e2c04582838d071e109421384291e82350c68283fb0aa6149468c820f01c63dc48d486d70dbe030c04786b70d9e06ac08640278c5e0f2c1e980071a6a202c263802919e61e4c1d383991a9e317469d802f00aa1a7469182b71a3215e46958623099610fc013403f898e3dc2014c3a70732317469d812f00aa009e27b8552800f009c31783cb067e01146d68b730c5e0f2c19f8027007e032431783cb067e009c0228dad068218bc1e5880b10320cfc0138045007e0044014800d001e36b466684c7000e36b46668f710dbe1adc097810d02b2121c0678e190d3e1b5c37a848908ee032c76182b9012a3b947df836e81971134227814305363c04216842b034e19bc065845304e2391a003c00701c63aa415c85488683101c78740959d520c64152857f1e1e48ec70c40278c5e0f2c405833f1032025429f84c704ae007c0a1809715a610840ac817302f236b47d78039004e3dc407086d70dbe1a3435b810d07423c04098843b1f023b0c2b58e46812b18bc1e5833f093602543cc8dac812b126c40584c70c5e0f2c19f8ccd005e3dc436b868d0dd218bc1e5833f06823c7440c84071e1e121c0a1852301722b6c0448095012e) (ReplayFast.packedGroup 6 0x5458384c30732174c57984c91eba12aa09fc05b07220e9409f83a70732488491985d308362c3483e8b24827f04fc2028390827f016c1d383a5027e1a341cc8269244e2b22134c05b027e1a341348399074a0e442558c150712104c71d8c1084d3016c1d383a509062b0461991270732303209fc05b074e0e9436b813f1582488c619413f8ede1b5c02d83a7008e0e441c184b9027e3ed402d8047070612e41cc83a507222d845a885d304d2132459e81f9104904fe2098e3b1589016e1c8813f099648a202cc05b00b2162a1dcc3d500cd04fe1c884cb027e0ee224ec099012e12f209fc49d1c7604fa24ec39109961272273c3ab15690ee620d8b2086872a6c59b8b2909560f2c001413f8162132c57740b3890a120c44440b1802a02c405984cb180102ce00a839107320e941d38c19188a2b342e9907d16c902c61c884e707320e941d38405016230345608c330ba641f45ac40b1890a104c059813f01620ee439987528167121455c8ac9158a0e24014872915522af2058c4130836130c2428483005604fc1dc834301621cc42cc8727088201bc1c58b25009202ca09fc485090613a436b868d027e30240148c10816712141e983b90e4a1a8c8ae8159016513a62749225187913a60148c250aae2d52273c3910986121424184e707560e7c2658ab517da01541c5872d0dc200ac7b88b4c89cf139c2658bfc89cf0e4420b8391098613a455a83a117da0e242e9868d0ede132420d841303f2139a274c3910a52121436b872507722fc420d840508262c845fa84e917f113ce1cc839f17f913a69178bef053d139e5908bf902ef05dc7f344e596aa2d740148b588997105c1c844bd972202445f844af80ce2e9a24ec40517e90ed63428ade87230e4400a8c4c87232da41c883b5180a127458483d9095e307460184aa895f127458483b5180a0e445ee8217073e312224ec49d176d12ae2428483027d12761da8c05093a1b5c39284a51856019c7d083d51882112c2018c38894b0f2c90d449d872200bc2638bb7039b083c0e643b5872200bc26383a51892085c2fb83a5189212143468521073230721c8cad1076a2c241c88c0507b212721c8c3b516120ea46248399183a2edc38d86d70d1a0e22100c4e1090a120c1008057039a2b941c843b5876a0e9c60243b5876a30ac04c849d07aa310421086ed0f3e103461c449d80ce2eda1dac4850902148c1e583b50e4a1c745ab449b8ace15f2249cdf907b23802235c66522e245da22ec147223a1a2222dc3cb05f235b222bc1b323c9114e27d85608043008412e444f8b52168441444458cea43ca0fac67b0cb207d2221c607205907be2ab802f03dd03d611687eb0465013602680f4886b01342c0442f809a1b32215c04d085d10a60268564884f013470a4423809a37da1fdc04d1d4d0f1e02685e682ef01340bb43c1809a14e21d1c04d07810e6e026910c86ef013482d435f809a38121abc04d08b50d4e02684ae86a301347a94321809a3c4a186c04d1e850b3e02684f2859b01345c7427f809a22fa136c04d228109660268b3081ef013407b4255809a2082125c04d103908360268f6683ab013433741a7809a069a0e2c04d02de42bc0ba8a98826f08cc0268137038a075429c8513163107562688137012e08a429a8969207d04de02681d5026d07ce02681d58a2208320d6c04d04da143209bc4d12066147a08fc04d038a3ce2081c04d222a481a066c1b3051e156406185c9028d02ee48780751361019e06680bb06a6040c0338a4a820702ec0814107866a240a066c0cd017614ac081c43f06ad03361a98067862a019a05fc1ad121d02ee1a88353062202ea05ec5a10b5212da033c06706a60d4405dc7c523960c3484e90971e9607cc12280bb04662ee412e903f15b6478205dd1750de5019e1a88067012709141254067809a0d441a980670736024c80a84ab03f2007c05d822b2082078c0f28e0f04960904121826b215e0b1c15f91652276161c770825d096e05e426c86a70f1a189c2cb40bb8126405400f8bb91eee020c857851b0a69024e049851d0455024e00f81e303ca092c1218245215e2c64163406786a20e1c1ab835306a2007c05d80931fba078403390b10946229c252843d1155024e13f80bb112204ec45488990cfa0d5c049805f110e0bcc1af87170d9202f41a98351003e1f9c0e991030452128c11583a308462d7c19d40bb86ae02fc5248103019a0bcc05d410386a60d4400f8fdd03c2019c85884a314de129468540bf86a60d4405f81e1023e108c11440bf84fe0a3c517813b06ae024c06680bb017e2f0436480bc819b285c1478a22817f09fc1a383570e1202ec5e082f314920f7405f87ab095617fc19182cd059e1da205fc353003e075422240bb84fe0d5c0d78351017629245118117017e1c5c7088a7902ae024c51b8bcb22c21b1453b810106ed02fe1ab827f06a21b2400a8a41012628dc09d80bd087e29da05ec01506ae0d4c22287f1095502ee13f8357035e0d4c1a8828f142e02ec03680d10452074c00a91f91482292c0498a2f201204ec37f812f231102ee1ab811706920a3c406827f035e0d4c0fc80bb18f22ab405f86ff0d7a02f409b815b194d02fe1a9822903a60d5c147900923f2292a05ec1af0d7a064c09b80bd017e041c081850e81770d5c08b8349101a))) (q (q (ReplayFast.packedGroup 6 0x59c411400380060f5a0b0c00305ad057e0018faa827f000c86b41058006444a075c0030d9d02ce00186c48163000c85d40918006064a02dc0030d2d0166001876c8067000c3b3403180623f046f34031807a00e46b9400b9ae635dc1e58d7e800b138471b400380621064001800b00b600145b68bec800b0e6401883a1156a101c5fa84f3001600cc0028bf11f42112c20a8bf880671cdc3708528800b002c0488b91000a094c6004005806600c424284810a460ef400281330d361b642944033842e2d32018c003006200cc1128b20806700c40058f8f006601641cc805b001601148ae8bf505760af45dd8bcf0066002c02280eb0afe04fc3a886f905460b2c56d837d16ed0166019800b003e0712019c0030166016a018c0030016016c0198585006201147ec8059020a09b4058842d17cd0416005805b0b0a3f6400f804500b238ec8ae848b038a197487240b18016016c2c28fd90006121404c8097057609b42168e3b177e30445ca8c0907921a5202cc1b722b900c601980591536005459b815f08c200c4395872f0949016600183a1164900ce0198403165900ce00584030822163c61740038006002c08280b1166600cc61980591c76104461e410580b20e24346876f09c202c4019805b02c22cb45ac8105031d058602c83890d1a1dbc27080b102c205fc0dd8b1b0bb63f1c10d8b148377002c71d841116b905fe02d82bd1619058602c83890e5a1b8425f81d8820b176c10a8fc68163106402cc003020a00cc0058bf517fa0e2439687290dc21ccc02c8e3b0dda2c845f880911722094c5a685a315ad0166082800317fa2fe402c8ab5082a07445904059820a000c5fe83890e521ccc005849d00662fd400f917501622c8402c80de816304140198bf500062ff41c4800b0e521ccc24e80b116ee2d342608039040102c60058161082a2c82001c003020a0eac00a8acd180212ac39686e104762d92001c3ab000500c60058b290dda2cba001c05b09a20414019800b00062fd455a858500aa12ac39687290d421ccc0188bf90dda2fc40488b91023e452471d8b21026607e42174031820a002c25587290e6612740198bf50a7e11842578415079e2c845f8917100b616142688385001601147ec911908aa08348a4801f211a4392001c033000600c4208817e8063000c262853f0066002c255868d0e3a1e3c1ea8031183e30bc20c809908422cb2018c0310016106405886ed1c760d0a058c00b18422cbc04c8160806312ac39686a10016016c0dd841900621bb405840318956106439686a100b60d0c5bd82bd00622f4a0ddc4ab0e5a1a84019805b16fe10640188b2d031f0af45ea40b1965e2e0c15e8031016105fe0058ac1158a1bb455e416181e6178481f4003890a120c26283cb094a000c392838b0e3a31d2082c05b09b2370c00540338806016c203803302c204fc08241618e9e1c9c201805b0f260e241348bfc820b0aec3c98bba8067002c02d8b6d1641002e0c7805b00660584244817f020a002c20c8b2c831f100c005417f889602742144161820a002c0afc41908222cba019c105001600cc0af83cd00ce106458a415f820a002c20c8b28820b343c0058485090205fc534815f204604140dc81bd02c1057e242848114d2247402d85950caa063c23b847914da057c4bb417f801600cc1e683d9002a30a20b0d0511691057e15e836706d20f72082c7b522ed02c62088bd8801700cc058800b020a12142409015002a30040548a7d14d2151c53f410596421214082897702122472082c485090204144c18985002a30041ed854717f211dc4c3410582be2f8a054c479029606dc0bf400b8162002a03cc42b247e1c02005c00b074a0e641d38c4f053e0e941cc80330152041403c8c15025e085c26085530f8227ba03cc4ab0e5a1a8402a812f026601e42f582171765041602d8735002200341d2839916c22d4420384ab00aa04bc20a8b590e5a2d7470c80cf0d42121c22682b100fa07e41058351167902a61d28399074e2b2454f8ab907121cb4370871b154d002e01983a507320e9c0b08c4f053e057c558815f08c22f9c097840706e212ac02a81050e5a1ca4350873300f202b40549219001606ec2724161874a0e641d38033053e05845ae8ac5182230f40f7c217025e07ba14fca9b164a2ccc58684c10da908961cc8b24816300cc0588399074213cc55a81d180b6120c15e8bcf169a176c09a85570eaa1102058c05b016202ce3c98bec8163016c05880b309a209a439686e1044a30040e88bf10a5e44e46e486350c76007c12c903d11c109a625584e6844b02c427380b1174e47445a640b381622ff41c4872d0dc202ca0e8c7290e661cb43708485090202341de848f03a22d32059cbfd174e1c6c5a640b18f26016a019c05b00662b54058879315dd02c62088aff08062bf40598af300662b5402d829f0e6e1b8415e8ae915b22b1c05840b380662b5402d80b30e521ccc208840315fe09a457e40b380662b5405984ab07122b7454b8b05044a3fb214fc03315aa016c134c585053e2be42528091160e2b8426a864121fd04fe2bf80eb100500ce20c8aef074e0e941cc8a9700662c1456c8af3042e0e240978ac30e3d02c61cf8b0480b7016c058813f15b209a41d38a9684d302c409f805b074a2c1410b80b1027e016c1d28b050722) (ReplayFast.packedGroup 6 0x253407c89bb002a1f7c4e9813d066626b48458461011503e64dd901513aa21bc2058af7139102ae7f88f628117102c85088dc80b3156c1f6402b96b60ce484d87f080070164177836900ce000c493802b011a243c5ad87110efe1c3c7cc8339109203e402c82ef124619d4055846d0b2a0ff431689210bfe022a055c0670006249c015808d121e2d6c388877f0e2e1d2435883390b06212407c8059124619d43e487cd03f224741de855900363d443448a8b0156151438f84e11fa61a6c2ea83e90c5903e60018927005611cc046405980ce000c493802b011a01644878b5b0e2e1b2419c847301f224841c4838b081e05aa045c08b120503e6001892700560234239806700b2243c5ad870f1f320ce442489230cea022c48185ff1a5e106c1ae408b92461e54595808a80b344ac7df802b011a000c49389250b3211cc033890f16b60ce4387835d07163e642ff89030f2a2cac11a88e715262472015c02b01f2041c02c8fbf121e248c03390a31091041e083892280b300ac49180f900b2041e2ac891c81f33efc48780910006249c49187cb05de46c410180d510921a142cf891f21ee461c54a811f08c2248469e810707f901660018927124600ac7df890f0122235c0db867500ce016442481b3028e1f442cd87170e22249435887490efe1a1487b918708c2248448e85a71036030c1f2833508ae0e1448180a72202403480340599f7e243c02c81b3109101667df890f068a024446b89230006249c33a80670fa2463c2cd89250e3213fc34285ed230e16b449085fd00b100ae7df890f068a02444918003124e19d403385950b3224943428849036624742ac80d5028e166c6ee870f09fe00ac0b040d585de11b2048c0910f8a243a048c849000600541aa892712461f2c033825d04ae029c11a8091066a240c5208bdb0522239c19d80c11f762e2c37782ef0d6208cc03680d48123029c1de408f82920a9c3d6402b8b5a17b2001c02b0b2a248c00188d706b624942828fbf2362243c0339015011a02fc0fa86570fa100ae00a864908c23efc001835b2362248c487867d00ce405407c8437011a248448181bd050234bc38781010e0a44dc162400386b621247df802b202a07e44918015011e06f403e8a410006239a047c015202a02343ef892108ce04f44918fbf121e19f40338aaf04c5022e11a8fbb11cd01f68b19133237617141fc402b802a0c544928fbf121e248c1778067202a023414087170d6221243ef892108ce1bcc0538b631432239c0ab89028007156c060890f03660d14492867b0f921f340338e0f11ee051c5c5901708ae000c38b870f0116149c0158f990f4e075c03e83790d32046c0478090893301d43eb448f874a0e9c24c8067091e1e4c73182331622270a247c3a7091d12661d383a50be61e4c247c06704662c44247449182ce4692247ce3311ad11162a38444890b10640214483802a0512142c0c1036619f48eb82850e1e13fc7cc8491045d032e2ad86ab0d623e643c480cb0ae2074c8564481836606bc48b446da362205c101444b80be0bdc220844b08ab250c4a5828f10ad112e23990c0888321944d1828f135510ae02286f288530b7413581a6883b068c7aa420984122d1a195d17f1b5e106c78f424984920caa204c06719250ff60d9828f06c1040e08183fc81ef419407b43618cee0d8440d43f7862a12821eec3db01190f5e0338e6a879b0df412e43c98bb63dca13bc16704ed05f67cf81b7248a3e840be4007800e37421dec90f1246212457b891c877700f4795403b807600e460743919cce39941e58e6c8717019c487892708da24821c4c90f124e176449043818cf619dc54440e58072039403e435192d220dc13c425984b20b3c1d6434386a20d0a1bec047017302e41bac0151eb50d1e1a48345068e28421b7ca4106dd0dc646f90f111b5037606080dd200242020e6c567004d010e00a8d911aa6131c0218d85074e0dd2021c043002a3642021c4c506e231947f280430e461b846a981cd1add0dc61b883ab1b1d0dc629f84ff0742361c1d38d851b22363c6a9849b1add010e262838106e2010c6c283d907960f546748d891b1a1bb431940438f3e1cd46a98043098e0dd66328399074a361c36a8d8e86e316541b88d53074a0e9c1cc8d8f18ca2fdc6c343719b0a1a9420e83d9079633a43768d88869b16fc1a6436784ba3ddc05b882c86a323cc1808d928687242c51942d789e2133c20442d1a4d2237c18089bc859718dc31e81d48247079c091429f85a2173489a408d859602341ba8978811b2314046829f05950236033896b16160b2c33d88c506020d8c38a87850e2e1d2442e8977018610943f187e512fa0b5c2ac856f20522a4434484570a4614042818385224e023459a87290e4e257c39984990776000a165c8c51f7e25ac16582fd10ba01d416bc85d12fa19f403387d712ed0b2e4bf82cb062a2512165c97f128a14744628685189610ec4bc42a38ab23d5a14fc3690622251442e897d1d3625da134ce7b14e239ca129c253080e1064664425398d2100c636422587ee0ffa10dd23f0b0a4042106c047074a1cd42f9420b8cf6115a100c12f0aa507666728d5f07a635620e8cf4104ad06ee0179194809702dc0254193808a03c42f0918a831f290413e417f9cb6101c6b740cf8e6a0044067416784be)) (q (ReplayFast.packedGroup 6 0x419a10fc3c305de005410f825d07da1e4c1c043c3878601721f4c3e91dc90f0e0fc83a71dca38241fb8d2b07862f7477d43f7874e0fb61de8ee487d30f641eb43c38a7e0eda1c0c5d707010ef67358067076e0f5477b80270132108416a86ed081a3bca1dbc0151df5028e06e80a30ab90ed621f80028137026c818860280af015c3b1439b815a42621c8c4e109c63912141c09905050c9e22783270ef90dee12091dd0b690d863d782d4867f0d8411f833f041e3ee219fc33f19a2106c6344361847e0eac1b082111f710d8619f90cc86af000c084808c84934554533421b8a8e000a0d3ce210dce377a0b0cdeb042e3262050c5bb0435027612490ee803b114405083c313ee02740d38017003a0582198cca1025e35fa055c54701550c7620c827281df12ec077868285d308cc00d42778bbe167c0d6864f04ed0a1e21584968507071481f4269802a1ea211fc33f1aae106c70d422785aa33bc0de41df8506278c2f18283146106660bd82be825734044294107925210e449540e9892633ea059c43b087e22c203cc12f008501ae6d28f811ac9016e7df85e90b12016c00a84d1074a01e407490330e02452415e851f03f201ac243812b016501ae2f484d101d240cc28f81f9057a452438085ab00f23a941d2858900b601ac00a8423073608fc09580b3072211fc91c918081d31a0403c83a500b617a400a84d10b4203a408381df085e02ca083c01f002a0c24143833a81d31684340801500f213442f48ea5003e49340b384b50332122c8f3810680f313442f48ea5073e0e942c4801f002a2cd403c83170b421f7c34082bd06764044846848901d2088e8f3917881d3479c07b8dc7229e358c71c825304e603a203cd14900f1039600a8bc680b70e7c035808d0bd2039400181a9002a08e43ef843f166a29ac53a88ab144a04f423380c30692045c02d86c12142029c37940e5803e17a4268914900f208e2035c6f304d2405426885e900d645241cf83a50622088c11381f9003e0af400a82ef09fe4914243817d084601e42aa823901ca04ae52c812b051e094c1828dc70a8e453421d88b282572a0c18e8b6a81cb40540058a59038e04ac5418253060a2de4072412b8b3615c409581b30f1221544278119109501ae1348223057a3ab4938806b003e06dc9358e2c850f0d5c12b42698bd2134428f90152065032e06580da847b030c2ac8f97205100ee01d8d56836b005420483a5195226bc62a8cb507aa32c41e58cad0dda100c65740f38c8a10040798a3a82b748445fd41578b7a3d7a075c5bb07ed014e0299072816701947c88b0e8163056c075409b9186232c45d406586f61884134402b91b60ef446d8065016600ac4a5809b10da06bc0da89b918861e5c38b87110e1a1dfc1438685230e27044e885fd1036271c2028fb280cb02cc015894b013621b446d81af003e0c1c4dc867700ca26ac2ff828702ae0bbc18d85bd21f216542cf85a70c5a1e6c3d287050e32475c13e81670ae602c40a089d10f0e0d449224157813617fc18389b90cee21b446d81af0f2e1c443bf862d0fd2165400d830b102d019618389b9016600ac4a5809b10da236c0d7808f143609f44e8846506c201942cc8e550616006a032d0fb0cc60a9c04782ef0636203c174806505362002059c02b12963efc059801b013626e419a89ab029242a45ed88db003e1a1421d9187139a2a542dd921d20220e4c58c40b3887e236a015c09b11b600ac19c89b9087e44ac00d402b9f7e236c08482d502b2026c4dc80b31356158c015813d13a2286c3fc8c431ca902ce04d88db137210fc00d867702b244bc1db8473021234bc621842b09d5026e4eb83e90b4a236c04d83b50876273204dc9d7202a252c1f48fbf1372236c084886d05de0c2c4ce8117013609f40ab823d016626aa04dc9d707d2169480a894b0136274423382ef0662182c00a8ed086633efc4dc88db13ae40544a5810910da06bc4d591b906623fda1f4c3bd11b5055e0ab827c87a3352c2e8423d82b221b40ab823c877b10fc00d428785022702142c287018206ac5ad83390e2e0a1435890c68477141c11d91051b590a0e7a289e90506224a1c5c1e904b9057e09d85ff02bd0e260e2825c870317cc00d437988ea2a3a081c30f0c3503de07b810286bb06ac056844485030a0480a828108c2320c2378871036e275c8f589bd00360b441ac42818502187a1acc0cd13950a062388280861b00543ef428188c6252414085a501350a06230801b117606e44a5894310ae251c131c301019909268da821d042232120f4c4f5038b25a40f4831103d20f440bd81750916197c32e90f7016a007c12481c506a24932124c2bd22d507a60f4817b21ed07a60bd81b9016a05d40b7801f02f6011418b82b7215e0c340f49168838b007c02281c521c9008e00e802282370bf408d41f58cf23e220cdc00d0335075e3098248838f19f41c041bb807a06ea05fc1a9017d064633e858c82d7153c219404d838e0132038c0710f81058631c81d4823706c40c8410789a210d207cc01f1709022e497828f122501fe6a6807f06b1006e7df88b5138603e443789bb011627544ec85470036272207cc08b137623740d889d513b2151c33e92571392185c2b7879d0f12286c08c89d28117275443780150fbe274c04586c10e8618c44e4408ba02a) (ReplayFast.packedGroup 6 0x411c7c08ff2817f07e40a640bb80920eac05d80491cae37e47618211002a3b142b383731d860e845be8eba81770e9c024c0eb18f202fc65483a5162202fc654804918aa011c39a81b5196632dc2f985d305d101260da8cb3009202fc6548735017e32a41cc8cab17261b6434884c70dd632da024c0bb017e32a4024804307321ebc65540bf817e03ae00a8cb4817f02fc2088cb0817f02fc07587bb195a0f2c20440bf86fe02fa075c37f017e32a402180eb083e32c2075cca908120f2c65686ed195e100c65440bf8a7e349420440bb8ace324a01bc159006d02860508a450876000a054c5130b710286001834f0142000c054808d017e049c2e3810920b243b41858a2f052e1f1c8678a4c81530284093889900ce000c0d780a90d0a2cd46039187070a16440b2830f0176290c5598a4881530ed452540a180060284075834e8143000c521843f1496285c08b8899035e080c05d89b100ce01745248f5115660b0c356838509fe1aec1d6921d0fa62db40508793021202a404642c3913229244d88e9b0586292c1ad87aa8587000c161889901762bec52442c38f8622a424c802a834b030c0d242ab81a22ef214dc1ab073509f602d81b4803f004400f427989b245220cdc019033509d601288b4848b18d4221420985560b9a05dc0bb113107fe268842e83e7151c48b41a399f237c46f38abb1bd105c67bb8286823b16ec14d40ff9bea345c7518b93006a2f7436b86df0db239f4346869f0d220e641d38e890f66328a07cc991215209da078cfbf04f90096012912b04f900960788015004a0e2408e80ff01f203c418582c502af44ec3d8411d81fe00942da83b923b103fe8958015031e03c402d8025202a03e400a830b0102097415e898b0b3e0ae41d680b704ae059c7a7824506420f1c13c895103463ab409087cf01fd009608e8025225603c42a5808105aa04bc0b1402581e20054520830b023a44ac07c88590cfe16940128ed10e06437c2b486051ec2055c343411d81f203c400a842b0239055e7a784ef094605c41af8c06823b2b3c01040f981e20c2c1d2912b01e2005401282f7148201741cc80f9013a1bcc0238e3f0c461cd42bd40f9802a009417b825d088217fc015867506fe005417780a700ce0e2c140854707e60f845b683350e760b144cc86fd052e44ec08e923f136a0a3c43540f181e230d407c8685123e1aa41e740f99f8603c607c815701e20aec21580150de607fc0adc38d159d055e0ab81f3058d055e07c815709a217942cf8167103e095c16b8bfa82af1a143f085f102b609d207cc0f9058613442cf8157023e207a07cc2cf225610ac37982c109a2167c0ab816701f2207c0cf881306a208d402e8208859f1694160420982020064104844a83ff17c44a841d783ae227414588ae83af0a241468a5681df085c2ab907b01dd06ee13588288373005480a8145202a06ec59d868116da0ae42d2805b075a158422982cf0c6e06e42458197072e08b418b41bba02a075a011c3050046094a01dc3bb037600ea0ebc01504ae075c59d85a50b4216a402d8015012e18041b586370c7a0b2c1a985c7048a07fc7df831686d7025c8ba81d7057216942d085a900b60ecc83b8fbf06d608b440443b3802a1a04323436b8bea0c9c18b41d7857216842d48fd70d26075c0ce836b175202f20ffc1451eee095c128822c8047085c0ff83b2803f007c01140bd803e02f20a9c01f02a50d4600f835087bb007c7164367803e0d9a1ebc01f215d0cee00f833a824b007c092436b803e0daa1e7c01f0c7d029600f80a485cf007c17343c3803e15d21dec01f1c390d7e00f835e86a7007c1a943b9803e183a1dbc01f16310e0600f8a9486c3007c4ab40df803e037a175c01f0c190a7600f88388537007c8724299803e20b212ac01f04a9092e00f824a8507007c4084277803e12da11cc05b074a0cfa10fc163043e02520bfc12f000504ae72b8de70426325a03dc29900f624ea067c01504720da4045812b0f26033c0bf412b82564712045ca5901660a3c541808b08722daa095ce611cae1efc1ea8fa11f22397423b8700816702cc095419986420b2c226847e82c70bac0cc8095097609dc65c816318ae32542b38c7b04221c6c36c869107320a7465d4277992a058c62b806707b20baa0b1c0151986325413b8cbf00ce058c65c83cb197a1eec776416384ee32fc1be8b6d02f6058c6624277802a330c0cc8095192a159c63d821104ee32e403383cf050232f4119839905060d8465d4277992a00541dc8cc2833306641d28cb900b6105c66241998de60e9465c841904ee0b54662804508220aec65f8199017109de20b8cb882af055c278827682af055c14d42eb802a330a0c0c1b7029611e40c290d1030106160c1818124d6178417540d181a2005470540d1a126061470380d11b85087e10e902e830b2db4706858f02c7106c16a40d189b2104c7064095802a3bec0c283e9074e33040c280a7002a3bec0b187931dfa130c1eb809500aa382473580d10f6d058e00a8efb043e058c16a80290b85058e16a8185014e005477d81631ded06160c28eb51a560e0414183b702fa48aa1dbc3ed1a550e0600a8efb043f009c1eb418587ae0edc10f8ee507b20ef4695416382c606141ee421f876e0e9c66083991dd6015410f82d522ae382210fc21f0786)))) (q (q (q (ReplayFast.packedGroup 6 0x2263cc810f07b900de03680bb098a01740fc837f006e41445ee8ecb1a422e9468f4037808201b405d837f1bf603a467d80df22ba022401b40af874a0312054c0a717ba0f640d1406580120192039c009002a2c3a016c073005a02a480a810101fa071c0d880af11722a2453d8a811ea21f5c35582ef05e61d0c516863103022a1a07ec101015200540a7807301f902be08080ff202a01cc21e80af116504060549015002a01cc0168fbf1272246c42a893b0cfa06cc49687710ffa1f5c46f84ff05de0bd447f8fa906ce0e3448640ff80e600b47df80a9202a03fc49c891b10aa24ec496867d15da1f5c1c282f5166a23fa07fc0a9202a00540a78073005a03f40e3843f11722a245408aed0fae0e141798b35145903f67df80a9202a299445280a114aa06bc0048f510d561d0c318901314c211e453840afa02a00b40e380a906021f5c91a4073805a3efc054901502b202bc0048015029e29ec0508003115a29e40d8830100ea0db40398a6d0e261c3c061845d0f861bf47cc820b0a06199c549843d14e61b9c1589009144d02be036802d1f7e02a480a80af14f6028400188ad14f206c41808a6d08ba2b9c3e140af802a01b407e843f1f7e405449c891b10aa24b406682ef015e0b4207ec0a900da00b47df901511722a24533893b150201d4066801b05de38cc1c68228805b3efc05481b7202a172c34280150916461c00e80ff005a03f408d806d0142000c4568a7914da01d44e2851d02060eb4670838508b903f60048003115a123c03a8315138900b6016800902fd00b6016810100da04dc0508003115a29e453681b104e604b403a845d01fa1f0a09bc12f02a103fe3429187036e122c00e80151f7e02a480a80ff033e002409b419f814222b43d58a7914da1ff43eb84ff05de247c670413782a204dc02e8419192d054649a892d0832402a09bc131062a1efa07fc685230e06dc245801d002a3efc054901501fe002408dc3ff02f6002a07fc0a1000622b43d58a7914da046c3eb89c502063382057c257202a08a412e838d026e0b1a054cfbf01fe40540ed82f7015e024c05440af836e10ac08781dd0cbe122c2c786f28153405405740938d0a0c5405482c701260eda057c0af02a20a3c21f885482a310fc49c40ff80ce40544528a6503b60bdc52a815108c211e453080ff0c6228843a281e10eb20dec5b3821282a340540ed82f7201e03fc5108309216d03fe80a891b022e0d2453288a500ce06bc0ed82f714aa156406180ff08c211e4530863107621d143a587390282084c1bd8241033e054483081e3050e46bc0538a1d04ad03fe80a8a6514aa156403381db201e19c432d86851e9616d405782130b621934530801520560d0412b40538192107c029407f802a01562a3814e806b0e041e740298c8211dc22f4009801200540a7400980120e94076802905ae33e40768265006a0e9c6294035842e00bc1cc8f731a1900a6004807f05ae12ec1e98055006a03fc10b85570dae1b7c36c868d0d3e1a443d981ef00520e6474084051d1107be1cc8e7e81ff0f4c03f80ff03de0e9c0148c9881ff00241d280ed05ae12ec29f840501fd07be1d38c9a80ab0f4c004807f00aa11f46fa4055805237aa004c07f223e1e4c1d280ed05ae00246a88ce718c60f4c2ab8d770dae0e64014868d1aea491c6bc400980fe1cd4008911f074a03b416b84bb080e0b9c0f783d305d200240148c9b00aa04bc10b855280130f4c0048c9900aa0802174cded17e637aa173c3a501da0b9c1cc8d0c85cf01fc39a801107a60e647408bf31cfd07be62981ef19f10b5e16b83a500fe009c0148e930f26101c6be42d7874a01fc01380291d261014750407f874a01fc076cb6d018901fe29f80ed19f201fc1cc8d0d05ae1e4c67383a703de314a16bc0ed0732343429f807f074e314c13284e117d633e2076c3db1bde3a641cc8e8305ce0b5c2e983a701d90b9e3c983a7193a35ec29e40c585ce011c00a81b507320e9c1c180c505d2106c75042e9883637d465181ef1d110b9e1d385f31cc62c4417442d79a2e0f6c74e40ff9d4203fc1d3857a842728d444b828f147d07ce0f9891a839f0c6c2a382d11275058622a816112e20a2442f4161851a0a2c42d414f82c239ec0a783a7194105866f9814f194200f40b08e6107563a7c1b285db1ee60e847434161882e3a8c15e81ce829f053c6f98e9f04260b5c0b08ea285af084c3c981ce8427084c0a78df300da02742584213839e0b5c3c98ea3029e37cc74f81618ba60e6483e8e86829f053c1d282d6829f0e9427f81cf073e3a1c0b082131cc206d41d28e7b09fe0e7c7438161042639846f98b570e461b8402d8ea3029e3452109c2131be5073e6bf832105ce00e46f983a51d3e328429e81ce85cf00e419841cf87323a1a01ccd7f069e3a7c173839d1d0e138401c8e61061e37ca01ccd7f00ba0d3c74f82e7073a3a1c0fc856b1be638f401c81cf1ee610e443142e785ce39ea1a7c3a90643106473d430f8072176c5c342d79cf60b5c173c4191afd0b5e16b81d100ca3ddc21042d79cf60ffc587841708063a8c5d28e9482c33a7c73d8161082e3a8a0b0c05500b6398409a8459099a37ca004c00907a60582167c19503790b0e24280ba84070d4416341b5838a05960228ace800b138c002414d8e2e1c3c3a48f9901d7) (ReplayFast.packedGroup 6 0x21e288851709f207041f7849080bf046c05d404394ca229474d8a548027004c05d861d002602ec02f8385001e041421f8673010a245c0f980d4802704040848015002e021c08385bb00260484871810b00be0e4c1cf804306ea072c1df83b68213134c39a921c80bf005c043810700be04040078015166a0474897811b04ea02ec34283f5022a065c093848b05de042c91f8461002a03ec226814f1fc60d1c0948547114225c45288a3112ce01d408480c302761b1a094c8a512ea295451a80750212030c09d813e824f003c0a78e3303e5046e08d80fa823b438c1f883bc802f040408380fb001a005c1ca811d0176046e21f80850a96245c46180cb1221043e45280cb14a9040608089170876295a080c101001e042c087843b14b5043e080802500fd042e012800f002a07cc0a74101801e02ec00a80fb021604042a3814f03ae10f42a5410b922e10f452b410788f203ec87b9187017619c432d902b075e10fc042854b122e2444282823c820b10fc48d4101a306246a07dc8d5087e03ea07fc5fd034903f649e82ca81f7006c07d835b137903ee00a8275005601544d840c7818e1862075c1ab03520212073c3790f121e8c80c40d59b9e2442067c56f018f04643c440a5801e24ea042c00f10aa3efc0018851014a213c042883d108e0ce481a884a814b21440078855014a2104042883d019e211c19c80c6819f21448958e2310a60c1c41f81f501ce210a063c21b17350296052800f10a9029642880030a8e19d4042883d002a031c42585591656211419b834b014a1e6c3d088530e0a04143c285b109fa0c8c2d688430a0a0a5c09382ed03c220fa063c003018e2cac42240c7802a02cc052c085107a0cdc428834b0f461b2433a854708ea3d3411a912b108e2adc57840858006214400788550a8e3efc06a8685010a11bc06780eb0b7621148c385ff0696213c3d1879b018e0504386870507ce0c948708c07052a08d41d783610222029206ac85310a2000c2a38675019e03ac7a388450f361e843c2884b0ab213f42e78104810b214410d884d019e211c42880fb01fa1654425855901aa40dc042854a81ab0bbc07e8595109a03ec34280cf108e13b406a9187004a098442740fd909a03ec34280eb108a17fc06788510cea18ac3d1870d2486461c42740fb8872214a075c387019e211c4288841046e000c2a3846f01d6213c259884a81d711e473440cf802a211c19a884510a2000c067805481d3052486d86650f5a0ab41209061233e02dc77740cf870e08da063c8510cea211c067883d0bfa09340c4813902821de41968845046e152c177824106f64184859819b20ea0794063888b076e0f5c16340cf867204f412640cb85363e2c797406f90ee000a019c0c30ab219f414781b3068a1c5c38787150d621d243c28f5107ca15bc03784e10a8a150485c850b0bf21dbc019868d0b660e3a05ec24721c5012601b804880fb109c07b827f04e20c7a021d21d0ac100fe2ac89be805300241ff400f802a00a4007858f04b900a601480e9001e00fc014801509121a0480a82c5086e437c3798adb03420b6c166403f801e11dc3d88591058900a6163800f202a19041e6800f08ee00fc8f180430b4218dc01485a50c820da42448681202a0d5c06780bd0f3a371c03e8b3b15b604a415f80fd056a09641148a4103ed02f62d2803f019e010c1b482bf054e405400786410b4a00a423b91e306ae11846e3807d014e04c420c840714b2022c0838f050762231c4838a19126501f669c8c50807f010c1b4800f08ee40541ab807d20aa00a42d2864100c6257408581090b4a222c21282bf0b220fac6e38305017a00fc0b586d7053e08dc346829b0d563e643a180ea80fb00a43208ecb15b622543194043a02a003c1b480fb05aa010c01485a50c8211dc03e80cb074e2db40ec82bf11821644304879d1ed6135a065c5a50086003c16a807d202a0da407d85a10c6e00a432084770a6e33bc59d8adb000e225484182150a0e1b7438580cb1ed6051434082590ac1032e02f82bf15b6062c15a879d1116018c18c8a411fc6371c061833d053e45d40e680ca80fb0da480a81bd00fa383a07dc2d50086168401485a50c820e940ff833b01f60b3c70740fb8446002a007c0150c9203fc00a908b0d02191c3248101202a003c897903f0489003e3408369002a422c32387df0c92040480a811b04b617bc83b800f0e6a03ec087411b8d0200543238607211604048ed410f86ae089a080c01502021a0480a86490c8e181c2d480bd021e046c56d84f5057e3ff40f682088237096c087c6490b521a04323908d0b26040480a825d0486181456d903f057e3ff42fa90b48203005432480ff8372097207ec26d22e903a60dc86f281bf437405040bb817628cc53188a31496037c4b9835d061a299a06fc8a3123206bc531901514ce292c06f89f5029611e40db818324d6491405b896908d6254206fc7f5014e1e1a05dc1550c2a02ec86d8f3e8177298c05d8a671496055430a88a3165627d42ad80c115ea1e047cc8267046a0cba05dc1551ef23d047e640419d8e4094699403780da02ec1bf80150586105c20880371db61ee47018ed700da02ec0bb8e3b03f22f74693403780da02ec201841105860dfc00a805d03f2020c01b8e011daa3b3c03b8e3b174a3b2a01bc0370082)) (q (ReplayFast.packedGroup 6 0x44007802b066a461c01989a51352031c4d340338036004c00a8011002e00ac0a480e917b642a4004803504ae0bbc2fd402d805a004e00b801b004a015400881b1001e00ac019901b0e2e004c4a780751389004e00880550362006c01280170066019404685cb036201943f6802b007e004a032c02b050202aa019c0330036009402a80110362003c0158941048201bc0328339011a24fc1798617128d019600d800f128200cc120806f002e004401589c505e20d62019c0170036009401580110cfa003c00480c10066250403e894f138a02b422b8b6305e21aac7cc806480fb0094008802b067201fc0464033802e002400d802500aa00440d8800f0056406c38b87150f0a00cc0158af500ea253a019c00f138a00cc046407585022a3a019c01b0012005c015801100aa06c4012901b0e1e3e647dd81bf0ab6172c009c02b00261fbc0d8901b006626fa00bc01b002a003c01280168037006c21f805480cb0194037c2a70e0e06741944065846a09047dd800880ab3efc00a854b001e0dc40a74009801201547118065012e27d421f88e500cb019403e809711dd019603e806500120154042806f00ea024406688e880eb0d5403e8085015e166404b806500120154177829f030223ac23283fd066a01d2037c07d010a003c03740af801e23c403ec07d001e27fc03e800f1102019404b8a0f04c6280a03ec065015e025c03e8877087e27f203ec07d087e0194057828f0362025c1aa800900aa256450481b7029611e4922878724d602d44b481c513fa095411781810a8e13fc14f878a80fb0194057828f012e0d5421f895900fa0a7c0a387150f0a280430c89fc80fb025c032828f0012015418480b9140e02ec03ac07500f902ee1e892428173002402a830900ca0a3c8348f6f00fa0a5c19a81870ba102be04b843f10fd01be0378064806700cc54540978012015408186850a3a0c547e181f0811f00cc151406591da023c0048055062a002402a80650c36277a032c8ed05e6002402a851d006e01242768c89045e01943c98aaa811f10fc505407d9f7e01f44f588e313d221d44f189e504c6279a03ec00900aa44ac00789ed062a238c43a89e30366077c4f489e50a8e11bc03e89db05e6045c6238ddd0e261c4432b86530dfa1dfc1698827052e2b2a03ec0090206015203ac2a722ce1ffc09183d6801307e47df8011001e023c004807d00ea01be478806f117901d6078800f002a053c0478009002201f40d98055032201d438b86b11ea227e42a390e912b5023e004801100fa06cc02a80f1005a00540a785470006064403a87170d623d444fc4009801e004403e81b300aa03c44fd8a0d002a002433b814f00ba23b417e807506c6325c38b83d924ed01f6078887d10f200540a78547001e220202ac00f132e03c4015801500aa264a03cc6f3085602e400a8073094e1bcc0bd9015246e3f2400e84a9005901ce00a807d085601cc2f88079095a38bc12b825d1792080c5674079802a01e412e4073802a01ca03ec2c7011e054a03cc381011e0054215807900fa095c04b8acf071a20d2047c01504ae021e1e082c680f30e0400a8079023e095a03ec517002a16dc2de85df053a01e61488b1c80e7054c1e0825680cb04d403c405f810a23d414788fa80870a24147802a80530bbc2a181e10461008e1208966803b0044177801d06361e74181828f00460444379816f016a10844b48175030a0a0c17285c1057602bc079402385de004418d8303051e005480a805d029e38cc0e791b0803b0bbc3ce8f6f0552005459a839507ba097200bc2b3029d004e33a854708ea039a008c0a1002e06dc0098011001e005407d801d114229945288a5d0902245c18d8469076201d4024831700ba008c078825d0de231fc66a825703f605cc2148c8c80470ec453288a11ea2037435589f30eae023c3618a30803b004c008800f01f6008c00e80290086246a014c00f0022004c011801d01f6151c2b687890052226c08c889e8053003c00880130046007407d80290c862452014c00f0022004c011801d01f6151c2b687830efe17f423485990c490076533824914be294c33a80ce802f004c008800f01f60a8400b8023003a00a45338a5f114603fc5294029821e151c2b687890d921ac4386873f005202b406581ab01b60f84527818d088e10340b440299136201444f402381f609d417b828d0a0a226c224889e802f0a84450897114ca294452e8a63015a06ac33980c3100a04f41d8875b0eba1d843c886af0e7a1d1c365829b01ae0f7c1f1816d0432087432b86230bb9004e0098017001e005401280111f4211fc032401d92e225d44b680c712dd005e008801709121a140128015003a00a200bc02500e5004e00a80250d0a00440db90f7003a00a400880fb036e1a1400990f7003a005c03e802502f601740048aab0045005e012801501f60eac1d2802902f60cfc8f1805b229e04aa009c015004a1a1400885bb074600a42dd80110d0a0e8c0078015004a01740a7806503e611fc032800902f60c7400540118202041c02f8011243a169c080810700be004490e85bb24c61a1400b801308620fbc248837703320c2c30891eb032e070a009c011063e03ea008c101020e017c2dd8685004a004c0088017002a03ec1d585170a220bac0ea8087074a081411290c30471) (ReplayFast.packedGroup 6 0x97c92640779a3a002203ac001060901c60008d3e80df3f74004406b80021a3a034ca410011019612f887280c7097c11b405f84be3cfa02bc001184501560008be880a300046f8404f8002376a026c0011bfd012e0008e16808b00046f3404380023802020c0011aa100fe0008dee807b00046f0403b8002379201cc0011bc500ce0008df48063000467c402f800237a2015c0011ab9009e0008dea802f00046f6400b806e0024007818b11162574020828501bd001e18a801280070aac000c0150002002c0018017000300bc177800700020e2c015820f004e09f41624027805e019c0008211013a0744013402f8056001c000838b04ba0b1402d802f01da1064064402f800214b2015c00b0025008e008816100860a2c1998892802f001c160400b802a002c00b825d000208a4010c04502b5005e0058007057d002e00a838b0016005400b81f90042205436b86e900620c2418a80010046016c11683ad16de371c37981b90e023e44015841904be00540a7831506220b546df808b08b62904216826b07f64602015c41903d5008e0058031002a0caa010c00b00620c24188801503f2001c0008ccf1d5600bc0e486df0d6e1bcc0da8daf1dce0b1402d81b9045a2dbc097810d02b20dba00bc015002e002e00581e90041002e01881f9000200ec8c986df0e420084005802300662d5c1e58419006200046378c6b0dda094a011c00b004207e400080310076464c36c86910dae1bd42638309002a001c6348ca501c600e402d8ccd02c6008c6658c97045a159c33082571e82331c29186830a12137424a81f7054a097c19a8292804700c4000800b082a31a2005c02103f20c54011803900b6002c0dc8077004e026438083c48017008c20c802300720c5401081f9000200c401d91930dbe1c845a981b920661c0400a805b045a1b6434884c706120b5401e866103ee097c7c8800b039a12340778293148210fc015403d9f2207aa01cc007058900ce36f872107aa2d5a011c0070046016c1624023804607e400080310076464c36f869f0d6e0c2418a8311002a001c09780331d52043420d81591e3a10542038f151e1e025438f8f0101ea11ec07e836e8067008c09780850042029c0fc8001006200ec8c986d90d221b7c34f84c706120c5418880150266013c028807101d608b40198b6f0ace017c5b580d30dca29040778909069216c426f815e806739945d180b0804700840fc8001006200ec8c986d90d221b5c37a84c7062200540038d83058a0b5402d8dad0daa36941168d7301ea01a42b386e504be0c9c12b802301de125414983dd066a03841524021804200c600a838b0de6001c5b682c4805b2db42c782c4800f000400383a5005a00cc0168007074a000400a82b7057200c4009857b0de60314078820f04220d34520913b081e336a01ac031062d00ce5888012805b001c1d2800104661bcc0238015056e08b416c801906fa1acc756849f17ca06dc026401984ae3ddc02383cd0cc205e400c8d1d04a100ae19a890880330ab405e400d8ace00aa003c007001a006415c82b7067d00660fc800116220814278802d002a3ddc12e8257003206b47ca4019a07e0b1a006c013001a0ae400a800706120adc5208156801b003400380010452079400c858709a200548f3827680330b1c00380010452078c00c400d8026001c000822d03ca08cc15c801509b6003415b91b702ad0036157827702ce093c4cd9074800f001c15c82b7001a03c47dc403185b2006a006c007002a0ae415b8309001a095c28a851b0eca1ec2006c0011f35001e0068007005b00040018013058e00b41024007801a001c0008229005b00541c64007800208cc163801509a208a4278800d009600b4003809f04ad00b617182e105320f0c05a8206801b003400a81650de500360068003058d0036000800d057608cc11484f10b0e134413b801504ae021c0079236801b0004119822909e200b40fb800d01c900b616380010452079c00cc01502e1001e0fb80f900324782001c0010026081458884d100e63fba000c0010006001600a838a8007000400a87dd00260eac115838d028900061d380010fba004c1888221010200541d5823b0dae1b8c04183a100061bcc241815907ba05f4070800522f2097c0458425005a00f420c8007006207341e5849b175e3922018cd690da636d2016c23b0dae1a342d18143005a01ac21f86b480071f74009823b0dae1b8c346822105de019c050800300ee00fc05f80350066311c016843d029900162d187dd007200c400580270d6a001421f8b88807f08843ee806700ee02fc73880571c6900d63ee8077044200c405f8baf1c6900ce03b8e710da638d2000c3a70fba0eac00a8369001e01b40248013010619b401a803f0742000401e84190066062c0208547029e37446da85db1ef500ce1b4800f002a2cd4820808b0012053c1ec83cb0065000600a85a3001e01540458425166a062c02085471e363c0c2ed800080ab00c473883c91cf100fe033800300ee04c46b9403581262002019ca5900f602cc0e381b31732151c01980a3066a2a0c0ca89048067222c0518062805b0e445c0401b863e004a00bc067029d004e7df8055005600440d8801b004a005c016801300ca406c38a8785004a172c01587ed0fde023c4df4013805a004c00d8685004a))) (q (q (ReplayFast.packedGroup 4 0x540a780510cd201a41c680130bb601bc004888b0686257403683a70742011401780a9224600c406c876f0ee61dac35586e90ef6009c382815d05f24172002c001002a0014006806f0012062c04383a702622dac2ed841900950036009801105fa152a002c00105de000c334804100260b1c0358095083209e40224001802a000400640038456006a000c005001e0054014801905721bcc12b8b6d004607e47bb8067000602dc0db92450bde000402a8487006615ac1d08035011e01d201ac06701161094049805708321b9c0274033836e08b4555900300c2092a001c0150052024400180692301008e009805d062e027c18f821f069a0b7416f808d00a60fec011801280330b1401a8309012e0054014826f04ba011c04c82c504ae0064324809100d201dc0db9180805300e40148045006e0af420b8032806f00a4016c04508320102014c029202a0df43794029802a053c01482b90de61c0413c84d9005a3ddc01d8047024a00fc313807a80530314379400d809200dc01c8043009a1fec119800c8047063c011400b84be002a004c0290011027e12f80f0813b06ec00440018002420a04cc00101a1025e000823e812b0c9c00440938002069a048c25f22f1023e12f80f6811b10740044087800207f2042c0010c9501fe12f825080fb) (ReplayFast.packedGroup 3 0x240008015041a0972004c001002a0c5412e802501d90016031809c800300041778005001a0024031805f05f6021403282bb1ede01f2004c00100a200342ed800505de000c0e98009046601b400a81f908560e348ae918b002e00f400582c91ede15340598a590dee1a4402c848c80170bbc005400d80020014177800303a60024119806d001a018c02f81310bb600aa006c2ef0006074c02880410bb604c448c893700b2214a004c0130022007404d809f06360c0c17e82ff014a156c06087db04f5001600082ef002a00142158003001e00340378009071a222c0c5828f0742044c00f8a58801f00041778003000a)) (q (ReplayFast.packedGroup 2 0x1c1148078800f000c16082c703261bca002c2bf00e2161c0024003802a0e2c000805b074a025a000cfbf00020054004800b0856001c001900301120972005c00b0006005412b8009000219a47bb82c7057e262c009859f23f209a40418313013a0aa403f400b80120004003c00701020c2c18a8c3a8013) (ReplayFast.packedGroup 1 0x7df800107560054000800300e61bcc00384d10a66004c114802100060004039800709a214cc0098229002a095c1d280050059001e0008003058e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26319 : (runProg 6 (evenMask 217) (s26319,get4 s26319 0) p26319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h42 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u106 := (R u42 Z2136 42)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4366,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,(R Z5486 u103 103),Z974,Z974⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6563,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u63 Z3136 63),(R Z7236 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4812 u72 72),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1189,(R Z5837 u103 103),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6760 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7533 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z459,(R Z4991 u76 76),Z459,Z459⟩,⟨Z1413,Z6089,Z1413,Z1413⟩,⟨Z2652,(R Z6916 u82 82),Z2652,Z2652⟩,⟨Z3579,Z7738,Z3579,Z3579⟩⟩,⟨⟨(R Z720 u94 94),(R Z5164 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1735 u36 36),Z6278,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2940 113),(R Z7094 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4620 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z5607,Z1004,Z1004⟩,⟨(R u42 Z2155 42),Z6615,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3194,(R Z7263 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4856 u72 72) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1257 u26 26),Z5966,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2528 113),(R Z6804 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7565 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5024 u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,Z6131,Z1468,Z1468⟩,⟨Z2700,Z6978,Z2700,Z2700⟩,⟨Z3639,Z7774,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z749 79),Z5246,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6358 u88 88) u94 94),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u90 Z2998 90),(R Z7126 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4736 u72 72) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1051 86),Z5707,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6699,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3220,Z7340,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z308 15),(R Z4909 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z6007,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u49 Z2545 49),(R Z6836 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),Z5061,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z6178 u82 82) u88 88),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2755,Z7014,Z2755,Z2755⟩,Z3679⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5282 u102 102) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1918 u102 102) u103 103),Z6418,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 Z3057 127),Z7151,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4766 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z5746,Z1130,Z1130⟩,⟨Z2348,(R Z6731 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7510 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,(R Z4953 u76 76),Z406,Z406⟩,⟨Z1381,Z6043,Z1381,Z1381⟩,⟨(R u49 Z2597 49),Z6881,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R Z7691 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z689,Z5125,Z689,Z689⟩,⟨Z1630,(R Z6223 u82 82),Z1630,Z1630⟩,⟨(R u127 Z2850 127),(R Z7052 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3741⟩,⟨⟨Z948,Z5441,Z948,Z948⟩,⟨(R Z1950 u40 40),(R Z6494 u94 94),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3101,(R (R Z7202 u82 82) u88 88),Z3101,Z3101⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4492,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,Z5501,Z978,Z978⟩,⟨(R u42 Z2141 42),Z6571,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3153 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z194,(R (R Z4835 u72 72) u120 120),Z194,Z194⟩,⟨Z1199,(R Z5872 u120 120),Z1199,Z1199⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6765 u88 88),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7538 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4999 u76 76) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u90 Z1422 90),Z6099,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2670 u36 36),(R (R Z6948 u88 88) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3595,Z7745,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z726 15),(R Z5190 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),Z6290,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2952 113),Z7110,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3831⟩⟩,⟨⟨⟨Z35,(R Z4648 u103 103),Z35,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5630 u103 103),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u44 Z2198 44),Z6623,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3198,(R Z7282 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z249,(R (R (R Z4873 u72 72) u102 102) u120 120),Z249,Z249⟩,⟨(R u90 Z1264 90),Z5978,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2532 113),Z6819,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7594,Z3380,Z3380⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5030 u76 76) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),Z6139,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2719 49),(R Z6982 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,Z7806,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z759 15),Z5253,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1860 100),(R Z6366 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u90 Z3009 90),Z7131,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4742 u72 72) u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1058 86),(R (R Z5722 u102 102) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,Z6707,Z2319,Z2319⟩,⟨(R Z3228 u94 94),Z7362,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4918 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z6019,Z1341,Z1341⟩,⟨(R u49 Z2549 49),Z6842,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7663,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z647 79),Z5068,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6191 u82 82) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2775 u22 22),Z7031,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3686⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5290 u103 103),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1929,Z6446,Z1929,Z1929⟩,⟨Z3068,Z7162,Z3068,Z3068⟩,(R (R Z4085 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4775 u72 72) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z5791 u102 102) u103 103),Z1154,Z1154⟩,⟨Z2356,Z6738,Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R (R Z7518 u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4958 u76 76) u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1390,Z6055,Z1390,Z1390⟩,⟨(R u49 Z2610 49),Z6889,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7696 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z693,Z5136,Z693,Z693⟩,⟨(R Z1655 u94 94),(R Z6231 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2877,Z7066,Z2877,Z2877⟩,Z3767⟩,⟨⟨Z952,(R Z5451 u120 120),Z952,Z952⟩,⟨(R u42 Z2084 42),(R Z6522 u94 94),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3112,(R (R Z7206 u82 82) u88 88),Z3112,Z3112⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z5587,Z983,Z983⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6587,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u127 Z3164 127),(R Z7249 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4840 u72 72) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1203 u22 22),Z5919,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u49 Z2511 49),Z6778,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7545 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5004 u76 76) u103 103),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1431 90),Z6110,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u100 Z2681 100),(R Z6955 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3615,Z7757,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z735 15),Z5211,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z6311,Z1791,Z1791⟩,⟨(R u113 Z2958 113),Z7116,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z5660 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6662,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3202,(R Z7291 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R Z270 u22 22),(R Z4892 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1271 90),(R Z5987 u94 94),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2536 113),Z6825,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R Z7633 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u44 Z581 44),(R Z5046 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1499,Z6158,Z1499,Z1499⟩,⟨(R u113 Z2733 113),Z6995,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,Z7816,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z764 15),(R Z5259 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,(R Z6390 u88 88),Z1873,Z1873⟩,⟨(R u63 Z3025 63),Z7136,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1075,(R (R Z5729 u103 103) u120 120),Z1075,Z1075⟩,⟨Z2329,(R Z6714 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3237 63),Z7450,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z365,(R Z4924 u76 76),Z365,Z365⟩,⟨Z1362,Z6027,Z1362,Z1362⟩,⟨(R u113 Z2569 113),Z6847,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,Z7677,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z658 79),Z5090,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2797 86),(R (R Z7039 u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3706⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5304 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1933,Z6458,Z1933,Z1933⟩,⟨Z3082,Z7170,Z3082,Z3082⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨Z147,(R Z4783 u72 72),Z147,Z147⟩,⟨Z1174,(R Z5805 u102 102),Z1174,Z1174⟩,⟨(R u42 Z2366 42),Z6745,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3264,(R Z7522 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),(R Z4965 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z6066,Z1399,Z1399⟩,⟨(R u113 Z2624 113),Z6895,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3546,(R Z7711 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z704,(R Z5145 u120 120),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2884 u40 40),(R (R Z7084 u88 88) u94 94),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3794⟩,⟨⟨Z965,Z5458,Z965,Z965⟩,⟨Z2122,Z6539,Z2122,Z2122⟩,⟨(R Z3120 u108 108),(R (R Z7212 u82 82) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,(R Z5600 u103 103),Z987,Z987⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6595,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3177,(R Z7255 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4850 u72 72) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1247,Z5958,Z1247,Z1247⟩,⟨(R u49 Z2524 49),(R Z6798 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7561 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z519 15),(R Z5010 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z6122,Z1447,Z1447⟩,⟨Z2688,Z6968,Z2688,Z2688⟩,⟨Z3619,Z7765,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z744 79),Z5236,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6338,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u42 Z2977 42),(R Z7120 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4724 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),(R Z5678 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6671,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3211,(R Z7314 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4903 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1318 90),Z5995,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2541,(R Z6829 u94 94),Z2541,Z2541⟩,⟨Z3432,(R Z7642 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z618,(R (R Z5055 u76 76) u120 120),Z618,Z618⟩,⟨Z1516,Z6166,Z1516,Z1516⟩,⟨(R u113 Z2744 113),Z7000,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7842,Z3672,Z3672⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5265 u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1894,Z6410,Z1894,Z1894⟩,⟨(R u127 Z3049 127),Z7146,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4756 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5741,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2343 u111 111),Z6721,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3247 63),(R Z7504 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4931 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1369,(R Z6035 u82 82),Z1369,Z1369⟩,⟨(R u113 Z2575 113),Z6861,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7685,Z3489,Z3489⟩⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨Z1621,(R Z6211 u82 82),Z1621,Z1621⟩,⟨(R u63 Z2814 63),(R Z7045 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩,⟨⟨Z935,Z5312,Z935,Z935⟩,⟨Z1943,Z6479,Z1943,Z1943⟩,⟨(R u44 Z3088 44),(R Z7176 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4804 u72 72) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R (R Z5815 u102 102) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 Z2378 112),(R Z6752 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3269 63),(R Z7528 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4983 u76 76) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z6071,Z1403,Z1403⟩,⟨(R u113 Z2635 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,(R Z7729 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z712,(R Z5159 u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2921 49),(R Z7089 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩,⟨⟨Z970,(R (R Z5473 u102 102) u103 103),Z970,Z970⟩,⟨(R Z2131 u106 106),Z6555,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3125 63),(R Z7228 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z975,(R Z5487 u103 103),Z975,Z975⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6566,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u63 Z3140 63),(R Z7237 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4826 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1190,(R Z5860 u120 120),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6761 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7535 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z460,(R (R Z4993 u76 76) u102 102),Z460,Z460⟩,⟨Z1414,Z6090,Z1414,Z1414⟩,⟨Z2658,Z6929,Z2658,Z2658⟩,⟨Z3585,Z7739,Z3585,Z3585⟩⟩,⟨⟨(R Z721 u94 94),(R Z5167 u103 103),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6279,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2943 113),Z7097,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4628 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R Z5622 u102 102) u120 120),Z1005,Z1005⟩,⟨(R u42 Z2156 42),Z6618,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3195,(R Z7268 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z239 65),(R Z4857 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),Z5970,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),(R Z6805 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7566 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨(R u49 Z2706 49),Z6979,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7784,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),Z5247,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1854 100),(R Z6361 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3002,(R Z7127 u94 94),Z3002,Z3002⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4738 u72 72) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1052 86),(R (R Z5717 u102 102) u103 103),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2295,Z6702,Z2295,Z2295⟩,⟨(R Z3225 u94 94),(R Z7343 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4910 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6014,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2546 49),(R Z6837 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7649,Z3452,Z3452⟩⟩,⟨⟨Z643,Z5062,Z643,Z643⟩,⟨Z1553,(R Z6182 u82 82),Z1553,Z1553⟩,⟨Z2756,Z7024,Z2756,Z2756⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5283 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6426,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 Z3061 127),Z7159,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4769 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R Z5750 u120 120),Z1141,Z1141⟩,⟨(R u42 Z2353 42),(R Z6734 u88 88),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3253 127),(R Z7511 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4954 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z6046 u88 88),Z1382,Z1382⟩,⟨(R u49 Z2598 49),Z6882,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7693 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z690,Z5127,Z690,Z690⟩,⟨Z1631,(R Z6226 u82 82),Z1631,Z1631⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7054 u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3756⟩,⟨⟨Z949,Z5443,Z949,Z949⟩,⟨(R Z2001 u40 40),(R Z6495 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3106,(R (R Z7203 u82 82) u88 88),Z3106,Z3106⟩,(R Z4153 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4508,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5506 u120 120),Z980,Z980⟩,⟨(R u42 Z2144 42),Z6578,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3154 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4836 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R Z5887 u82 82),Z1200,Z1200⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6767,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3317,(R Z7542 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u42 Z477 42),(R Z5000 u76 76),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u90 Z1424 90),(R Z6102 u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2671 u36 36),(R Z6949 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3602,Z7746,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z728 15),(R Z5191 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u36 36),(R Z6294 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2953 113),Z7112,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5650 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2229,Z6627,Z2229,Z2229⟩,⟨Z3199,(R Z7287 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z258,(R (R Z4874 u72 72) u102 102),Z258,Z258⟩,⟨(R u90 Z1265 90),Z5982,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2533 113),Z6820,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,Z7595,Z3392,Z3392⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z5034 u76 76) u103 103),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1495 u94 94),Z6146,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2727 113),(R Z6989 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,Z7807,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R Z5255 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6370 u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z3012 u106 106),Z7133,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3882⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4743 u72 72) u76 76) u103 103),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1059 86),(R Z5723 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2326,Z6710,Z2326,Z2326⟩,⟨(R Z3229 u94 94),Z7385,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4919 u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,Z6022,Z1343,Z1343⟩,⟨(R u49 Z2550 49),Z6844,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7665,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z648 79),(R Z5070 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2776 u22 22),Z7032,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3688⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5291 u103 103),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1930,(R Z6451 u94 94),Z1930,Z1930⟩,⟨Z3071,Z7167,Z3071,Z3071⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨Z139,(R Z4778 u72 72),Z139,Z139⟩,⟨Z1167,(R (R Z5794 u102 102) u103 103),Z1167,Z1167⟩,⟨Z2357,Z6740,Z2357,Z2357⟩,⟨(R u127 Z3259 127),(R (R Z7519 u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4961 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z6059 u94 94),Z1392,Z1392⟩,⟨(R u113 Z2621 113),(R Z6890 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z7702 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z694,(R Z5139 u102 102),Z694,Z694⟩,⟨(R (R Z1656 u88 88) u94 94),Z6234,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2880 u40 40),Z7079,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3773⟩,⟨⟨Z960,Z5452,Z960,Z960⟩,⟨(R u42 Z2087 42),Z6534,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3115,(R (R Z7207 u82 82) u88 88),Z3115,Z3115⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4532,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R Z5589 u102 102),Z984,Z984⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6590,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u127 Z3165 127),(R Z7251 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4846 u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1204 u22 22),Z5943,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u49 Z2514 49),(R Z6794 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7554 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5006 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1433 90),(R Z6114 u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2682,(R Z6956 u88 88),Z2682,Z2682⟩,⟨Z3616,Z7758,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z741 15),(R Z5213 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),Z6314,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2961,Z7117,Z2961,Z2961⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4700 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5661,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6663,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3203,(R Z7308 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z272 u22 22),(R Z4893 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1280,Z5990,Z1280,Z1280⟩,⟨(R u113 Z2537 113),Z6826,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7639 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u44 Z583 44),(R Z5049 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1503,Z6159,Z1503,Z1503⟩,⟨(R u113 Z2738 113),Z6997,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7837,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z766 15),(R Z5260 u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1874,(R Z6391 u88 88),Z1874,Z1874⟩,⟨(R u63 Z3030 63),Z7142,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4749 u72 72) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),(R Z5730 u103 103),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2330,(R Z6717 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R Z7491 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z370,(R Z4925 u76 76),Z370,Z370⟩,⟨Z1364,Z6030,Z1364,Z1364⟩,⟨(R u113 Z2570 113),Z6853,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z7682,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z659 79),Z5091,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7041 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3727⟩,⟨⟨Z917,Z5305,Z917,Z917⟩,⟨Z1934,Z6463,Z1934,Z1934⟩,⟨(R u44 Z3085 44),Z7171,(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4800 u72 72),Z152,Z152⟩,⟨(R Z1176 u88 88),(R Z5806 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2367 42),Z6747,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3265 63),(R Z7523 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4979 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z6067,Z1400,Z1400⟩,⟨(R u113 Z2632 113),Z6898,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,(R Z7720 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z706,Z5146,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6250 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2885 u40 40),(R Z7085 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3795⟩,⟨⟨Z966,(R Z5461 u120 120),Z966,Z966⟩,⟨Z2125,Z6546,Z2125,Z2125⟩,⟨(R Z3121 u108 108),(R (R Z7213 u82 82) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4552,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5602,Z988,Z988⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6598,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3182,(R Z7256 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4851 u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1251,Z5959,Z1251,Z1251⟩,⟨(R u113 Z2525 113),(R Z6800 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7562 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z524 15),(R Z5011 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,Z6123,Z1452,Z1452⟩,⟨(R u100 Z2689 100),Z6972,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3620,Z7766,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z745 79),(R Z5238 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1847 100),Z6346,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2987 u26 26),(R Z7122 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1045 u22 22),(R Z5679 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6690,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3214,(R Z7317 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z300,(R Z4904 u76 76),Z300,Z300⟩,⟨(R u90 Z1324 90),Z5998,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2542 49),(R Z6830 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7643,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),(R Z5056 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6170 u82 82),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2745 113),Z7006,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3674,Z7849,Z3674,Z3674⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5266,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,Z6411,Z1896,Z1896⟩,⟨(R u127 Z3050 127),Z7148,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4757 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5742,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R Z2344 u111 111),Z6723,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3248 127),(R Z7506 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4934 u76 76) u120 120),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1370,Z6038,Z1370,Z1370⟩,⟨(R Z2593 u82 82),Z6871,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3491,Z7687,Z3491,Z3491⟩⟩,⟨⟨Z677,Z5101,Z677,Z677⟩,⟨Z1627,(R Z6218 u82 82),Z1627,Z1627⟩,⟨(R u63 Z2815 63),(R Z7047 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3737⟩,⟨⟨Z938,Z5431,Z938,Z938⟩,⟨Z1944,Z6482,Z1944,Z1944⟩,⟨(R u44 Z3091 44),(R Z7178 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4807 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R Z5816 u102 102),Z1181,Z1181⟩,⟨Z2384,(R (R Z6753 u82 82) u94 94),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z7529 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4988 u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,Z6078,Z1404,Z1404⟩,⟨(R u113 Z2636 113),(R Z6905 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7730 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z715,(R Z5160 u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6263,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2927 49),(R Z7091 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3813⟩,⟨⟨Z971,(R (R Z5478 u102 102) u120 120),Z971,Z971⟩,⟨(R Z2133 u106 106),Z6558,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3126 63),(R Z7232 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4358 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z976,(R Z5496 u120 120),Z976,Z976⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6567,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3151 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4827 u72 72),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1191,Z5862,Z1191,Z1191⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6762 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7536 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4994 u76 76) u103 103),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R Z1416 u26 26),Z6091,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2665,Z6943,Z2665,Z2665⟩,⟨Z3589,Z7742,Z3589,Z3589⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5169 u103 103) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨(R u113 Z2946 113),Z7108,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4640 u103 103) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R Z5623 u102 102),Z1006,Z1006⟩,⟨Z2189,Z6619,Z2189,Z2189⟩,⟨Z3196,(R Z7270 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z244,(R Z4858 u72 72),Z244,Z244⟩,⟨(R Z1260 u26 26),(R Z5974 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),Z6808,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7578 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5027 u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z6135,Z1471,Z1471⟩,⟨(R u49 Z2707 49),Z6980,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,Z7791,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z752 79),(R Z5249 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6362 u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u90 Z3004 90),Z7128,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4739 u72 72) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1053 86),(R Z5719 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2316,Z6703,Z2316,Z2316⟩,⟨(R Z3226 u94 94),Z7353,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4912 u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6015,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u49 Z2547 49),(R Z6838 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z7650,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),(R Z5064 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2764,Z7025,Z2764,Z2764⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5284 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6438,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 Z3062 127),Z7160,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4772 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,(R Z5751 u120 120),Z1142,Z1142⟩,⟨(R u42 Z2354 42),Z6736,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3254 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4955 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z6050,Z1388,Z1388⟩,⟨(R u49 Z2606 49),(R Z6884 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3500,(R Z7694 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z691,(R Z5129 u102 102),Z691,Z691⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6227 u82 82),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2860,Z7058,Z2860,Z2860⟩,Z3763⟩,⟨⟨Z950,(R Z5445 u102 102),Z950,Z950⟩,⟨(R Z2002 u40 40),(R Z6498 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3108,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3108,Z3108⟩,(R Z4155 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4519 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,(R Z5507 u120 120),Z981,Z981⟩,⟨(R u42 Z2145 42),Z6579,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3162 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4837 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,Z5891,Z1201,Z1201⟩,⟨(R u49 Z2509 49),Z6771,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7543 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z480 u26 26),(R Z5001 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1425,(R Z6103 u82 82),Z1425,Z1425⟩,⟨(R Z2672 u36 36),(R Z6950 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3613,Z7755,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z732 15),Z5192,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),Z6298,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2955 113),Z7114,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4684 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5652,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2230,Z6658,Z2230,Z2230⟩,⟨Z3200,(R Z7288 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z262,(R (R Z4875 u72 72) u102 102),Z262,Z262⟩,⟨(R u90 Z1267 90),Z5983,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2534 113),Z6821,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z7610,Z3394,Z3394⟩⟩,⟨⟨Z579,(R (R Z5035 u76 76) u103 103),Z579,Z579⟩,⟨(R Z1496 u94 94),Z6147,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2731 113),(R Z6991 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,Z7812,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),Z5256,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6378 u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z3018,Z7134,Z3018,Z3018⟩,Z3884⟩⟩,⟨⟨⟨Z88,(R (R Z4745 u72 72) u76 76),Z88,Z88⟩,⟨Z1063,(R Z5724 u102 102),Z1063,Z1063⟩,⟨Z2327,Z6711,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7392,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z356,(R Z4920 u76 76),Z356,Z356⟩,⟨Z1345,Z6023,Z1345,Z1345⟩,⟨(R u49 Z2551 49),Z6845,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7666,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z656 79),Z5071,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2778 u22 22),Z7034,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3697⟩,⟨⟨(R Z887 u22 22),(R Z5300 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1931,Z6454,Z1931,Z1931⟩,⟨Z3073,Z7168,Z3073,Z3073⟩,(R (R Z4087 u76 76) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z4781 u72 72) u120 120),Z141,Z141⟩,⟨Z1168,(R (R Z5795 u102 102) u103 103),Z1168,Z1168⟩,⟨Z2358,Z6742,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R Z7520 u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4963 u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z6062,Z1393,Z1393⟩,⟨(R u113 Z2622 113),Z6891,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R Z7706 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z695,(R Z5140 u103 103),Z695,Z695⟩,⟨(R Z1657 u88 88),(R Z6238 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2882 u40 40),Z7080,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3774⟩,⟨⟨Z961,Z5453,Z961,Z961⟩,⟨Z2109,Z6535,Z2109,Z2109⟩,⟨(R Z3118 u108 108),(R (R Z7209 u82 82) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4217 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5596,Z985,Z985⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6591,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u127 Z3166 127),(R Z7253 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4847 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1208 u22 22),Z5954,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u49 Z2515 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7555 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z512,(R Z5007 u76 76),Z512,Z512⟩,⟨(R u90 Z1435 90),(R Z6115 u88 88),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u100 Z2683 100),(R Z6957 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3617,Z7763,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z742 79),(R Z5219 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),Z6315,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2965,(R Z7118 u94 94),Z2965,Z2965⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5662,Z1023,Z1023⟩,⟨(R (R Z2240 u108 108) u111 111),Z6666,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3208,(R Z7310 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4901 u72 72) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1287,Z5991,Z1287,Z1287⟩,⟨(R u113 Z2538 113),Z6827,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R Z7640 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u44 Z585 44),(R Z5050 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1504,Z6162,Z1504,Z1504⟩,⟨(R u113 Z2739 113),Z6998,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,Z7839,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z787 79),Z5262,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,(R Z6398 u88 88),Z1892,Z1892⟩,⟨(R u63 Z3037 63),Z7143,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4750 u72 72) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5731 u103 103),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2338,Z6719,Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z374,(R Z4926 u76 76),Z374,Z374⟩,⟨Z1366,Z6031,Z1366,Z1366⟩,⟨(R u113 Z2572 113),Z6859,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7683,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z660 79),(R Z5093 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z6203 u82 82),Z1606,Z1606⟩,⟨Z2806,(R (R Z7042 u82 82) u94 94),Z2806,Z2806⟩,Z3732⟩,⟨⟨Z922,(R Z5310 u120 120),Z922,Z922⟩,⟨Z1941,Z6471,Z1941,Z1941⟩,⟨Z3086,Z7172,Z3086,Z3086⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4801 u72 72),Z158,Z158⟩,⟨(R Z1177 u88 88),(R Z5809 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2368,(R Z6748 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R Z7525 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4980 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z6069,Z1401,Z1401⟩,⟨(R u113 Z2633 113),Z6899,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R Z7722 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z708,Z5147,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R Z7086 u88 88),Z2912,Z2912⟩,Z3799⟩,⟨⟨Z967,Z5462,Z967,Z967⟩,⟨Z2128,Z6547,Z2128,Z2128⟩,⟨(R Z3122 u108 108),(R (R Z7214 u82 82) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4600 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z5605 u120 120),Z989,Z989⟩,⟨(R u42 Z2153 42),Z6599,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3186,(R Z7257 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z233 65),(R Z4853 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5962 u82 82),Z1254,Z1254⟩,⟨(R u113 Z2526 113),(R Z6802 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R Z7563 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5021 u76 76) u102 102) u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1454,(R Z6126 u94 94),Z1454,Z1454⟩,⟨(R u100 Z2693 100),Z6974,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3632,Z7767,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),(R Z5244 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1848 100),(R Z6350 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2992,(R Z7124 u94 94),Z2992,Z2992⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4733 u72 72) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R Z5705 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2252 44),Z6691,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3215,(R Z7318 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z302 15),(R Z4906 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1330 90),Z5999,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2543 49),(R Z6831 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7644,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z622 15),Z5058,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6171 u82 82),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2750,Z7010,Z2750,Z2750⟩,⟨Z3675,Z7850,Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5267,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z6414,Z1897,Z1897⟩,⟨(R u127 Z3051 127),Z7149,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4759 u72 72) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z5744 u120 120),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2345 u111 111),Z6728,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3249 127),(R Z7508 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4935 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1375,Z6039,Z1375,Z1375⟩,⟨Z2594,Z6873,Z2594,Z2594⟩,⟨Z3493,(R Z7688 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z683,Z5116,Z683,Z683⟩,⟨Z1628,(R Z6219 u82 82),Z1628,Z1628⟩,⟨(R u63 Z2826 63),(R Z7050 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3738⟩,⟨⟨Z939,Z5432,Z939,Z939⟩,⟨(R Z1946 u40 40),Z6486,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3093,(R Z7185 u82 82),Z3093,Z3093⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4810 u72 72) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1187,(R (R Z5829 u103 103) u120 120),Z1187,Z1187⟩,⟨(R u112 Z2390 112),(R Z6754 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3273 63),(R Z7530 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4989 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z6079,Z1411,Z1411⟩,⟨Z2645,(R (R Z6906 u82 82) u94 94),Z2645,Z2645⟩,⟨Z3575,(R Z7731 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5162 u102 102) u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2930 49),(R Z7092 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3817⟩,⟨⟨Z972,(R Z5479 u102 102),Z972,Z972⟩,⟨(R Z2134 u106 106),Z6559,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7234 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z977,Z5497,Z977,Z977⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6570,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3152 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4829 u72 72) u102 102),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1192,Z5868,Z1192,Z1192⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6763 u82 82),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u127 Z3297 127),(R Z7537 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z470,(R Z4997 u76 76),Z470,Z470⟩,⟨(R u90 Z1421 90),Z6095,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2669,(R Z6947 u88 88),Z2669,Z2669⟩,⟨Z3591,Z7744,Z3591,Z3591⟩⟩,⟨⟨(R Z723 u94 94),(R Z5171 u103 103),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1782,Z6286,Z1782,Z1782⟩,⟨(R u113 Z2947 113),Z7109,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4644 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R Z5624 u102 102),Z1016,Z1016⟩,⟨(R u44 Z2191 44),Z6622,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3197,(R Z7271 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z247,(R (R Z4870 u72 72) u102 102),Z247,Z247⟩,⟨(R u90 Z1262 90),(R Z5975 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2531 113),(R Z6818 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7582 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5028 u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,Z6138,Z1490,Z1490⟩,⟨(R u49 Z2718 49),Z6981,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3644,Z7795,Z3644,Z3644⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5250 u103 103),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6363 u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u90 Z3006 90),Z7129,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4740 u72 72) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1057 86),(R Z5720 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,Z6706,Z2318,Z2318⟩,⟨(R Z3227 u94 94),Z7359,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4916 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6018,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u49 Z2548 49),Z6840,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,Z7651,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z646 79),(R Z5065 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6190 u82 82) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2767,Z7026,Z2767,Z2767⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5289 u103 103) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z6442,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3063 127),Z7161,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4773 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1153,Z5752,Z1153,Z1153⟩,⟨(R u42 Z2355 42),(R Z6737 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3256 127),(R (R Z7514 u88 88) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4957 u76 76) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1389,Z6054,Z1389,Z1389⟩,⟨(R u49 Z2608 49),(R Z6887 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3505,(R Z7695 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z692,(R Z5135 u120 120),Z692,Z692⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6230 u82 82),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2872,Z7065,Z2872,Z2872⟩,Z3765⟩,⟨⟨Z951,(R Z5446 u103 103),Z951,Z951⟩,⟨Z2083,(R Z6499 u94 94),Z2083,Z2083⟩,⟨Z3110,(R (R Z7205 u82 82) u88 88),Z3110,Z3110⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4520 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,Z5508,Z982,Z982⟩,⟨(R u42 Z2146 42),Z6586,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3163 127),(R Z7248 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4838 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1202,Z5915,Z1202,Z1202⟩,⟨(R u49 Z2510 49),Z6776,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R Z7544 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5003 u76 76) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1429,Z6106,Z1429,Z1429⟩,⟨(R Z2673 u36 36),(R Z6951 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3614,Z7756,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z734 15),Z5210,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u36 36),Z6310,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2956 113),Z7115,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1020 u82 82),(R Z5654 u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6659,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3201,(R Z7290 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4891 u72 72) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1268 90),(R Z5986 u94 94),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2535 113),Z6823,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z7627,Z3395,Z3395⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5044 u76 76) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1497 u94 94),Z6155,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2732 113),Z6993,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,Z7813,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),Z5257,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z6386 u88 88),Z1871,Z1871⟩,⟨(R u63 Z3024 63),Z7135,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4746 u72 72) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1064,(R Z5727 u103 103),Z1064,Z1064⟩,⟨Z2328,Z6713,Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R Z7402 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z359,(R Z4922 u76 76),Z359,Z359⟩,⟨Z1355,Z6026,Z1355,Z1355⟩,⟨(R u113 Z2568 113),Z6846,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,Z7676,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),Z5072,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2788 86),Z7035,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3699⟩,⟨⟨(R Z888 u26 26),Z5301,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1932,Z6455,Z1932,Z1932⟩,⟨(R u44 Z3079 44),Z7169,(R u44 Z3079 44),(R u44 Z3079 44)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z4782 u72 72),Z146,Z146⟩,⟨Z1171,(R (R Z5804 u102 102) u120 120),Z1171,Z1171⟩,⟨(R u42 Z2365 42),Z6744,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7521 u88 88) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4964 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z6063,Z1394,Z1394⟩,⟨(R u113 Z2623 113),Z6893,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3542,(R Z7709 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z702,Z5143,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2883 u40 40),(R Z7083 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3793⟩,⟨⟨Z964,(R Z5455 u102 102),Z964,Z964⟩,⟨Z2121,Z6538,Z2121,Z2121⟩,⟨Z3119,(R (R Z7211 u82 82) u88 88),Z3119,Z3119⟩,(R Z4219 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4544 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R Z5599 u102 102),Z986,Z986⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6594,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3175,(R Z7254 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z226 65),(R Z4848 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5955,Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z6796 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7556 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5009 u76 76) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u76 76),Z6118,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u100 Z2687 100),(R Z6958 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3618,Z7764,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z743 79),Z5221,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u103 103),Z6318,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u42 Z2968 42),(R Z7119 u94 94),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R (R Z5677 u102 102) u120 120),Z1037,Z1037⟩,⟨(R Z2241 u111 111),Z6670,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3209,(R Z7311 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4902 u72 72) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1317 90),Z5994,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2540 113),Z6828,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R Z7641 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z586,(R (R Z5054 u76 76) u120 120),Z586,Z586⟩,⟨Z1510,Z6163,Z1510,Z1510⟩,⟨(R u113 Z2743 113),Z6999,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,Z7841,Z3670,Z3670⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5263,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1893,(R Z6399 u88 88),Z1893,Z1893⟩,⟨(R u127 Z3045 127),Z7144,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4751 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5740 u120 120),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2342 u111 111),(R Z6720 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3241 63),(R Z7502 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4928 u76 76) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1367,(R Z6034 u82 82),Z1367,Z1367⟩,⟨(R u113 Z2573 113),Z6860,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7684,Z3488,Z3488⟩⟩,⟨⟨Z669,(R Z5099 u120 120),Z669,Z669⟩,⟨Z1617,(R Z6210 u82 82),Z1617,Z1617⟩,⟨(R u63 Z2808 63),(R Z7043 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3733⟩,⟨⟨Z934,(R Z5311 u120 120),Z934,Z934⟩,⟨Z1942,Z6478,Z1942,Z1942⟩,⟨(R u44 Z3087 44),(R (R Z7174 u82 82) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4802 u72 72),Z162,Z162⟩,⟨(R Z1179 u88 88),(R (R Z5814 u102 102) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 Z2377 112),(R (R Z6750 u82 82) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3268 63),(R Z7527 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4982 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z6070,Z1402,Z1402⟩,⟨(R u113 Z2634 113),Z6900,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,(R Z7727 u94 94),Z3555,Z3555⟩⟩,⟨⟨Z710,(R (R Z5157 u102 102) u103 103),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6255,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2920 49),(R Z7087 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3800⟩,⟨⟨Z969,Z5463,Z969,Z969⟩,⟨(R Z2130 u106 106),Z6554,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3123 u108 108),(R (R Z7227 u82 82) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4616 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,Z5606,Z990,Z990⟩,⟨(R u42 Z2154 42),Z6607,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3192,(R Z7262 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z237 65),(R Z4854 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R Z5963 u82 82),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2527 113),(R Z6803 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7564 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5023 u76 76) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,Z6130,Z1455,Z1455⟩,⟨(R Z2695 u120 120),Z6976,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3633,Z7768,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z748 79),Z5245,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6354 u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u90 Z2995 90),(R Z7125 u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4734 u72 72) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1048 u22 22),(R Z5706 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6694,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3217,(R Z7319 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z305 15),(R Z4908 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z6006,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2544 49),(R Z6835 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3446,Z7646,Z3446,Z3446⟩⟩,⟨⟨(R u15 Z630 15),Z5060,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6174 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2753,Z7012,Z2753,Z2753⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5277 u102 102) u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z6415,Z1917,Z1917⟩,⟨(R u127 Z3056 127),Z7150,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4765 u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,⟨(R Z2347 u111 111),Z6729,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3250 127),(R Z7509 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4936 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1376,Z6042,Z1376,Z1376⟩,⟨(R u49 Z2595 49),Z6878,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7689 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z688,(R Z5118 u102 102),Z688,Z688⟩,⟨Z1629,(R Z6222 u82 82),Z1629,Z1629⟩,⟨(R u127 Z2847 127),(R Z7051 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩,⟨⟨Z940,(R Z5440 u120 120),Z940,Z940⟩,⟨(R Z1948 u40 40),Z6490,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3099,(R Z7186 u82 82),Z3099,Z3099⟩,Z4130⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4811 u72 72),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1188,(R Z5831 u103 103),Z1188,Z1188⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6756 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),(R Z7531 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z455,(R Z4990 u76 76),Z455,Z455⟩,⟨Z1412,Z6087,Z1412,Z1412⟩,⟨Z2647,(R Z6914 u82 82),Z2647,Z2647⟩,⟨Z3578,Z7733,Z3578,Z3578⟩⟩,⟨⟨Z719,(R Z5163 u102 102),Z719,Z719⟩,⟨Z1712,Z6271,Z1712,Z1712⟩,⟨(R u49 Z2932 49),(R Z7093 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩,⟨⟨Z973,(R Z5480 u102 102),Z973,Z973⟩,⟨Z2135,Z6562,Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z7235 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26319 ok26319)
