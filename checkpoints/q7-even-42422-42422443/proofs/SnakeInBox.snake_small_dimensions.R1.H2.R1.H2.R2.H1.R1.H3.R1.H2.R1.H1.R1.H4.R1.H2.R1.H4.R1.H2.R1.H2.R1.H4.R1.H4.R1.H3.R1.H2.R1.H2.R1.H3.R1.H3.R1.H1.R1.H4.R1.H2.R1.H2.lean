import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 8707628896098669903892) (lf 57349)) (node (lf 270351) (lf 1116998271643877440) (lf 270351) (lf 270351)) (node (lf 499741) (lf 1135043456814514296) (lf 499741) (lf 499741)) (node (lf 16577781959) (lf 105015708942384) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188959098322862084) (lf 3342697) (lf 7969822192339821985828) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 1116978477548142608) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 117654187327566) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 122610042732612) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 10939531280) (lf 828755794488393770) (lf 5570256915)) (node (lf 8781505959233624260750) (lf 9297861658262689251352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1004421473286946824) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 6272631650169745866760) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 13087604832) (lf 6936804531906789441586) (lf 101715094446217)) (node (lf 1515577) (lf 7084387479601361141788) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 1062930883168428052) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 6789167508031340363788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 3195211) (lf 6936804515414115024916) (lf 1335431)) (node (lf 1237135) (lf 117660831318102) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 9150566940944269787182) (lf 516143) (lf 516143)) (node (lf 7449960491) (lf 129749620351024) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3252619) (lf 8707755005684329529380) (lf 2885804043)) (node (lf 1400875) (lf 963865983540641808) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 1135024762163953750) (lf 15906463885) (lf 15906463885)) (node (lf 8121147447) (lf 108864469794886) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329093) (lf 878301993096364056) (lf 846774590507466800) (lf 1946329093)) (node (lf 102816619585683) (lf 7084369463003828371480) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 1004396184787566604) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 909801896485978120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 8707836078174203740210) (lf 6107389979)) (node (lf 136901614297241) (lf 963856089681149980) (lf 136901614297241) (lf 136901614297241)) (node (lf 106390194929471084095537184) (lf 122606552907812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490065) (lf 76972793659404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 765702101170208804) (lf 2483200005)) (node (lf 6510092321) (lf 136350381572192) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151800) (lf 1116992771199991862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930667) (lf 122607895085112) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140957189) (lf 3408255) (lf 91266444820518) (lf 1140957189)) (node (lf 3288686605) (lf 105558351282192) (lf 3288686605) (lf 3288686605)) (node (lf 12470512453668972421186) (lf 14965792816) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440295513) (lf 122609640210514) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893331) (lf 783715955829489692) (lf 1062950674377408560) (lf 10268893331)) (node (lf 417813) (lf 8043744270026546003992) (lf 417813) (lf 417813)) (node (lf 16711884953) (lf 1004418175020449804) (lf 16711884953) (lf 16711884953)) (node (lf 2105591) (lf 1062924286098735112) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 963870386754863158) (lf 972878681561825336) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 1116988376374771758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 105014500917286) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 7748479264659274694668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 990882084149395492) (lf 4764917767)) (node (lf 92370051022980) (lf 83568118398992) (lf 92370051022980) (lf 92370051022980)) (node (lf 1459221259480481796) (lf 981890277923471424) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407344877742) (lf 1004413780195098684) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 95668450738192) (lf 1062940778773151782) (lf 9346855575561)) (node (lf 7315169293) (lf 119854284357648) (lf 7315169293) (lf 7315169293)) (node (lf 14765719762) (lf 860280996443275272) (lf 14765719762) (lf 14765719762)) (node (lf 140754200232120) (lf 5460866824533992112136) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 48929945329673) (lf 1116982328255512604) (lf 909835981346619440) (lf 48929945329673)) (node (lf 65424633159703) (lf 963862689703706652) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 105013292957716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 6936714439023520940044) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 107214866743354) (lf 8117540273311982485564) (lf 103914654638229)) (node (lf 1548349) (lf 11275206734) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 105014769352746) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 6789140490831622602772) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 81368424251412) (lf 90119)) (node (lf 516119) (lf 117660831105102) (lf 516119) (lf 516119)) (node (lf 106115557187741) (lf 837765195719196718) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642343) (lf 12818350128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92919001325703) (lf 3309933) (lf 846766894463025188) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 102265856147472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519692063694914) (lf 7516979278) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 12818645060) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 136347495194640) (lf 828755796904312874) (lf 12013707411)) (node (lf 35737416622097) (lf 963862689435271192) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415315) (lf 122604674154504) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658067549) (lf 6936714436824497684488) (lf 8658067549) (lf 8658067549))) (node (node (lf 119309428072601) (lf 13087604848) (lf 7969822200036403380274) (lf 119309428072601)) (node (lf 35737953558553) (lf 864776895597117468) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 1004396186398179364) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 7748398199865981878284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1062930883168206868) (lf 1597579)) (node (lf 1826959) (lf 1135024766928781398) (lf 1826959) (lf 1826959)) (node (lf 1564847) (lf 1135002771931267118) (lf 1564847) (lf 1564847)) (node (lf 109412288176133265261412394) (lf 1004406082942500914) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9597722763) (lf 3449251) (lf 8707854084876131860516) (lf 9597722763)) (node (lf 58827026554891) (lf 1135002771930857488) (lf 58827026554891) (lf 58827026554891)) (node (lf 15906611341) (lf 1135026961187078234) (lf 15906611341) (lf 15906611341)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 107212584894488) (lf 972875381952888880) (lf 10537312403)) (node (lf 1089973376620322978) (lf 7084387477402337886232) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526963769369) (lf 860288693293219852) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513899808129212) (lf 1062924286098276360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698127515) (lf 107214061436974) (lf 8117414170323392626744) (lf 14698127515)) (node (lf 136901614182553) (lf 981870488190664732) (lf 136901614182553) (lf 136901614182553)) (node (lf 876645) (lf 1004418176631062564) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 801717706465624076) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 7969759141945038684196) (lf 10000343173)) (node (lf 105563922071704) (lf 136350381572208) (lf 105563922071704) (lf 105563922071704)) (node (lf 1597507) (lf 864793390553235514) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 1004418177973239864) (lf 8389533805) (lf 8389533805))) (node (node (lf 10537246853) (lf 3539327) (lf 6936804525309719674918) (lf 10537246853)) (node (lf 7315218469) (lf 105560632983568) (lf 7315218469) (lf 7315218469)) (node (lf 16309215443) (lf 122609640030271) (lf 16309215443) (lf 16309215443)) (node (lf 8121032761) (lf 118760074444888) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 945859281344233520) (lf 12282159251)) (node (lf 466981) (lf 9298122867041077215256) (lf 466981) (lf 466981)) (node (lf 51133398278171) (lf 1004423672578670604) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 666609713886167052) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 107214598307894) (lf 891816085010546748) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 100066833334326) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8707709956493916209164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 6936777502612443775012) (lf 11208302727)) (node (lf 125355399856260) (lf 83570400100368) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736550504854511682) (lf 963875879816708160) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084153393) (lf 1004423675799896124) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175837705) (lf 102265520603152) (lf 93463052156970) (lf 26939175837705)) (node (lf 25841409253391) (lf 138546787385360) (lf 25841409253391) (lf 25841409253391)) (node (lf 14765670548) (lf 860285394489851912) (lf 14765670548) (lf 14765670548)) (node (lf 8389615675) (lf 6789032397843495747592) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 1135014318951071772) (lf 108858631045168) (lf 84626873552489231146975240)) (node (lf 101717107957911) (lf 1116985077034582044) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 1004406080929234964) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 7969732107153134878732) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719763613) (lf 1116999922454822970) (lf 8707854098070271393852) (lf 121508719763613)) (node (lf 499771) (lf 117659019247702) (lf 499771) (lf 499771)) (node (lf 15906676901) (lf 1004403883382341674) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 7969732111551181389844) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 990873288056373268) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 13087146062) (lf 1319063) (lf 1319063)) (node (lf 105565801365660) (lf 864786792409727022) (lf 105565801365660) (lf 105565801365660)) (node (lf 1621357445551800420) (lf 122608834625584) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268778629) (lf 3441009) (lf 8117414159328276348964) (lf 10268778629)) (node (lf 101716168335497) (lf 119858042454032) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772377291) (lf 981902372954128470) (lf 15772377291) (lf 15772377291)) (node (lf 1024115) (lf 129749620613188) (lf 1024115) (lf 1024115))) (node (node (lf 12013756563) (lf 138549404860432) (lf 8117414162626811232298) (lf 12013756563)) (node (lf 7583834161) (lf 1116985076766146584) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164807) (lf 860268902083624972) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389369917) (lf 765686706665242632) (lf 8389369917) (lf 8389369917))) (node (node (lf 7969822190145161576596) (lf 138549740724348) (lf 8707709977384637136946) (lf 7969822190145161576596)) (node (lf 8120705081) (lf 9150449837458353291292) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 1004400584444756004) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 801717702841729036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3539279) (lf 747687701318516772) (lf 1089541)) (node (lf 2214830097) (lf 1117012562409111587) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241712) (lf 7896071254737473241142) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726059) (lf 1004418177570586674) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3375485) (lf 8707628905994274553894) (lf 11476787339)) (node (lf 129205167022219) (lf 100062001020944) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028197556239) (lf 136347495825504) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880279) (lf 972888576562495562) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 107212585041944) (lf 846777889042399280) (lf 10537312389)) (node (lf 3825623077) (lf 864774697781821464) (lf 3825623077) (lf 3825623077)) (node (lf 1777879) (lf 105012756250636) (lf 1777879) (lf 1777879)) (node (lf 1007735) (lf 846751501300236296) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 1062950674377506872) (lf 14698111115)) (node (lf 1116994424628641944) (lf 1134992876326617116) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 843811) (lf 990882084351082532) (lf 843811) (lf 843811)) (node (lf 3522841) (lf 7748461250260765179916) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 801730896981262372) (lf 11074183301)) (node (lf 352291) (lf 1135043456478969976) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9150548933142830039098) (lf 680003) (lf 680003)) (node (lf 138554371817700) (lf 122607895380024) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 89620398407696) (lf 7453331373773036159014) (lf 3154255887)) (node (lf 4094042149) (lf 7516831760) (lf 4094042149) (lf 4094042149)) (node (lf 16309182611) (lf 1004379691844468744) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445145505848) (lf 1062972122102333528) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 89620667285532) (lf 1062952873400696880) (lf 14429905047)) (node (lf 499733) (lf 9298140881439586730008) (lf 499733) (lf 499733)) (node (lf 67626072694859) (lf 1062926485121916940) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023663) (lf 7969660049559096819724) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 103361072889916) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 102265856589882) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1004411579695415334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 8707754992490189996044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 7969795170742057713700) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 783712100156669968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 981890279399964736) (lf 15503909063) (lf 15503909063)) (node (lf 1990771) (lf 1062972120223285308) (lf 1990771) (lf 1990771))) (node (node (lf 10035244966473436872716) (lf 105557613084688) (lf 93465468076074) (lf 10035244966473436872716)) (node (lf 96218744414351) (lf 756690509505986584) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254355) (lf 1004406080123928584) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 630578721601978376) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 107214867333178) (lf 115455700910128) (lf 84122774184073)) (node (lf 100617327796375) (lf 783712104586002460) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 1004418175557320724) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8657838145) (lf 6272640659568023879692) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730829) (lf 107215269249088) (lf 129749620686916) (lf 121508719730829)) (node (lf 8389107771) (lf 119858042634330) (lf 8389107771) (lf 8389107771)) (node (lf 7986815079) (lf 891817740988891178) (lf 7986815079) (lf 7986815079)) (node (lf 3440955) (lf 6936723450620822208532) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 6936777493816350752788) (lf 1335429)) (node (lf 1269911) (lf 138551552344142) (lf 1269911) (lf 1269911)) (node (lf 138551351550108) (lf 1116988373153202222) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925227) (lf 120959097602096) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3539313) (lf 945846087204765732) (lf 1138699)) (node (lf 92919873962120) (lf 138549740404752) (lf 92919873962120) (lf 92919873962120)) (node (lf 1941707) (lf 117655261151318) (lf 1941707) (lf 1941707)) (node (lf 1675407239156744292) (lf 1004418178912763974) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 1220629) (lf 107213659242520) (lf 1062942977796112426) (lf 1220629)) (node (lf 1466419) (lf 783709904489005080) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1004392886252634124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067049149) (lf 801715503818473480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 864786796906020910) (lf 7969903264829696196658) (lf 1269787)) (node (lf 106115288719513) (lf 1116978477548552220) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 860290893927120932) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 891789696731316236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 765702099828031524) (lf 4630585349)) (node (lf 4362346521) (lf 1135026963804553306) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 963870383332311094) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250155) (lf 122607492726834) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3506557) (lf 91264028901414) (lf 13624500363)) (node (lf 1053944578863022218) (lf 102261024309264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339913230) (lf 122604673818632) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577650871) (lf 122609103339594) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 945857082320945200) (lf 5838675991)) (node (lf 4094058517) (lf 963853888912998424) (lf 4094058517) (lf 4094058517)) (node (lf 14564384921) (lf 1004411577950584844) (lf 14564384921) (lf 14564384921)) (node (lf 974959) (lf 846751503716155400) (lf 974959) (lf 974959))) (node (node (lf 51129237069845) (lf 1135014320159031342) (lf 8707773031077955321912) (lf 51129237069845)) (node (lf 33539064487979) (lf 864786797241565230) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1062954526426628132) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8707691942095406694412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3277149) (lf 891802890870849572) (lf 1543577607)) (node (lf 1400995) (lf 783709901133381648) (lf 1400995) (lf 1400995)) (node (lf 178127595151426) (lf 1135009369001033786) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449960527) (lf 105015977476156) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 11274575888) (lf 1062940778772856870) (lf 5301985295)) (node (lf 7315365937) (lf 117655261069328) (lf 7315365937) (lf 7315365937)) (node (lf 14832836819) (lf 860277697908342792) (lf 14832836819) (lf 14832836819)) (node (lf 140754200477880) (lf 1062972122370768988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346069) (lf 89620667432988) (lf 118753161936944) (lf 48929945346069)) (node (lf 31339772796967) (lf 1116976278525575192) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 860278798225293332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 6272631652368769122316) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186381) (lf 878307492936286266) (lf 8707755018878469062716) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 1116998271979421760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 1062926485121990668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3211625) (lf 6936804524210208047140) (lf 1122313)) (node (lf 127005338443943) (lf 963856087935844368) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630345) (lf 1135012667535917120) (lf 1630345) (lf 1630345)) (node (lf 7986896979) (lf 111063492804676) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 117658683621392) (lf 7453286339975785627690) (lf 3422724115)) (node (lf 855780147877691534) (lf 8043483061248158040088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 891817738707189768) (lf 65426915254295) (lf 65426915254295)) (node (lf 16846315707) (lf 6567707497755597504520) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428007063) (lf 13087604814) (lf 1062968266563715120) (lf 119309428007063)) (node (lf 9076653869361651925158) (lf 819740900531290140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 990873288258060308) (lf 1810651) (lf 1810651)) (node (lf 141304157634752) (lf 7305658327697637818380) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 8117414157133615939724) (lf 105564055797824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389140541) (lf 136350717116512) (lf 8389140541) (lf 8389140541)) (node (lf 7986798631) (lf 122606955855914) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 6789167512429386874900) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 801722100888240148) (lf 90117)) (node (lf 221207) (lf 1116999922857476160) (lf 221207) (lf 221207)) (node (lf 1024061) (lf 7084369475098456277038) (lf 1024061) (lf 1024061)) (node (lf 16577781927) (lf 122607894986800) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188963496369373188) (lf 3506539) (lf 8117396144929766834212) (lf 1188963496369373188)) (node (lf 6715398561535624495238) (lf 1134992876326060048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979639883) (lf 1117010363385823310) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880243) (lf 120959097602116) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 13087014928) (lf 7305739408983605051434) (lf 5570453523)) (node (lf 4362477615) (lf 819747501359153176) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151174) (lf 1004423672310235144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615709) (lf 738665108900970504) (lf 8389615709) (lf 8389615709))) (node (node (lf 119307280490633) (lf 11275206691) (lf 828760192534904882) (lf 119307280490633)) (node (lf 4362543159) (lf 837755299040804892) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766813) (lf 1062972117538930708) (lf 139103053766813) (lf 139103053766813)) (node (lf 3252619) (lf 6936741460621285212172) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3244363) (lf 7969822183543728963604) (lf 1597575)) (node (lf 1564823) (lf 1117010363385823267) (lf 1564823) (lf 1564823)) (node (lf 1581247) (lf 9298140893534214635566) (lf 1581247) (lf 1581247)) (node (lf 8255266891) (lf 129755190755376) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033287691) (lf 3277175) (lf 7748542328248197529636) (lf 5033287691)) (node (lf 3959808043) (lf 95663954444304) (lf 3959808043) (lf 3959808043)) (node (lf 1941725) (lf 9298276023513268551766) (lf 1941725) (lf 1941725)) (node (lf 7986798647) (lf 108858631249990) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 837759151089598488) (lf 97861098684464) (lf 10182728842672787832836)) (node (lf 133603213631667) (lf 819738701508034584) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 105012756086796) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606910172) (lf 972852292208689160) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 846777889579302968) (lf 10537361555)) (node (lf 106115288604825) (lf 9150548916650155622428) (lf 106115288604825) (lf 106115288604825)) (node (lf 12987084341976450695200) (lf 891817740586237988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 1062926485121531916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 7305676355290286866468) (lf 4630683653)) (node (lf 10805813401) (lf 136352529055840) (lf 10805813401) (lf 10805813401)) (node (lf 9445602264933595545760) (lf 1135007169977909302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584194667) (lf 891817741928415288) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946296333) (lf 3441023) (lf 1062940778772693030) (lf 1946296333)) (node (lf 7315267627) (lf 963875879145439248) (lf 7315267627) (lf 7315267627)) (node (lf 12470512451469747699730) (lf 14965833791) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8658034793) (lf 1062972121699680338) (lf 8658034793) (lf 8658034793))) (node (node (lf 10268893319) (lf 878297595318222876) (lf 103358656905264) (lf 10268893319)) (node (lf 4094107669) (lf 963853889584152600) (lf 4094107669) (lf 4094107669)) (node (lf 16711884953) (lf 972882532268441612) (lf 16711884953) (lf 16711884953)) (node (lf 2105583) (lf 6051198665889813790732) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 8707836081472738623544) (lf 51129237020685)) (node (lf 103916399648939) (lf 864791195288076342) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 122606686961702) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 7969840193544191967244) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 90166933192740) (lf 4765048839)) (node (lf 125355601207458) (lf 963853888912556048) (lf 125355601207458) (lf 125355601207458)) (node (lf 1630279) (lf 105560633098304) (lf 1630279) (lf 1630279)) (node (lf 62129856913457) (lf 1004418178241675324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854093) (lf 107214061027344) (lf 801734195516145706) (lf 26939175854093)) (node (lf 7315365901) (lf 1117012562409111568) (lf 7315365901) (lf 7315365901)) (node (lf 120960776290452) (lf 1004396184519131144) (lf 120960776290452) (lf 120960776290452)) (node (lf 2056315) (lf 6051162634893771505672) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 1116999920441557020) (lf 945864778902454320) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 981877088213221404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 122605479002132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 738667309266403340) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 102265521045562) (lf 972880880585080892) (lf 121506840682645)) (node (lf 4362575931) (lf 136350717116494) (lf 4362575931) (lf 4362575931)) (node (lf 827461) (lf 122606955397162) (lf 827461) (lf 827461)) (node (lf 3359031) (lf 6936714443421567451156) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 891794094777827348) (lf 155655)) (node (lf 778255) (lf 10939531342) (lf 778255) (lf 778255)) (node (lf 139101174472891) (lf 9150422825756193669166) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642341) (lf 6375899184) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268778631) (lf 3285391) (lf 7305757420083579682852) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 105564391079952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 136347495694414) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126035163082014898) (lf 6980100164) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161191059) (lf 136350381572112) (lf 8707691958588081111082) (lf 14161191059)) (node (lf 62126769446959) (lf 981877087944785944) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 1062954524547579912) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889492573) (lf 8707601867903835865096) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 119309428007049) (lf 136350717468792) (lf 8117396152626348228658) (lf 119309428007049)) (node (lf 66524816023607) (lf 7896071240443822080028) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 105014366699556) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 7969759128750899150860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3440975) (lf 972858890352525332) (lf 1335443)) (node (lf 8191210140627507527822) (lf 119859854442586) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1581121) (lf 1116988373153480750) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 105015306387506) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3506553) (lf 1062939679261524004) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 864791188308672528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129757137682572) (lf 1117012562409291866) (lf 129757137682572) (lf 129757137682572)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 963859940656201752) (lf 990889780730806320) (lf 86321931657349)) (node (lf 1089971177395601554) (lf 9150422813661565763608) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549304248956297302) (lf 1004403881369075724) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1139548160517701820) (lf 6936804508817045258248) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12550627475) (lf 95668451278894) (lf 846777891995222072) (lf 12550627475)) (node (lf 864792845495894168) (lf 9150566931048665137180) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876647) (lf 972882533879054372) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 6936804511016068513804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 8117333094534983532580) (lf 11074084997)) (node (lf 1335331) (lf 136352529055856) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 9150449853951027707962) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 1004421476508172344) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85771370446980) (lf 11275624515) (lf 7969822193439333613606) (lf 85771370446980)) (node (lf 4093992973) (lf 1116998268757737488) (lf 4093992973) (lf 4093992973)) (node (lf 14430134419) (lf 14966128703) (lf 14430134419) (lf 14430134419)) (node (lf 8120901689) (lf 122610042863704) (lf 8120901689) (lf 8120901689))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 972880879511109680) (lf 14429642899)) (node (lf 466965) (lf 981868288093667352) (lf 466965) (lf 466965)) (node (lf 67626206978123) (lf 105012756545548) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 6789068428839538032652) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 100066497790006) (lf 909830483788464188) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 1116992774421282870) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 860290894061338662) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 972854491232108556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 801730898189238308) (lf 13355786375)) (node (lf 1368103) (lf 1116976278524854288) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 963875880890449984) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242088) (lf 122608163815484) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 26940249612297) (lf 107214866432016) (lf 891806189405732906) (lf 26940249612297)) (node (lf 61026049810471) (lf 136347495825424) (lf 61026049810471) (lf 61026049810471)) (node (lf 14765719700) (lf 1004400582565707784) (lf 14765719700) (lf 14765719700)) (node (lf 8255266907) (lf 6936606350433440595976) (lf 8255266907) (lf 8255266907))) (node (node (lf 84628054252200188107210772) (lf 95668787241006) (lf 1062958370958917680) (lf 84628054252200188107210772)) (node (lf 135802102669491) (lf 783712102304301084) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 122605479165972) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 8117306059743079727116) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 1135009371618508858) (lf 1062952873401057340) (lf 103914386137229)) (node (lf 4094124061) (lf 117659019378774) (lf 4094124061) (lf 4094124061)) (node (lf 15839568036) (lf 1004406082405629994) (lf 15839568036) (lf 15839568036)) (node (lf 3522871) (lf 738671709728833556) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 81370840170516) (lf 1106053)) (node (lf 1319055) (lf 136352529055822) (lf 1319055) (lf 1319055)) (node (lf 138551351550138) (lf 864786793483468846) (lf 138551351550138) (lf 138551351550138)) (node (lf 1621361843598311524) (lf 122609103093808) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11342520453) (lf 3457393) (lf 846766896878944292) (lf 11342520453)) (node (lf 101716168319113) (lf 11275075600) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698504331) (lf 981902374027870294) (lf 14698504331) (lf 14698504331)) (node (lf 1024121) (lf 129757338239044) (lf 1024121) (lf 1024121))) (node (node (lf 14161240211) (lf 138551552344080) (lf 846770195413827626) (lf 14161240211)) (node (lf 7583703057) (lf 1134999475275661336) (lf 7583703057) (lf 7583703057)) (node (lf 118211661586583) (lf 666609717040283660) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 6789167505832317108232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7969822186296669536392) (lf 138551552704636) (lf 972875381953036338) (lf 7969822186296669536392)) (node (lf 8120639513) (lf 9298023790048298139676) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 860288694903832612) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 828739301008605196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3162451) (lf 6789149506826970382372) (lf 872488965)) (node (lf 4362346525) (lf 1117012565295038554) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 864791191529979958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 972882534818578482) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3391869) (lf 801731996492890150) (lf 13624270987)) (node (lf 837765199679471754) (lf 100063074762768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339946054) (lf 138546787516512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880247) (lf 990902975072010314) (lf 16577880247) (lf 16577880247))) (node (node (lf 702645114753925252) (lf 89620399128600) (lf 101159633616944) (lf 702645114753925252)) (node (lf 3825623061) (lf 864774698855563288) (lf 3825623061) (lf 3825623061)) (node (lf 16711885015) (lf 76972189843468) (lf 16711885015) (lf 16711885015)) (node (lf 1007727) (lf 7453331357280361742344) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 1116988373153112110) (lf 7969885253729721565240) (lf 14698373275)) (node (lf 9150449853405433495704) (lf 1116978477548830748) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 942187) (lf 1004423674189283364) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 7969822179145682452492) (lf 3375389) (lf 3375389)))) (node (node (node (lf 738671712145571973) (lf 3539291) (lf 828752495148138532) (lf 738671712145571973)) (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1062954527768805432) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 107212584452112) (lf 8117414160427787976742) (lf 5301739535)) (node (lf 3288637453) (lf 136347495546896) (lf 3288637453) (lf 3288637453)) (node (lf 133605361377491) (lf 860268901815189512) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775325369) (lf 120953259155548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7896026202252887867526) (lf 107212853329948) (lf 108856349327408) (lf 7896026202252887867526)) (node (lf 303125) (lf 83570400690200) (lf 303125) (lf 303125)) (node (lf 50033349713947) (lf 1062972117002059788) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 666609717644263436) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 1135007172595253302) (lf 1062952873400762428) (lf 86322065875085)) (node (lf 138001260109979) (lf 1116994973444538426) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 1004413778718703654) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 945832894541742092) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8117369123332002562084) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 819740897712504848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 9150566950839874437184) (lf 14430036103) (lf 14430036103)) (node (lf 1007731) (lf 108864469516356) (lf 1007731) (lf 1007731))) (node (node (lf 10035244966473436872712) (lf 107215269134352) (lf 1062942977795948586) (lf 10035244966473436872712)) (node (lf 131403384971431) (lf 6862891440528599253016) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587159) (lf 105012487815176) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599003) (lf 8707493781512778776584) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094462613) (lf 105564391891008) (lf 1062964968028782640) (lf 101715094462613)) (node (lf 135801968418983) (lf 9150368772665060474908) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567305453124927516) (lf 972882532805312532) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249050873) (lf 747674507178983436) (lf 17249050873) (lf 17249050873))) (node (node (lf 6936696433977169445004) (lf 963875884313002048) (lf 1062968266563846232) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 1117012565630582874) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1004411579963850794) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 8707610881700160389140) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 801722102096216084) (lf 1597573)) (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 532543) (lf 963865984212058158) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 122610311200816) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812045835) (lf 3195253) (lf 90166933356580) (lf 1812045835)) (node (lf 828755251310133384) (lf 819750793317302288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663117) (lf 1117010363385905238) (lf 1663117) (lf 1663117)) (node (lf 2023543) (lf 1004421477447696454) (lf 2023543) (lf 2023543))) (node (node (lf 1677893651) (lf 783715955561054232) (lf 8707836073776157229098) (lf 1677893651)) (node (lf 3959873587) (lf 783709905562746904) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 860278797688422412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653533) (lf 828737101985349640) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 878307492130979886) (lf 7969939293626715226162) (lf 3959660571)) (node (lf 136902151184567) (lf 1134992876326469660) (lf 136902151184567) (lf 136902151184567)) (node (lf 70925010313305) (lf 846766896274964516) (lf 70925010313305) (lf 70925010313305)) (node (lf 3375377) (lf 945832893065068556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 6567806592340562624548) (lf 1409392645)) (node (lf 6509830169) (lf 1135026965952036954) (lf 6509830169) (lf 6509830169)) (node (lf 141300197728441) (lf 9150566945342316298294) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772246187) (lf 1062972119552196658) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 891803990382477350) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 102262098051088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 122605479125012) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 1062972121162809418) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 1134996726496591896) (lf 972878680487821360) (lf 3691175955)) (node (lf 499763) (lf 83569326800920) (lf 499763) (lf 499763)) (node (lf 136903762043033) (lf 909804096918732812) (lf 136903762043033) (lf 136903762043033)) (node (lf 909407) (lf 8707709954294892953608) (lf 909407) (lf 909407))) (node (node (lf 51129237069837) (lf 837769597188259894) (lf 7969939296925250109496) (lf 51129237069837)) (node (lf 94902964506261946789871642) (lf 95668786544686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 1062939679261450276) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 846753700323491852) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3342685) (lf 909817289648767012) (lf 2617319431)) (node (lf 1466531) (lf 819738698689216528) (lf 1466531) (lf 1466531)) (node (lf 178125514752004) (lf 1116994970223247418) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449731119) (lf 122608163520572) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 11275624464) (lf 8707755006783841157158) (lf 11745222795)) (node (lf 7315267597) (lf 1117010363385823248) (lf 7315267597) (lf 7315267597)) (node (lf 14564352149) (lf 738665112055087112) (lf 14564352149) (lf 14564352149)) (node (lf 1153058410315055288) (lf 129755190755432) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48929945346057) (lf 107212853477404) (lf 120952453627952) (lf 48929945346057)) (node (lf 30239992635415) (lf 1134990677303492632) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1004393986301149204) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 738667307924226060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 102265520767034) (lf 7748542341442337062972) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 1135012670488936512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 122606687420454) (lf 7047258149) (lf 7047258149)) (node (lf 3522863) (lf 6272631656766815633428) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271623) (lf 3228009) (lf 828752495953510436) (lf 13745036271623)) (node (lf 100616656707719) (lf 981870486713761808) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564253833) (lf 1116998268758130752) (lf 14564253833) (lf 14564253833)) (node (lf 7986896947) (lf 111057050353732) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 117660831105040) (lf 7748434245155675324458) (lf 5570207763)) (node (lf 1071961176664260774) (lf 702645111196188696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 1004411577682149384) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 6936642379230459625480) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520954912905) (lf 117660831776854) (lf 120953259130928) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 819740901605031964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1004423673115541524) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 7969741114352389636108) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 107215269396544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 138549740404832) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 1062972119015325738) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 6936741465019331723284) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 828743699055116308) (lf 155653)) (node (lf 221199) (lf 1135012670153392192) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 819750797209681966) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 105015977410608) (lf 15503777959) (lf 15503777959))) (node (node (lf 1188963496839159814) (lf 3178861) (lf 828752498369429540) (lf 1188963496839159814)) (node (lf 8486322024707362447522) (lf 95668786282512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033081278475) (lf 119853210615886) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315731) (lf 120952655151172) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 10939662352) (lf 7748461266753439596586) (lf 10134659219)) (node (lf 3288719377) (lf 864783497632940056) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038939215151126) (lf 105012488110088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732019293) (lf 6567779555349635563528) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119309428007061) (lf 11275624560) (lf 7305739413381651562546) (lf 119309428007061)) (node (lf 3825655833) (lf 9150422815860589019164) (lf 3825655833) (lf 3825655833)) (node (lf 2072797) (lf 860278799299035172) (lf 2072797) (lf 2072797)) (node (lf 3285391) (lf 765688907030675468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3260747) (lf 8707691946493453205524) (lf 1204363)) (node (lf 1826967) (lf 1117010366271782998) (lf 1826967) (lf 1826967)) (node (lf 1564859) (lf 95665028595758) (lf 1564859) (lf 1564859)) (node (lf 8255266859) (lf 129757338239024) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885902347) (lf 3309943) (lf 8707809048879858073636) (lf 2885902347)) (node (lf 3154468875) (lf 95665028186128) (lf 3154468875) (lf 3154468875)) (node (lf 1810573) (lf 119854284406874) (lf 1810573) (lf 1810573)) (node (lf 7986667575) (lf 122608834904134) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 891810587452260400) (lf 86321931657363)) (node (lf 133603213598867) (lf 819738702581776408) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348761) (lf 122604942131212) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606910140) (lf 990866690986606600) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 7305757431078695960632) (lf 10537361547)) (node (lf 136902151184553) (lf 9298122869240100470812) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450662432) (lf 1004411579561197604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3277077) (lf 6789203536828359393292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 12953329821) (lf 138549404860512) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 9298276005921082507318) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8389501035) (lf 1004411580903374904) (lf 8389501035) (lf 8389501035))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 6789203551122010554406) (lf 9887580933094851559428)) (node (lf 4093992997) (lf 981890277923356688) (lf 4093992997) (lf 4093992997)) (node (lf 12470512453668770955282) (lf 122608834625599) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658034777) (lf 990910671653404760) (lf 8658034777) (lf 8658034777))) (node (node (lf 12282175639) (lf 819744752848519196) (lf 891816085010481200) (lf 12282175639)) (node (lf 499769) (lf 963853890657894424) (lf 499769) (lf 499769)) (node (lf 1794139) (lf 1004421473555382284) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 6124985642184786214924) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 981891933365026870) (lf 8707854095871248138296) (lf 51131384569877)) (node (lf 103916399648923) (lf 963870387090407478) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 860285396503117862) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 8117414146134136815628) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1062939679261065252) (lf 9597689991)) (node (lf 1026913085091496068) (lf 981868287690473488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 1116998268757852224) (lf 56630687948871) (lf 56630687948871)) (node (lf 70926084186217) (lf 972882535489667132) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 26939175854089) (lf 100066497314832) (lf 828755793683021866) (lf 26939175854089)) (node (lf 1433647) (lf 7516979216) (lf 1433647) (lf 1433647)) (node (lf 120960776290452) (lf 105012487651336) (lf 120960776290452) (lf 120960776290452)) (node (lf 8389615723) (lf 6272523563778688778248) (lf 8389615723) (lf 8389615723))) (node (node (lf 48930482233353) (lf 1134992876326117404) (lf 972886377069330480) (lf 48930482233353)) (node (lf 93696104730989123407757334) (lf 92369446502428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 860285395295158292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 7305649320498383061004) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 107214866874426) (lf 8707836083671761879100) (lf 103914654638221)) (node (lf 4362575931) (lf 138549740404814) (lf 4362575931) (lf 4362575931)) (node (lf 827429) (lf 860285396771553322) (lf 827429) (lf 827429)) (node (lf 3408183) (lf 738671707312914452) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 945837291111579668) (lf 155659)) (node (lf 86441664369572614215221262) (lf 13087014990) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 9297996778346138517550) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 14965833776) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342520455) (lf 3375473) (lf 7453331372673524531236) (lf 11342520455)) (node (lf 101716168335525) (lf 11274928144) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328513094792527882) (lf 136347495825486) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389599347) (lf 14966128708) (lf 8389599347) (lf 8389599347))) (node (node (lf 12013723795) (lf 136347495456784) (lf 846770192997908522) (lf 12013723795)) (node (lf 62125695688721) (lf 92369178066968) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 1062924286098661384) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389501021) (lf 6936723444023752441864) (lf 8389501021) (lf 8389501021))) (node (node (lf 6789122479188201341064) (lf 136352529449080) (lf 8707691962986127622194) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 864776896805077020) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 122606552743972) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 765688909446594572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1062930883168501780) (lf 1597587)) (node (lf 1318945) (lf 119857707090010) (lf 1318945) (lf 1318945)) (node (lf 35738222010417) (lf 1135002771931398190) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846266603) (lf 122607492431922) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3187075) (lf 765703199339659302) (lf 11476770955)) (node (lf 102816082649227) (lf 100060793061392) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 1135026961187209306) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537345173) (lf 963877532842246168) (lf 97863514603568) (lf 10537345173)) (node (lf 1089973376418857106) (lf 7896071238244798824472) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549291054346977304) (lf 846753699987947532) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153060608667254972) (lf 7969822176946659196936) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14698111123) (lf 107214061568046) (lf 8707709980683172020280) (lf 14698111123)) (node (lf 1116998273120780456) (lf 85769423945756) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 972867685841567780) (lf 942183) (lf 942183)) (node (lf 3473689) (lf 828739301813977100) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 765702103586127908) (lf 10000375941)) (node (lf 303139) (lf 138549404860528) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9298023806540972556346) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 1004423675531460664) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 107215269134371) (lf 8707691956389057855526) (lf 1171471)) (node (lf 7315365931) (lf 1135012667535654928) (lf 7315365931) (lf 7315365931)) (node (lf 16309248211) (lf 129757338239039) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024345) (lf 1062968272133914712) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 990895278289027120) (lf 12282159239)) (node (lf 4093943829) (lf 981868289167409176) (lf 4093943829) (lf 4093943829)) (node (lf 51133398212635) (lf 122604942589964) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 6936642381429482881036) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 107214598438966) (lf 945859281344299068) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 864793394311331898) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925283) (lf 1004406082137194534) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 76972793823244) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 7305712384087305895972) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 1134990677302771728) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736546106338197510) (lf 9150548936441364922432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242032) (lf 1062954528037240892) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10035172900632860393480) (lf 105557411520528) (lf 972870983906361386) (lf 10035172900632860393480)) (node (lf 91277957943850287122169870) (lf 138546787516432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 7969624018563054534664) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210760) (lf 107214598897718) (lf 111057654333488) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 1004411578487455764) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 738667311682322444) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 1135014320964337722) (lf 1062968266563715140) (lf 121506572181645)) (node (lf 8389107771) (lf 1117010366607327318) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 105014769516586) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 8707601874500905631764) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1062930883168043028) (lf 1138821)) (node (lf 1564833) (lf 138549404860494) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 9150449847353957941294) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1621361844068098150) (lf 122609640030256) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 11342651529) (lf 3482023) (lf 8707709969688055742500) (lf 11342651529)) (node (lf 828755251310133384) (lf 11275206672) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053962173196812426) (lf 9150566962934502342742) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 991333) (lf 909835982755938374) (lf 991333) (lf 991333))) (node (node (lf 14161436819) (lf 734172511369134104) (lf 8707709972986590625834) (lf 14161436819)) (node (lf 62126769446929) (lf 7084333434206809341976) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 1004384090159480844) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 6936741458422261956616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7969822190145161576584) (lf 819750800632234030) (lf 1062947375842623538) (lf 7969822190145161576584)) (node (lf 66524816023577) (lf 963856087936253980) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1004403882979688484) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 846753699786522636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 6936723459416915230756) (lf 1409359877)) (node (lf 6509830173) (lf 1117012562409111619) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288176160) (lf 9150449851752004452406) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943787) (lf 1004421476105519154) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3416479) (lf 828753594659766310) (lf 11476885643)) (node (lf 1053944579064422562) (lf 1116992771199516688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322848423038629232654) (lf 1135043453861691488) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781975) (lf 1004423676739420234) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 107212585173016) (lf 891813885987192880) (lf 1237015)) (node (lf 466995) (lf 9150449835259330035736) (lf 466995) (lf 466995)) (node (lf 14564384921) (lf 122604942295052) (lf 14564384921) (lf 14564384921)) (node (lf 1007711) (lf 7969840191345168711688) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 1116999921649516590) (lf 8707755016679445807160) (lf 8043618171440365453450)) (node (lf 1116998273120665752) (lf 1134992876326748188) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 876579) (lf 105014367158308) (lf 876579) (lf 876579)) (node (lf 3391773) (lf 8117396131735627300876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3178845) (lf 846766893926055972) (lf 1105927)) (node (lf 1351843) (lf 702645106632753168) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 102262098362426) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1062950674377728056) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 89620666875920) (lf 846767996390572070) (lf 5301723147)) (node (lf 7315267621) (lf 138546787237904) (lf 7315267621) (lf 7315267621)) (node (lf 120410953375891) (lf 666607518017028104) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956054201) (lf 122610311299164) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1253401) (lf 963877533110681628) (lf 111055641018416) (lf 1253401)) (node (lf 11363464596172407341076) (lf 1116976278525444120) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 67626072694811) (lf 860277698713649172) (lf 67626072694811) (lf 67626072694811)) (node (lf 2023615) (lf 8707529812508821061644) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186389) (lf 1135014320695902262) (lf 7453376421863937851452) (lf 103914386186389)) (node (lf 138001260044443) (lf 981890283158061120) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 972854492306014220) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 801730900605157412) (lf 13356032135)) (node (lf 100617059377319) (lf 864776894657298448) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 105560633245760) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942163) (lf 108858027065412) (lf 942163) (lf 942163))) (node (node (lf 10035244966473436856328) (lf 10939383824) (lf 6789203553321033809962) (lf 10035244966473436856328)) (node (lf 131403384971407) (lf 7084252369413516525592) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 74773166587912) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980598971) (lf 6051198663690790535176) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307280507029) (lf 107215269986368) (lf 990910671452045360) (lf 119307280507029)) (node (lf 135801968320663) (lf 6863008536317934354460) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567320846287716380) (lf 972858889748545556) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050817) (lf 6789149493632830849036) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 963877535526600768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532541) (lf 1135026964140097626) (lf 532541) (lf 532541)) (node (lf 7047274535) (lf 972882534281707562) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 765693303735009300) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7305712375291212873748) (lf 1138823)) (node (lf 1564827) (lf 117660831187030) (lf 1564827) (lf 1564827)) (node (lf 516155) (lf 963865985285799982) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 12818645040) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3277173) (lf 1062939679261229092) (lf 2885787659)) (node (lf 101166412513416) (lf 837765192095219728) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611403) (lf 1135024762163822678) (lf 15906611403) (lf 15906611403)) (node (lf 8121147495) (lf 990900776048754758) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946361877) (lf 878297595049787416) (lf 1062942977796407338) (lf 1946361877)) (node (lf 3691405331) (lf 9150368770466037219352) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 1004393985764278284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653501) (lf 846751500763267080) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 95668451000366) (lf 8117540267814424346674) (lf 6107144219)) (node (lf 101717107875993) (lf 8043744272225569259548) (lf 101717107875993) (lf 101717107875993)) (node (lf 70925010313249) (lf 1004406082002976804) (lf 70925010313249) (lf 70925010313249)) (node (lf 3408145) (lf 972854491231944716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 6789167521225479897124) (lf 2483134469)) (node (lf 4362346513) (lf 10939662432) (lf 4362346513) (lf 4362346513)) (node (lf 141300197728417) (lf 100063075106870) (lf 141300197728417) (lf 141300197728417)) (node (lf 9224444023324234301610) (lf 1004406083345154104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3359103) (lf 972868784883105830) (lf 1155085)) (node (lf 3288686629) (lf 1116994970222805008) (lf 3288686629) (lf 3288686629)) (node (lf 63228026216531) (lf 122606552866852) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 972892981051457618) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 1135014318682636312) (lf 990893079265738800) (lf 5838659603)) (node (lf 3422855189) (lf 83570400542744) (lf 3422855189) (lf 3422855189)) (node (lf 2040025) (lf 1004413776973873164) (lf 2040025) (lf 2040025)) (node (lf 115457138689183988937637950) (lf 8707754990291166740488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 864791194952532022) (lf 8707809059874974351416) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 981880387553411118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 1062972118612672548) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 7305757406889440149516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 945846087204601892) (lf 4764803079)) (node (lf 1351717) (lf 837753097467133968) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 1135009369001164858) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 891816085010505788) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 11274838032) (lf 8707836071577133973542) (lf 11745222791)) (node (lf 4093943821) (lf 1135024762163740688) (lf 4093943821) (lf 4093943821)) (node (lf 14832787605) (lf 1004392885984198664) (lf 14832787605) (lf 14832787605)) (node (lf 136905708208312) (lf 129749620686943) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143619751945) (lf 89620667564060) (lf 6979878960) (lf 18143619751945)) (node (lf 65424633258023) (lf 9298275989428408090648) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 860280997248581652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 6567779557548658819084) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 8707773033276978577468) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 119858042454094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893029) (lf 1062954526560845862) (lf 893029) (lf 893029)) (node (lf 3326257) (lf 738671705970737172) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13745036271621) (lf 3260777) (lf 7305739405685070168100) (lf 13745036271621)) (node (lf 127005875314855) (lf 85768349646864) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777801) (lf 1135012667536048192) (lf 1777801) (lf 1777801)) (node (lf 8255332403) (lf 122609103093828) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570224147) (lf 119857706909712) (lf 8117369126630537445418) (lf 5570224147)) (node (lf 1071961176664260750) (lf 702645112269930520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834326425623) (lf 1004413776705437704) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 8117233999950018412552) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 119858043052122) (lf 1062970465587003440) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 9150404801462079504412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 122605479460884) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 8707610877302113878028) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 105564055928896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389140541) (lf 136350717116528) (lf 8389140541) (lf 8389140541)) (node (lf 16040911047) (lf 105015306240048) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 765693305077186580) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 846758097833033748) (lf 286725)) (node (lf 188431) (lf 1135014321366990912) (lf 188431) (lf 188431)) (node (lf 8389107741) (lf 9150404811357684154414) (lf 8389107741) (lf 8389107741)) (node (lf 1108016365720617126) (lf 122608163455024) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1188963496839159812) (lf 3244397) (lf 8707691955289546227748) (lf 1188963496839159812)) (node (lf 8486285992611741450374) (lf 100066832859152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979607051) (lf 1117012562409111630) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846315699) (lf 122610311200836) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 13087146000) (lf 7969822195638356869162) (lf 10403094675)) (node (lf 7583703087) (lf 92369177919512) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215052822) (lf 74773770788872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067565) (lf 6789140484234552836104) (lf 8658067565) (lf 8658067565))) (node (node (lf 101715631349897) (lf 11275206723) (lf 7748461271151486107698) (lf 101715631349897)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 1810589) (lf 1004393987374891044) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 7305676342096147333132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3293515) (lf 8707709960891962720276) (lf 1335435)) (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 1564855) (lf 1116988373153349678) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 1004403883919212594) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3424633) (lf 8707836070477622345764) (lf 5033517067)) (node (lf 7181033515) (lf 1116988373152940048) (lf 7181033515) (lf 7181033515)) (node (lf 1941645) (lf 1117012562409160794) (lf 1941645) (lf 1941645)) (node (lf 113038991888536552793096246) (lf 1062958376529264710) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 909824986230177840) (lf 10268876947)) (node (lf 837769598262853778) (lf 9150404799263056248856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882073) (lf 1004400582834143244) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606779068) (lf 74773770403848) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550643867) (lf 95668451147822) (lf 7969840217733447778360) (lf 12550643867)) (node (lf 136902151184537) (lf 981870487116922908) (lf 136902151184537) (lf 136902151184537)) (node (lf 843877) (lf 1004413778584485924) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 801717704049704972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3293529) (lf 7748398213060121411620) (lf 9463472261)) (node (lf 12953329817) (lf 138551552344160) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231119008) (lf 7896071256936496496698) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584194661) (lf 1004413779926663224) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537246859) (lf 3506559) (lf 7969795171841569341478) (lf 10537246859)) (node (lf 2885984269) (lf 105559559241744) (lf 2885984269) (lf 2885984269)) (node (lf 14698602707) (lf 122609103093823) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 1004423677678944344) (lf 8121032793) (lf 8121032793))) (node (node (lf 14429659287) (lf 878301993364799516) (lf 909830483788398640) (lf 14429659287)) (node (lf 3825508373) (lf 9150548914451132366872) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 990868890211549196) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 6272559594774731063308) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 100066497658934) (lf 1062950674377801784) (lf 51131384569869)) (node (lf 138001394393267) (lf 100066833203254) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 846753702739410956) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 6789203550022498926628) (lf 10134560903)) (node (lf 1026913085091496068) (lf 83569326358544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 47834057990151) (lf 8043744292016778559552) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722695729) (lf 1004421476776607804) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18143082815497) (lf 107214597963792) (lf 846770192460939306) (lf 18143082815497)) (node (lf 26941189349415) (lf 136347495694352) (lf 26941189349415) (lf 26941189349415)) (node (lf 14497235092) (lf 122604673695752) (lf 14497235092) (lf 14497235092)) (node (lf 8389615707) (lf 630578717843881992) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846089) (lf 1134996726765027356) (lf 990900775847247920) (lf 48932092846089)) (node (lf 101717107957927) (lf 92369446633500) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1004400583371014164) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 7748371178268217606156) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 1116994973108994106) (lf 990895279094595644) (lf 121506840682637)) (node (lf 35738222026781) (lf 981902377785966678) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 860288695306485802) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 7305649324896429572116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 972858889278455828) (lf 286739)) (node (lf 1319067) (lf 10939662414) (lf 1319067) (lf 1319067)) (node (lf 139101174472861) (lf 7896071250339426730030) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044900) (lf 108864469516336) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 92919001325701) (lf 3408241) (lf 7969840206738331500580) (lf 92919001325701)) (node (lf 92919941079177) (lf 117659019165712) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519691862294538) (lf 1135043453861691470) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 991347) (lf 129755190755396) (lf 991347) (lf 991347))) (node (node (lf 14161207443) (lf 136352529055760) (lf 7969840210036866383914) (lf 14161207443)) (node (lf 4362477585) (lf 92369178198040) (lf 4362477585) (lf 4362477585)) (node (lf 135804250415255) (lf 1062972116733624328) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389500989) (lf 8707610875103090622472) (lf 8389500989) (lf 8389500989))) (node (node (lf 7969714099905612644488) (lf 138549740404771) (lf 8117414167024857743410) (lf 7969714099905612644488)) (node (lf 4362543129) (lf 864776897878818844) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 860285396368900132) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 8707628891700623392780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 6272640672762163413028) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 119859854573658) (lf 2214830105) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 9298276001523035996206) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726091) (lf 1004411580500721714) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3219847) (lf 6936741474914936373286) (lf 13624254603)) (node (lf 129205167055019) (lf 963870381587218448) (lf 129205167055019) (lf 129205167055019)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130743) (lf 972888583004946506) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876933) (lf 981891931351760920) (lf 1062947375842476080) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 8043645190834743672856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510616) (lf 1004406080392364044) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056863) (lf 8707691939896383438856) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 1116988373152940067) (lf 972878680487919672) (lf 12550627467)) (node (lf 1116998273120780440) (lf 1116978477548699676) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843843) (lf 1004421475165995044) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 7305739392490930634764) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 8707628904894762926116) (lf 11074117765)) (node (lf 319523) (lf 138551552344176) (lf 319523) (lf 319523)) (node (lf 614467) (lf 1116994970222968890) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 105015709335608) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973579) (lf 13087014947) (lf 846767993974652966) (lf 1140973579)) (node (lf 7315218445) (lf 6443089936) (lf 7315218445) (lf 7315218445)) (node (lf 14698569875) (lf 860264503768612872) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 1062968266563772504) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 878307490923020316) (lf 103361072824368) (lf 14429642887)) (node (lf 499749) (lf 9150566928849641881624) (lf 499749) (lf 499749)) (node (lf 67626206978075) (lf 1062954524816015372) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056383) (lf 666609715228344332) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 1116992774085738550) (lf 990895278289092668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 102265856458810) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 122606687125542) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1062926485121695756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 7748434241857140441124) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 92369445945360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323209264) (lf 1062952873400983612) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10035244958226898321416) (lf 105564055535632) (lf 990885382684278826) (lf 10035244958226898321416)) (node (lf 91277957943850287122137102) (lf 1135043453861691408) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106587207) (lf 1004403881100640264) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 8117197971152999383048) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107194376) (lf 102265857007674) (lf 1062960569982206000) (lf 84628054252200188107194376)) (node (lf 135802102669479) (lf 783712103512260636) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 1004413777510744084) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 8707601870102859120652) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 105564055650368) (lf 1062970465587003460) (lf 121508719730837)) (node (lf 4094124061) (lf 1135024765116842070) (lf 4094124061) (lf 4094124061)) (node (lf 7449944167) (lf 122606955561002) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 747678905225494548) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6789203541226405904404) (lf 1204357)) (node (lf 1826977) (lf 138546787237955) (lf 1826977) (lf 1826977)) (node (lf 138551150198940) (lf 9298023799943902789678) (lf 138551150198940) (lf 138551150198940)) (node (lf 1621361844068098148) (lf 122610042732592) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 756688309476966532) (lf 3506545) (lf 891802890871013412) (lf 756688309476966532)) (node (lf 101166412513444) (lf 136350717116432) (lf 101166412513444) (lf 101166412513444)) (node (lf 1810635) (lf 9298140915524447191126) (lf 1810635) (lf 1810635)) (node (lf 1024101) (lf 1004413780866187334) (lf 1024101) (lf 1024101))) (node (node (lf 7748434236364146507923) (lf 878287699444989976) (lf 909820588183814186) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 7895990173451506008088) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571270) (lf 860277698176778252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180221) (lf 8707628889501600137224) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822190145161560200) (lf 837765199141748782) (lf 7969885250431186681906) (lf 7969822190145161560200)) (node (lf 106115288719529) (lf 85768350056476) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 846766894127480868) (lf 1827035) (lf 1827035)) (node (lf 3195149) (lf 76970377740300) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 8707610890496253411364) (lf 2483101701)) (node (lf 2214797329) (lf 1117012567442522202) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268019740704) (lf 9298023804341949300790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250187) (lf 1004423675128807474) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3473789) (lf 846767993437683750) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1135007169977434128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339945998) (lf 1135043453861691504) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781943) (lf 111057654505546) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1116982327987077144) (lf 909828284765110320) (lf 3691192343)) (node (lf 4094058533) (lf 9298023787849274884120) (lf 4094058533) (lf 4094058533)) (node (lf 16711885015) (lf 891817738975625228) (lf 16711885015) (lf 16711885015)) (node (lf 1007679) (lf 8117414143935113560072) (lf 1007679) (lf 1007679))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 7969903268128231079992) (lf 1286173)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 122606553202724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 828739304229896204) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 90164517273636) (lf 1006706695)) (node (lf 1368227) (lf 92369177477136) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1116994970223116346) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 1062972119954849848) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 107212852920336) (lf 8707709970787567370278) (lf 5301723143)) (node (lf 4094042125) (lf 117654187327504) (lf 4094042125) (lf 4094042125)) (node (lf 8929206034056095482002) (lf 1004384089891045384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477912) (lf 1062970465587028060) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 13745439023113) (lf 981891931620196380) (lf 115454224400432) (lf 13745439023113)) (node (lf 1499191) (lf 1134990677303361560) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004392886789505044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 6125057699778824273932) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 864793393975787578) (lf 7748524327043827548220) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 105564391473216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 860261) (lf 1004421475300212774) (lf 860261) (lf 860261)) (node (lf 3457327) (lf 8707836057283482812428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 8707664933691781955620) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 85767141687312) (lf 96218610196615) (lf 96218610196615)) (node (lf 1777863) (lf 1116998268757999680) (lf 1777863) (lf 1777863)) (node (lf 942131) (lf 122608834625604) (lf 942131) (lf 942131))) (node (node (lf 1204243) (lf 13086867472) (lf 6936777505910978658346) (lf 1204243)) (node (lf 131403384938639) (lf 7895909108658213191704) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 122604673859592) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315739) (lf 666607514862911496) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462601) (lf 11275624526) (lf 118754235842608) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 819740899323330588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067548) (lf 1004421474092253204) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249018049) (lf 6936723446222775697420) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 981891934036115520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575901) (lf 11275206752) (lf 4362575901) (lf 4362575901)) (node (lf 7986798663) (lf 105014769811498) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 6567806583544469602324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 801722104512135188) (lf 1204359)) (node (lf 1826971) (lf 117658683834454) (lf 1826971) (lf 1826971)) (node (lf 516151) (lf 9150548926545760272430) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 14966128688) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033271307) (lf 3309941) (lf 7453376408669798318116) (lf 5033271307)) (node (lf 101166412497032) (lf 864786790262095888) (lf 101166412497032) (lf 101166412497032)) (node (lf 14832722061) (lf 1117010363386036310) (lf 14832722061) (lf 14832722061)) (node (lf 8121147479) (lf 1004423676470984774) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893637) (lf 819744752580083736) (lf 828760191729549360) (lf 1677893637)) (node (lf 7718002739) (lf 9297942723055982067736) (lf 7718002739) (lf 7718002739)) (node (lf 9076798001593970114710) (lf 860280996711710732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 74771354484744) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959644179) (lf 107214061289518) (lf 972875383026942002) (lf 3959644179)) (node (lf 136901614297257) (lf 963856088607408156) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695256) (lf 105014366863396) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3457297) (lf 990868890009862156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 6936741473815424745508) (lf 4630618117)) (node (lf 6509830161) (lf 13087146080) (lf 6509830161) (lf 6509830161)) (node (lf 869299194305118368) (lf 1116992771199860790) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 105015709040696) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 3383707) (lf 990883183661023270) (lf 1140957195)) (node (lf 4094042155) (lf 1135009369000722448) (lf 4094042155) (lf 4094042155)) (node (lf 50033618214931) (lf 122606687084582) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147497) (lf 1004423677276291154) (lf 8121147497) (lf 8121147497))) (node (node (lf 5838921751) (lf 107213659275292) (lf 101162049536048) (lf 5838921751)) (node (lf 417829) (lf 1116976278525296664) (lf 417829) (lf 417829)) (node (lf 1777817) (lf 945832893937762316) (lf 1777817) (lf 1777817)) (node (lf 2105595) (lf 8707836055084459556872) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521677) (lf 878307492667850806) (lf 8117540271112959230008) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 95668786823214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 1004396186532397094) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 7453331359479384997900) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 972867685371478052) (lf 4764852231)) (node (lf 125905424130181) (lf 864774695634010128) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459221259480481796) (lf 9298276008120105762874) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 1004411581171810364) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667109314694) (lf 13087604752) (lf 8707854085975643488294) (lf 95667109314694)) (node (lf 7315365925) (lf 119853210615824) (lf 7315365925) (lf 7315365925)) (node (lf 14832836757) (lf 1004393985495842824) (lf 14832836757) (lf 14832836757)) (node (lf 1153058410315055288) (lf 129757338239080) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31337759285257) (lf 107212853608476) (lf 129749620391984) (lf 31337759285257)) (node (lf 65424633258007) (lf 92369446354972) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 1004396185324437524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 6789140486433576091660) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 102265520914490) (lf 8707809062073997606972) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 11275075662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1062972118746890278) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 6567779561946705330196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 7748461263454904713252) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 85769423388688) (lf 100617059360903) (lf 100617059360903)) (node (lf 14497136776) (lf 9298276011418640646208) (lf 14497136776) (lf 14497136776)) (node (lf 7718199347) (lf 122609640030276) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 119859854393360) (lf 6936804527508742930474) (lf 3422773267)) (node (lf 1071961176664227982) (lf 9150287705672744402968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 1004418174752014344) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298289549712696230074) (lf 8707529810309797806088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307817394325) (lf 119859855032410) (lf 129749620686896) (lf 119307817394325)) (node (lf 9076653868811560468630) (lf 9297978754052024352796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1062954525352886292) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 765688905688498188) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 107215269527616) (lf 270363) (lf 270363)) (node (lf 68723839311901) (lf 138549740404848) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 122607492284464) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 765693307493105684) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a96207877508894a8e32b86490cd94a863b28432a53f163c3b685a2a53b112c22ec5df08b94a6e37887730eb54a66229859908e94a5e12a805104cd065e2ee909c8327064c1088196a52b045426b4363883e0d8a949c6e110153cb620d8f2ca52300e422e528f88a601bc23a528d86ce4702945c02f034608aa944c7fb250722fc3e9527f90c249d645a87b4a4db091c0a38194a4d71db42c78655097219bc932d24510511bc637886ef0ba1498e319866084cb0954132522784ae0a1a8e0c257244d111e21187770736111a8dfc423088d46ee10280f0a36f06742ac51af8dee13342b050cb8b1e090479685a32047200c433c86910cd3cb61208436910f0134924802e90f30514123839903291f2637681a1077d1e4602884ea8f0314f436b41fd8d12045419541fb83f6083c0fe477d8bf6018c23746e1915e1e420bdd1c10ba617042de817b1e5a21e43c091b7089e1b84840824d110e432c2fa805b235e49ac3be87c904e20d5c1a9833f204630d48c4488782f61b8484085c10b7a17ac4438353069e0cfc81191a723120424196832b0786054488382c71f6601340f58133032a091c8d9c64f0831221e0bd847f0b7e16e403a84748f0701d423f46e182f63cb48d788790f0246dc22785d30bd2470c22e880d0f06221c30d913b0cce192c38682db237e12947d946dd8dc21d0436e4879807246ba3c0c781089646ba3c0d1af236616fc2dd849524c649b4406878310ae1e0481184990a8a46fc8e1870d0aea070c24d8fb28f03151493191bf236649b4406878310ae202c3c0879110121df441984990bd6499407b8879021613148dd526582f63cb42e085bf0bd201448e1802f0e1a01542ba8083036e055409952638af246cc2df85bb092946ce0578fb30172498c883417b82f646cc7d980ad220e49d42f49264a4df20544045265a4de42028d9d1b30cee46240bd802524ca470c93f82cf220d49fe93382e3234d46ce8d991c30bd242040bd92651f6602b4938526582f617a484080250b8216f493f910705ba0cfc8d39265231149fe2f482c7210146ce0bd85d3235e1164404877d236646dc05c80af220e0b3c7d94459889611628d9c61b02f646bc22580250ba621b423c91b30be616dc128927f220e469c05682e31f6549fe1288253220e499c8c4527384ba17aa43cc6750cee46ec08a918882f705ec840887900920d4c811487982f6420493985c10b7e00bc1a9833f204604248c4417ba4fe3ecc0bd887888c3112c2304879a35e00fc225804b0ba617042308879101505ee2f4817b238549fe941927f234d4a1e3338610a507012c2e09285204646bc22585e92386174c930913b1016199c43cc78110f2098414786110bea432a939c01324e64a0c8d391af007e010c7d99023250b07ac0655283a4e649fc8408045235d49fe2f4927f23854a0606581d303be08aa93fc2d9227549f61e4822aa4e749cc8838069219646bc03591b30be6113402a85d308ba20243be87c9049e17042dd82b705ca09ba93dc80d24f322844435273a4e642042f49275a4ea470a93bc1e5019549d6161913aa4e7007c2e085bd069e0cfc8d39189065a0f0c938d10724df0af489d526d8ba6117a935c80908c149a635c815106f5499e2e085bd24cb0f0c1965263859e0b1c8e185e92101207e40f88ad101105ee333913a82e305ec0b8822aa4c3178c0218460a4bf1a1c37e832ca4bb1ae40a8851aa4b708d410685a10f7a22fc42f47a591161e9292cc20d109a22d43df52578426084417f875106f949563798560a4a7494c16a82d31de5494e77182db1e15494605680caa49f49340be8132a49b492411581730265492e8d6828d21ad492608381050455491e12a828d04c1208630987cf90421f2217ec42905f91cb60e981df018e1f3a395c72b0e7e1cb23e7d22f04551e363c687ce9037217440d5245917e2232921c8ad103d20563be8814a483001c00085f504dd208645688768fa322b43e84817902e208288bc147045520e630e861b222d1e163c28838a47f17cc236523d8c2648ee3c08878a473184c2d68698902f1e0440b47cb915e1f2a413c5e923e10be621482f88f131e244135237915a1f2291ac25504d148ce2fa8612a46321943cfc8950f3d48be0a5814f005d48b60a68149005d48ae0a18141005d11162118444a4531bcc0d48560a44f01d414452258812091422252238fda22fc4584435883610d261ac10906552c9e593839107062f2a593cbd9070e2f0a590cb27186a0e4c1c38b20986b2c9c61a838516692c9e1c88383071e2c9a910d21f1efe0b84879521f85aa0b4c15e8f8ea43b3d6c83282cf2071486e853905f05b63da290cc2db0582445290bc211043207e290ac5d70d921a62909c213043607e2841c34f210548461b383aea41b095c2e2832305154816904920d240948261a29208a40f0d14903520f8e8e1cfc0d383daa41b0cd41a49068935b26b4900c9ff11e60c344cd49ada40226b41848906a417415419f9120a40b4814904c33b069e419a903c34f20a5481683c833f2301480e1c7839112714806185831511c547fe3a3874523fb01b4038822aa3f71d1439f81b30ac1116e225845a808301048fd8033006e3d0a8fdc0411dea00f47704041806a00ec0208ee2a3f30b8c16c82cd1efd47de16682d905be40e28fac2410865) (ReplayFast.packedGroup 6 0x109c99551b788524c3a865c04d25013e3e22a92c491934afc91348c78b1e496a462c5d724710a1e12b828686bb093c1ae48c388524b2a460c25725d122fe12b9310917b0b5c7c748b58ec24a8a459c41b2195117e01c845e915f0b7c96f45f9884217e2456c41b254122a62259290914316448db4895842a495a434c44d247d2176023927690a31aac3c04437883610da176c42105d90aae12882aa8b47163c2d14469889a11a2237c44d08dd0d9620f836484e3093c138426d849e09b2137c24f04dd09ce127827285df1084177448d889e12321dec41d0779201e20d91f48867106c2194431883610c2217c41b085d130e22884c288d71134235446d889a11b2260c451098115662c88558896f165425b47c1900e1f02402c80710091fde40387f68fd7201c3f547db900e1f6a3d8c8070f611e8e40387a2841b21a410647b990d21ee2417c869105d1fe643488508f4321a43d047af90d21eba008c7f900211f763fc87dc8f331fe43cc47958ff21e523c3c85d0f0d211e42e884691272254449482d912a20b23ebc8950fad1f8645487e0907b22a441e488b916a22ca426c8b510991fbe45a87ee8fbf22d43ef4871917e21c23c5c8bf0f15212e45f884a907722fc41d4829917e20a23f6c8bf0fd91f8e45f87e28d4f222c353489d9116227242cc88b10b12116445884490af228442b48239142208a421c8af10851f1e45687c68ef722b43bd4833915a20ca39ec8c50e792296464873c9147230439e4883918e1cf2439c8c30e7921c645e873c8d4f228c353486f914a1a9a314c8830c5116de43885b690db21bc2db47c790da16da3e2c8730b6d08363e2820c8f871f0c10647c18f8e08323dec7c104191e2e3de820c80231e2c00847878f0e00423bfc77f00211dee3bd80108f6b08d42c785a310c222d43da819b03961ba442f88bf0fda0d041df43bb883a0eea1dfc41d077d0f0620e83c08aaf16442ab45038b26140a282c5930a09141e2c98506896b165425a44b38b2a12ca25cc5950971122e227848a891f113c2474489889e1222262c451098916862c785a08b3f163c2cf530584824c1277ec4251df949562cb9254a5e30a3c97852db88464b6a972c25725c94ade2cc92b6a5bb109496e528d8c0a4a32958c25525614cb611f929e9e5b1dc479652958d124a52930c44b24c1497e12d925e8f9310743e4477d889a1df28d7c597235d48a62c19228a48f014492342fb88520bea180c4290601098612a826084c7095413142b384b20aca15bc259056d0ad612c82b48abb165c2ae449588aa125261ac25b18690de6213837886fb109c1be437f884e0dfa1efc42507bd0f6621283d887af10941eb428984ae0a22142c25705090a2e12b828a8573096415c432784b60c9a195c25b0655135e22b84d68507095c141451f8b32147a28ec5990a39146e2cc851a86ef109c1bb437b884e0dea912c42524490cbe12d832e8653096c194432d84b60cb215dc259057511d622984748a2f166428b45198b321462220c4230881110e2118442887f108c21f45658b2e15922b0c5970ac1157e2cb855e8ac7165c2b1530d88a64c32983c3a1260d4c0e29c9302a5a7096496952a5848a4a9292ec59924b907f612d81fca4d3109c934532ba4ba49a426584c906594ca60b5932790c61eae45487aaa64b470423f5323825a063a990c2f901ba025a3dfc7bf04190a1e2dc8783050d4c7e0218460a63b1fa441fc869107d1f9e45487e6a63701b411553198a7e064a133c283050a004c2dc8266a62f204444f5315848a1112989c24708894c46036930b244d1e0e0348782a61f1d6c17b822aa61b01d43028474a617037406d802ea613006c2df8264a60f109c357814506f54c162c787710b410706808914d03823e7a981c14725ed0f9e11983e70336072a980c23510d6072c3ddc8070f754bd612092f4a5ff0c3c1888a949dfb1bd41ec45a58b1e169277dc427028a0dda453c8a9114d3bbe77d8eef038a071c7704eef9dfa07047774efb9df63bac0e18f36a5fb01a40248096a5f71d043a48722a5f3115c2734c4b98962e441f28b84a5ef166435a84710a394bd62c787710b42408c21a43db884a0f6a979c20f04320632978c04b25df01a404b52eda5c2090c10c81f6a5d7006c0118096a5d34b8c97252e7803e025a972c06905114b8e30185ff0eb54b86121818c98970fbc1fd8c4aa5bf0b641718f5aa5bb1bd41ed52db8eea110a96cc5f300ba184c922c08310eb21fc3c9c85d0f251f4e92287d28bf30344177435d8bf219ec1ae85b704e21e3443a43dd884a0f7296bc4250dea0f7296ac1a703f14b4e31d80b905710bfe21482fea5a3108c122843ea59f4b3c7c78f8305863f227c7d1f9057e3e3a967cf7f1f2a0b347d1521985ae4862966c5d90c254b2e17d92c98cbe19742e852c789de14ba962c47508fd4b0e57380c3175d4b0657f80c314d53d467a8816702c23d2a7a8cfb302be3d4222fc5d908bd4afe12a828d06f60a2a95ed0051e36058489d52bb80a204ca95cc7490e7e1b7a95bc1470a35117601f845ca56b083c10c818e84d30954134481190ba2042959c20f04320652958c04f04c109a60278268a55f204c3d3c7f90f4d4ab62e185c50dfd4aae2dd85bd0dfd470630291c0a5531dd439452a78cae108418680d105d9223e45988b5111d)) (q (ReplayFast.packedGroup 6 0x1a460fe84e0863f1a445d7869115ce1a44a1b831f18ed511624993958362158a64dc01f026521be3b082310c921e8e06193108a031f04418431f84624e542b3856d194e0c7c18986fd0366322c3d18562863f4e542b687610462315c0cd86e9288a322c069865519360c7c3cd92c301e10c7e2ca841d0fda20a43c5887107820efc25b84b9014e189c18f85010bee123c3c4886ea88b511461f8c8b01a6195464d539586264e549618f9f0c92129c8be53958af2329c0ce86e72729512e196837aa89301e407947a381a6195424084b710624b0c3d180f0a88f4d2c0795445861a2fe4a1f8c269937165420e831b077e1fd43f7882f041a228c25c8135026e04fc34d846316aa326ca21c5350a39510637486e718a550fe1cb91bf0e821d0c8fd53958ec208c432480c3272950f63dc87f4a8771fbc3ea54398cae09ac2fc5395a72a0732a1bc69119614e5e9cb81caa67f19241898763265a4cfc4328733247d50d64328893116b0c1c45a54018bb211829f2c04d24a14f4606181cca75f013406547b58ade1ed25bec39717f91b963f686e5077e0c6c62046e5883a1fb43c583bf026a0c641bd469196fa1a445d9831315011a463b182350ade4f743da885f10c22194414888b11264ebc486890915d62af434886490e2a1b8c39986e50dce1a5c3358ae3036615e42b1848109322b4c25991ef0be64b34436d23b10d94ebe11a93dd10ca1e7c43092750ade2df49e893af18f6030c5fe81d101da046408e807916b20e8c98c51bb84ea0bec17c875123754f4610280e303994dce25c84b70be64f9424751fb84ea0bfc8ddc22106f92df63b1870123762e445d98a8126e6159c2b48bab16fa105c32486fd03662e642b180d30caa1204a004b7d888a10fc5be839716d12df639f8b7d286a2e140d993d123f550d61db831b224250ce1948327022246baa18c4c724b94dce11f87630b462184432888b11264dca8ddc763046a15bc9ee886110ca49d4445879f112646eaa17c799102546ee8dd8aeb26e719249b951bb818646eaa16c613285748ec405540980f25022a14c049266600baa13d333012d50963fc819d0dce08342798556a84705140c8535b84824d6aa10c2b7056618ec9cc541f809650762f49234a83721344305419886a0734a0bc7b91005505606980f0a8271954a08c0d32621503e1098444a81b20ec42f85a4a7a7066c9e9540b83460694017540984d60a729e9c3f327a5501e0d481f8a80b0dc419554038f3e1f0aa00c66d24ca12da9ffc88d0cd94b5e0d392d6a7fb1ce43365327834604a40fb416f8b4a4c9c0b753ed8cae034441888290f461f6c44693eca7f7195c068885f10ca4a0c3cf889327db4a9c9f680f0a7f30a8c87353f78d621d6a9fac65b096d1a0e341875aa7e7196c17653f1848a4b529f7c0bd26e14fb6167866ca7d7014491a53e990064f9e43385a4a7cb1e243e253e381a2195c98853e187fe1d9421a53df8ea20c029eec56f0ec6168a9edc77526254f663a583dca7af101c9d753d583364f4e37483c0a7a307f41ed53cf8c620ad288bc599222d16de35385b6a79b04ac092802ea7974c2c115537990e620f4283534d819a08149bc46a3a69a19b20cfc137083a0c4c11f876d0b1e195406993110cda030405f8897111a1e84417820d10e203cc25c819f0d4a1a8c03d8011103a11ba9e4c5a5264e05b29e3c73f0e86158c2b092d3099e4c2c17e53c5819204c40fa533f8eda4cfc99653bb81864eea9e1c26b05314f0617c82ff0cba0ae29dfc0f5277b48c42d253bb8626034415180f1254e4ee6941879aa76f08840c653b588664d4c0b653b3a45a0df29d8c0d909714ebe2b7935ea75b1bf42b253ab848e0e8c8df535f846a0c4c061932d26be219410293a98f3e03c29d3c14506f54d5e32a9356a74b005c19553a3861203449d0c43526da03c2192c6f903560c941ef53778cae0c2c9bb539f855a0be29bbd377273b2264336539b8f6e1eac0b553998366158a9cbd2750f7d4e5638a88bb8f7622ea9c9c1a10dda0f029c8c58709c14e3e1908376a71b05141be538b80d2489a9c4c2b707bd4e1e99f85a2a37746ec0e65385a6da10d29c1c46300f211fa9c0c5e904c54dfe0d48562a6bf08d49af537d848604b40fa53658caa4d9425b53518dd222d432b82a3111a4a0c3f6935105d94dee0d986fd0ac54de61e082a105f94dde11993758ede10d29b9c7150e6619b29b8c63f09554dbe079936d8f42200a9b5c599098e48a29b4c77108694d9e0258264a6cb120425553638c9e1c8a9b0c1c320254d7e996935da4fe07329adc771086a4d6681185a2a6af034c25b5355a62e116244cc80511314d369a685a4a6a71ebc4015351840a0f029a7c5a3269b219c44b534b90521e6a987d30f0cdd4d263c2880ea68f1b9c2ab534581a61e2a9a1c88f0e294d061108194a67f1c544458860a67b4cb491880f2a67720443e25339a28243941678f92a66f1e2c42f5335848a46fa999c06500ce08aa998c7870f894cbe12391bea6570834441531181e219b4987c7a311314ba600e8096a5bf159c27552cb84864afe29f9322a547031c01752a181a603ca948c04b04c14a062f19056a4ef3b9c79482cf1e21496e7d0917f059e43c292bd2510196036c17c523f912619b23fbc7f710d548e608a868906591cb62cc872ca3eb) (q (ReplayFast.packedGroup 6 0xc343364b2b86960d041b14a01a736074218fd43d0395067e18f819f140231ea519c14906ed28065008acb1406161c5958425034e2cd451983af0d224df405e8c770b0e192418993c50ec22804501823f267e4f8c2b48c1518e6165ca1b93ca94672cd4519839d17b128ce2c38b2b1596069c9e28a3298a30be4156922c966b2b2c2c38b2b0626069c9e2876118a228ce5198b3498a3161c5008a03025a1a449be8191031a02f4290807918ee08fc9df4a33946631da61fc321261528ce11b8761267e15a463986fd0ac628cc63284810b4a034c32a8c0b896e301e416886496572b2c5958c7696fb068c09481f49657161c38084130626192499f91510ad2129ca038c729467280450185210a4a1cb46364a3186361f22458c13f116126ce0848326916f054428e48b18b261074352831b06c61fce3f588a4877b034c0688c18833f161c0cf890b121e2b9c57583bd0fe610240d3922525aa07dc9e2873f0e86031c094812d07ba00bc32488b1154e0adc183863122a122c698586e48fe70ef42118abd0fe622c42b48ae3116e4d4455348b78b0e06a49e28597121e242ca1b930b269a08ac34892a3076122c63b18abd0dd2192438a88b7112619b432a8ad28fe72af437483bd121e242c2118649060e2a9c54b83a3072e29ac11d87f10ad22b8c0d48587278a1fca3f8c763270d1b9617f827704fe0ec21dec90f1216161c21f91bf08121d1455e8649077a1b942b48ae303524d449e293c7154d1b9655e86e90ec6242c38a913d069622e48088867025a29ac11d83850b422ad4290852523ea2b6a1dec43f08122af43748649237e1d8c487890b0b0e0c1c5538a97287e2ad418d83bd0fda22c438a856928962b8a1decabd121e242c2c387c9077e2b8c0cc8b7c833f161c1de86e51466067c5208a430fe210240d3922525aa0c4c9e281f70e7e1d0c063812907ba00bc32491ff22a218c415b89afa6160bfa3f8ca330ec219245fc831318ae0e042c3842307460e5c5aa8c3f063604dc3f88ca7286644bc4d981a9135d26ce62b8c2705464f3c87149af8b0e4f145218a410fe750dc95147f18626315c3e487f10fe61f9c44993fd06c5067e2c38569062619240cf840925aa129c8a8419f8c920c4c11f87610b0e108c3808a310b2e06a48d793c5286e0cb451a819f07320e8c9be943b017a031c34893e3005e08ac06e8bc0833f06a42c391af062650dc19693c50846067c1d889af17824d445e949af946a262c9a6419f946a1924189823f0ec2108c380839728764a8c0cf8b2b18164fec2d285210a4a3144396c72d098e1d242b0419f8c920c4c3749351135e26cc58e8c07033e3062a1dc5cd0b82273c4f3865118a70c6c8974a3588ae11542af4a318c92510451883a317e528c66298a31146a2d3c5f983971876067c643534da6164d32a1bc1a90b0e04a426781f50936157a9a6c597045648b41b694450e960bfa951c597261608ac951874b0cba511401782b900e20be2951c2fd05fe4b4c13b855f098e054a627c31b224128ce372843f081228cc5208a4318ae0c4c9a88c27189e2d540968691191b14fc0c84c4f887e10245fc943f18ae50dc61f4c2185464a9ca1d83c0946746fc3a1873f087e10243b08587047e15a41898c4f0dd24d449518c8d146606a42b1849b26f928ce096823f184228dc51986910322063429080790b4a217c43287ed0f3e4d3407952a386264d4421f8409237e161c9518bf31782262c4c6944a989f0c4c39f858713ce27a462981a90ac64f146278481278e034c32a84b727da302a951c43f081246fc2c39351254650dc61d8c0713a2273ca25c1a916f950de2c383850636447c19381fd025213a2951d1bf0e7e1d0421f84090b0e50fc4d889b5184206a48d794450ac24f1491684cf289532362c3893712722cac5a7935103522c745bed3c5278d1b962c3933f0dca2df4189914c96fb1d842048c5706261924374871511621fb45be839717f12df662b8c3f06361f248959433194d1b963b0843f0812315c18986490dd244f438a88b125060d2c808812d16aa0e1461f8bf9287e309c15192a6877b0ef45ac853f1492292c348812d03220e8c5fe46918b0e08640a1814126fa4f1495143bd99621d8c1de85210d2246fc912838118b61b945be8c408dcb08fc29085a510c61f9c09b831b06c61a942988c9e8d2308fc3b1858f0b0e1d0439f8691195615a437385a110c6217c43087ab0fc2222c38a86e518b610240d3920f087e45340fb83190702046416a83548dcb1fb40d087c9066a0c6c1a08c4102d6081c5be86e4877b32c411f8763149629242c383bd0ad232ac0d493c50d221d2439f86fd237e316c1c0872d193e04e429285a510c61f9c5fe839718820c6c39cc6a506c51cb6263855f0a36124c9174691835208fc2c385630ac2323424084bb098e034c64f81390a4a1694431885f107a20a42828739096d0ef665885870e5a46fc9128bfd072e316c620831b0dd208fc3b186912256168c42f88610fda222c1de82c30e291cb665887450e8208fc3b18a4b1492161c2119437087647842928c9f0e5a066410c81a9034e146c65594410976155c425944d90be168a396c58703f24f140fb80c7245e04a4396851d00de00baa1bca49087e1024a1b91f5193e14948ba830517fa50fc615543798b631041c2831b2316) (ReplayFast.packedGroup 6 0x1af41d94cd99a365384a8a8db51b46362c66c85f300ba22a4409880b0f2a48ec04086112a52199c2538db8aa573824a958d1aaa5f07ac9d7552d808a00e466c552b857a54746f655299b1603a468b55278072549623092930101379e15e951d1bcd548e01c881310161e5491d8083071a4b32a90c5f30072109c211881310161e5491d950b259a547e0aa86bd16415466a708e730be63824a8d86110cce5462a87c7470eaa0174a8580810db205542148423061e0c146018c14aa0f390c7008d2900ba5302676c2c1199d33a6a8b8ced2a0e33a467c942ca9f7533c43f4ce9aa2e00c40218cd3246a16f4a87833519d1394e7298e430be653eaa8ec425084e10a4a6ec2b529ba0acaa8dd51b0bc63a22a8dc5d50bb254667478dc11bda3824a6882c11a61545e1478282aa2b54542ed85d91b3d545674485e71b69544e3f387bcaa23040c3bd550f884a109c084832e8bf30c3459a87d30bf15436a708da3298a1b3c23e8daaaa17017404155078d9233b2a60c0e9010138aea808e2b2a02538421384232a0e368c6c783351b26542466c803900ba19dc19d8d9929821c042308813101e1e5444e80830d3253260aa94c8aa130a441415507aa020cfc6fe82bd1b823792715cd9f067e38aaa82d23b2989540e02e815f010554062128427085253fe19483270b8a53f600f828aa9f74a1c7004cf9a9c2109c21485ed0be60a2c0348cf88c7b1d3c2128759084e10a498885c30c7a0a2c00e82b2a623109421482d505920ad46f04e6d806e17cc02e84270846204c40587952476020c04086110c26055419883130d7a0ebc7004d7f86264c4219bc42508460b1c19e83371a9e35fc6ac8e6ca9f3109421494f78c7602e415d54f5907e220a436c86d0c2553ce30e87c6a9e3189c24654ef851a4a5a9f3d3e70fd153b62948c90a9d714946534ad78a4e14a456b54e995b629ac2928ae6a9cf109c21183aa9c9f36d41468e4ea9cb165406c820ca9c7296c1c58a5ea9c3109c21494df8c0a01d414554dd8b86536e00e828aa9b3059c04144698be611a2a6bc0a70c4e123aa6ac7e90f5e05aa601c4270852108c601838d1629534e21284271bbb0454344832e9b9731ec1c68c328fb71f6c4524dc5884a10a4a654dc1884a10a49e74d5983d6104268dcdc51ab2377468d8dcb05b2370268dcdc51ab2530468d874f084a1d1c211841103e21c8a68dcdc11ab2377416d8d1aa99b14d40c754c1884a108c2094d858b0e07d26acc4250846361420994d31ab136166ac94c11b0a5334a69c3511b955336a688425042a08742118721299953462f482689b8b109c21289b31b8a5344a69842508461042a69c427084a26cc6e294c11b0a01443a78747084648d42f494d103de1c8c20954d18676372aa60d4c1067e3712a67c81108c153360fa8410a99702b415954c98d7a0ebaa63c5f300ba11baa62c5f32599530e33f810309855306212842713660d4c6ac54bf884a109ca5ec329064e16f400b82648507109c214806905052cd632b8b34a927149ca4954bb87f222b2a5cc41d0dd221c2a5bc7e30ff552d63b7823d062a4e82343c25904ae0bea341c6870d0552ce3748714a893199ca24847ea7eb03649fa54b1828e063a605c23f01a6302c2d254af848e10faa56c05b0072020c949845aa95704e43b494a98476529e0b587ab10c61692a52c1b30dfa1582a51c7730db54db69b68436a943066c37483bea93f1adc1bf549d8ec615a42d151ff8e8647fc17f5415847e5052a4dc6a5027e0d92a4cc3a5291d525e17f93c10e8648929eac40705464f52a4ac56f0399524e09c869f0a09228e3f788a2a923179c230548f8eee46faa46c5290a4a328a443c0ad04b2221a9aec235033a15ac9ae85a0a8eb0e34a3a548b871a04dc3508364a913522417082db20c552267d082d51ed9521ea438f9305aa3d7aa43c2e105b6414aa42cfb905a6421aa41d0ab22fe0b4c7ec54818d8e1b2c8e3521b8c921fc27ebd21b1fae0b8416a8f9c9faf45e41698fd6a8ff1954438547d82a2147a9e4c23b279151ee2b48b00a8f31b9c3f85477847605b2a3ac13728cd51ce089810f045551c62918af6a8df2d742918b48a8db0b6c854546b898e145aa34c1f925aa069415c54678ed208ec29493c8a8cb08e41fc8765071e10caa31c425034e08aaa02c1a707b94afe5ae8569169d1a461218691257d48369069404a8c3161c9e28b7d005d517e3b686490dce15a438a545d8bc6118498bd3170d31516e1638d8aa8b341547ca82c721cd1ce609f8738a7270f941519392a8af078492447fd87821ff421a536985460f9437681a126d20f043fec7ef0ff951560569452a85b50b423054538c620ada944d28905d94b5e20692d6a8a309049b4544f8b161ca2a25c1a725b951161c18ab4a88308f4953876f25061fec21b4c218dda30829ffc87127fd50f62dd85e9002a1254255543b81a608c4a19d3dd282748c40785407a02207ac7cf54038eda08fca0953fd827e1a9410687e906c54f2e06e827f05fd4efe093812f005d4e6ea0180f082b308fc2c780f30f361e7c3c5886502b216929c3c0470195038e0cd841d04624e1c0e480e301d21ef43d58168a70f1edc3d987ab0f1603940b4534d80b609c2951c2f904420dfa8fac639057131ce0e5820302d131b608e822f0395315e3738714966b)))) (q (q (ReplayFast.packedGroup 6 0x35f25cfc599173a324c72887450ea63b2c36f86cb168d2e765ce84a3173e353476f8c9785b6387a646c0d927e52e7e2528b9d99262e74112821719192e7676a8e51025a2e7c5ce8c918e9a1d14a844b9d973a16642cb8c96973f04b476a8e510e9a1d142cc859719222e7c2b68c9d2a131c8ca83c3492a033be46db4c97992e15ac5d24b9d8b32165c2b4856f17394abe9578122a9f314b4a77c84310155386a2982e71bf14a2606c865b2511504629f818e91471bb44518a30992750442cc8e1f192632641888be9074631a2649ce1f0e9a1d142cc859729c2324ca7784a7094a3b7c76a82d50ad236dc650936304d153be2cc85971926085c10f8d4d05a60b6c6db8edf1df2128c0fa8ed50ad62e82a70d4110b32387c189831129c20e8c54754e18b322b0aa67c76f086150462cc8b09282236dc70f94cf05a63532a67c2d5094e3b7aa08ce1f0eae08a42cc828d05fe2c5c1838b44a6d3204c3ca94112a153bd69b48d451a9a1b1c77a54bf8b32165c33886751a823c1608584d69deb176477a887f10223c1423052978bd24a5a9b4d3691a9951f608492baa8f7115c94a54198bd24d9a6a5c6111a9602029b4cf050bb21184405923b1dea1b0c31f936908fa3344a0884771a715046405923b10261e5440488150be6379402e861101021954189823728214da62ec846110261e549b4847d19a14da62cc950b295a4c4669c930d1a393c1602280431a32345477cc5e927d53bd62ec8599298a34e498692331a393b6e12383a7237d3a9e12b8255052d2be657c947b15f53a861ce837c9d1350ac3084e838bb20eca73ccad729d139ce031826e9cdb1fbc1df4e539ca60cfc1a08ef49ca73be41a98f049c9f16cc2624e4386ce0bfa71fc3c325a538ae1e18367064d383e261800b08dd37de379855c8137026c3bd4179831205e41154df1835215926f3c5f500b609ba6dac09f1b6937962f9805d08d936d630d848c9b470d9c1444d938dea1c926c7c5f526991f2e2f986128eff1f2c3bf4d6586ce0caa6aec6b928f9345e68b863d067e0d4c6b24d558f161fea33fc2332831040e081867f0989353e0b080829a970c341374d378bce34a602284609a2f18f468b8d990676363a68fcced2599345e31e8d8f1a2e109421183411ab2355268dc54709893446230929301051e363c68812999f533c3e6463d8c7a333c68b94d3084a109c4d98d11084a108c20881f109d134466aa83511b31333e2128427065216f46748ccf069609a46884ccf884a109c19383290b7a17242148025057619c4a5f8d1b1a6e333c1348d30999f09a4225825d049e34a468f82930c3a333c6a5845f0bea4cea68dcd1b1aba353c2128427065216f41344d5d889633a412e8dc129a2347c6ae8d29297e0a4c6678d4b1a46016c22f85f505ce202491b826e9abb0d2c6884d378c7a178c2ee8d9f1a3734c4a688e8e9a171184682d349098533e602d952699d3109421389b299c3016c041463d884a109c4d98353084a109c2148327065200942e482bb1aba0af46b04267813e189c1334337813e099e2a3848e84bb346ca8e833719c218f413382bd04b918f631e94f9066e099c68d82c919c354046f2463d8c7e099c31e8d1a99a7020443a8610866f099c68d83372a3a334c68f82bd1a45334e68d951d04ce0b4c1638de087671b3c309433784ce346c2138429066e01a4a84828b0b864c4412e83311bcd097613383b30bb6097468d8e2b1c450cde6748cd31a36547413383b30bb6118419b8ce10592129c68543379a36547413383b30bb60974a708e6d1be238ac164833699d3099c0228cd3aa56099a1d9cd1b1c3a099c15e83b28f270c0c9b443b3aa3a37da133cd1b19f2099c3c983b304ce34dc6c98da30072010c2ef8d0519a6346c9238ce89b473a2424d8d1b29c239e473983b30c3617cc2528e831c121754333861110f649e4386864a9b2734dc133952d1b3d34de68d8cf9aa2e367c68d95171b160ecc6da86670baa109c2148069051617b4679c61119db21fc609c81108b10ece13383b31b72129c13383b31a2e00fc6cf43b39a36545c1d987938f2600e40198d308f2733cc01f8cce8767346ca8b951b076600e40218d051a16334c2f494ef19d10ece2538e8e84cf346ca7083b304ce367ca8b828d1c1233cc7398e892a3238fc43f87932a1d1e5e182830f18251b863cb86e1010133662f9861084cf0ecc1338d9e9807205c24642679a36095c214842704cd0ece68d83b32a2e54546da8461101648eca8b95092a1a364a1d9cd1b19b2546c1d98d0519ca33e4230880b247618443338d0b1b82129c6768ce0876733646d18d1b2a3622a4a708c031c1e5484a8d88a910261e54a85815500ba0204405923b0765300e66c8da31a36546c454880b2476204c3ca94e11806390c69b8df09c87547468d4d379a3653842138429084634dc30886170bda0a14145828d00aa390ca8f80829a6f346ca7086671d4e129c1608d36980733646d1951b1152202c91d88130f2a01742f994c52a1602043088155061a0c5460183b29b47346ca8d88a910261e54a708ea11c3a54746fb805d010203a46a584a705863b6a1d9cda31a36546c454880b2476538421384232a0e0a341d986bd298a38740748d4a9b47346ca8d8257084e10a42538da31c9e099a6d1d4e1084e108ca628e53051a) (q (ReplayFast.packedGroup 6 0x16343a98699109e3b54a808edf0e1e39ac0f784df1d961b5c5ce80f70212130c71c81390a4a094c6458baf01aa08bc0ce9396973b000c0aa8133257601346db82e11a992cb60018155066a0d24596484f8a8e1c3475c8edf164612846fc884f1a991e962cc85971d82115c94a8e39068235f40858c96800b16642cb80051d82115c94a8e390f4a136c9f947bd907a1ef23d2c0030e8a16643a985971d961b5c3d294eb19291e962cc85970a4e53b2002c5e308c2203c44e88091066000c33a84c1098a03ec6be80051daa2e743d286990a4e321a5cec0030e8a1d4c1c086d9173a1494643c4df1d952e762cb8ca709be1b2c76547a59daa35f400187450ea6165c09084df0d261b5c6534121827208ec2928763000f4ca42d040058006178c230880f113a12ec33a88091066130426280fb000a3b7c2b384e10a42178c2308809106619d426280fb1afa04040068003098204e440788130f32332c2c685972a0e001c38886931cd614f46538c87047615bc0b58bab0f5207ac3c58d4d01a60312003c52110b222742f1857129561a62002c5670bc61d343a285970c7e1c343918ca90d3214941c994aa80071e9475c8b9d0c363a340038ed502423b042a380030cea13140068005091e54a640f929c8007186c41b87851046203c2478003253904862cc859708ae4a5471c93f30b32165c22b92951c7204840938c9789ae16f419f93eb1b6d001e3d28eb9000e027c5a8c4a51a992bde2dd82b88963011c9284007800e35f425885990b2e2d42003c7a51d722e7430d8e8d2a522024921848f0bbe113c0908af7025e137426f8ec11d9612fc25e84ef192e3a9400380390f8e34242f6806b80d64a62a94cb9d1d1a54862ef8458aa3f202422c550f8f4e048aa86c1eb1cd52e765ce8d4d1dbe54342b38b9d1a9a3b7c090950f29a236dca83833f1ca238e40c2951baa2a1382a87c5990b2e35f42748b5188ae2d42a86c4a91da92e7676f8b9d2a03128c76a4c978b322bdc2778ea5261a376c12787a51d72113c090877b00aa016c94c8d090b7202540c082651ca20d246db4b9d973a00fc7464b9d8b32165c5ce8c971d82042ca8784d6992f159c09084bb192314fc2704b9d9afa3a340e1834124c238e440995150f4e3b0407d81228f4b16642cb8b231bf21e947608b9d1afa042c26b85c9092a02bc6a682cf09323b7a5cfc5c909ad2e762cc859708aa1e947608b51a52a0d0471c4b41859e35323d2c7a509363532429c01d11911e963d28d7d10a63b7c64b8b238b2e228605c863b0929214e2cb862f092a02e46fc884f858e54023d2c0fb00761e9476f849d1d1a3b540e18c908f4b213c01d80fb08a2048c3d2880f08ba3a32427c1c3092e3b52258c1210a7e139a090caf71682159c090870109623b2c26f84d916a235f47468ec101f619d4930880910661314373834b068239445ce8eb91142127424f884f10a6212c76f8d4d0fce201442f8707037a1ce4a5d85a116462cc41cd8b9e973b2d042588ecb16a21364760867509be35f407d8e8d24c2202441984c5033a0484373924315ee332c2c684a50946353476f81bd0e0e36d4a8f84fb89fa13ec25784ad26552d2e00e80ca89632d042c385210242159c57b8ccb0e8a16343a98b4b0dae1b9c59d8b9d0ec6148c57f8939033a08d4202950d1d82139c27984f10232072c3d9884b0f1621c42588558aa1b16642cb929509ba38e49f9c3411af92e763a985210e8a1b5c5ce8120a62f125c75c4c97859e37e2648c1230f4a203c9304b5189be13646be8e8d1d82010c93080fb255d035606a80d70ef504865a0858516ae161c58082350b2e2d4464b8d7d19223b7c57b87450ea617749f986bd0dae13647468ec102424a7425e9316a8df227434c53f396ae2d042b38af70b322d74a37869f0ed21684431834b114e1b4264bcb410e8a16643a9858509be2d5c76586d728dd2cee59d8523167d2d2e2cb8b4b15ee1d143a98ecb0dae4fca648c4a316833b542cb8c9115f2546c6be952103d635345a0870d1dbe3be4a864b438786104a5a0d51b1afa3b542cb8c9115f254840f58d4d16a204a464b8db7067e38e4a8a8ec10a8e3ae45a1832d0b92125405c8b4096873b546488c971b6e0cfc71c951b1afa165c57c952103d62d0c6a64c97aa42546c6be8ef91dbe3b542cb8c9115f207ac64b8d4caa433b54648859715f2085c10f8e6b03f20d3c6db94d11dbe0b6470f551b82320d0471c9509aa2a13a2648cc911daa1d343a28217043e54246be951b1b6e1c8c9c094d1052635340fa8e1f1a12070c0748a54aa3f11dc752551baa120d4c6be55158b32165ca3d5509aa12546c6db951f1a9a013409981092a29547ea86951b8e9a1d14a8b551986fe0ebaa84c74d0e8a54246db95179df21c8aa84d5092a2b0cfc71c5509aa1207ac6a6840d02120cb4a87c5bd27d654366db82d31c3d54263a687450e4d4fce2918b4ea57f11141d74c93802a1252648cc931ca20d2c6488d7c99271d143a986d91daa165c5cf92bf0d2639443a28217072246fc59b4b9f96ae2e763498b5495f32be45ce8b4b0ade2d425cec56b0ada2d5a5a1c3c316830b1c6fc4b2d9c7251f46db4af78b32165c6498e51173a2d045a18b9f1daa15ac2b48af716921d343a285990ea61b643938b47081e0e445964b9f992639445cf84df0696) (ReplayFast.packedGroup 6 0x136c28080e91c2918a630980830d7e1b0ca7a94928a03004401f85d908c2204c3cc86eb101648ec664858d018a06ec96695270d7e1b0c02c932a8023176402b8b4e801b16cc27e831d001e00fc00185d90b1a11844048813102a20cc3cc8823198e229467e8011098a003400580fd020218a432c86eb0a022d3e07095268a03140425b46eb807e06fc07380c48c5337945a74011998e00fc2ec8461101648ec4049237102a16ac2cc858d0dd615240088de51d2e4c346e9805b1b1e09bca5686132a4e18443508657026e1b0c07080e726550046375803f0bb211844048833102a204c2da844b190612fc00880d5013a18a2641c965169f11dc74b40118b3212fc41a80111d2e016c9868dd28c5302f431448a588fa0c72314c659095618fc31447b18f6222924b2c5b30b56383a41ac4bf08ce1dea411c5b309fa0c74007803f0006176423088091066151c2628101098204f40059243013e122c405923b0b5611f496685d908c2203c42c88130f2a1b244118155030a020c67748238d861b2429088230d2615c2411c58d0b2e52ac53280d3047e1694041885f19721e2a3c4c0d3047e1c0e9de80f2807b3be4255400f89b614840018e7d1cfe175c33a870308fa1c24007861b007a2592007c547089e0cdc41287890f0a1f1400784c48e1316642fa85f30dc3373c9868e76807b1634661861f00061afc36186230e7a224c30d85ab007a19d42eb8cf70dc220d491d861105a619b2370c61f0b1a188c441883f10ce151c04f859709821314005813d0202141c37085a509f63212370c1bf01ce1b84062470389b639fc33a80030bae027c66185210b1a2d3c71681091046368412687030b5618643138def0e1248f444d47098eae08a434c87110692396c72083c3064e390c15a47038a8e19d42eb844f066e20943c4889d0f0a1f1434c84c1098a17bc2f885f30e061c2409e93789047027c2eb85470cea113c661858d10461304262800f027a320c19b88250f1222743e286990bde17c42f987030e124de2411c8371046123c641c61b1df23a4a5a7c547020620dc411848f0c360cfc4b2ce9311573be46d0431d89fa000c3a287530dae259473e8e810d8e0c746418dcf1156373c74082250b321d4c2cb8c95194e28dc2708525252a2d3c716837f030230ec1ac8e40915717d412786c70bae113c2a38e7f109e22ac338886c99073a0436385d7089e16642cb930d1cee17cc64185471cfe115c94a884f1c5a22ac338825310d9320e11285990ea6165c64a8ca7146e13842929295109e2d3c2e28181012a0dec9724b9b8a9a152c995431d8006027c227859919ee00cc18e8dcf165b4c3423f431d9d021b1c2eb85990b2e093c2fa805b0c2621dc91b877b1b1e138422b9295063a38b24b2c4fd0006176401f84611012204c40592370f2a48ec59686c90d8e1b0c7258b9b0bea320c680805b1b1e09bc680803f0006176405e86110106549c09b823702d603a4255865712c9320e5ce8daf067e546c71a4b9d80920a4c1304b9b9bae385c16992471b5d2cb601f85d908c2202c91d8b2d25992d462cc8dd7261a3a6a5a0c47f1677060414892fc965b17642d685f50be6138401f85990b2e115c94a8461101e227434c870d165a4c347558e2f1df20cfc6d24b2d9bbe371c77c833f1b0d22ae2cc84831916320c2b58525173204b459d484f8b32165c78244fd8006175c3d2884f1d0e1184405923b09fa3afc26d8ec70d8e4b3227ec4bb09c211f4001884f0976138474385d708c2202c91d88ab0d921b0c29084770006175c3d28eb51d0e1184405923b0c22340c40987951012205405e8e9f00ba379423784ad09fa549c04180e701d205ac25589658f5a18fc91f48ab80061e942eb8612909f00fc743483b85a6386a3d2c5990bea17cc6ec930d1d3d18a625b882f0c511c1e6af82c11ac5040e2a381028d3b18c4328455982120cb2051d34902050286149936680bf018c2fd846c800b14a464140039d1a000c0218d7d007e35340028e51068a54345964005807234240228db7007e353414992b08007178c00184611026203c3ee889d000a1e9425d867500be046407d80a10d320d4c1a5811d1b6e394427485590146148427345598eae08a43b287610e0e3b7ca6885e92702353491a8293051a00546848ddb1c3e0bfc07494e1062d028e23088091066130c40985670dce161c2ac8b511d96000c09c879919961634051853d175d15662a99316814708ec2d0886310be1eac425878b02da156405180e10189028600187a50cea178c23088091066017c07d84c30272046425d80050896332c29384e90d2604740508eb90aa6159c2c685850b0e2ec45cd896504761da42d080d5266d0286591849d093e37e45a08ede80bf213c6be87a50cea12ec00285e308c2203c42c8809106648dc40a844b00060554665874d0e8a16642c6859707261a4c5ce8ed50a8e152475c8b231bf21a742bb81b7045e1384290805f0986327407b87230c9a324c099405f84a204e434f84bf02d61ea441d878b0a0e028402f877a8d3b000c29494ab0b32000c29487690476332c2c684c3001603f40b587a90f5e1e2c45586d10d3a1a842378ea5261a376c1748272973b1a4c001859909be3b2c29385290b0a3272427cd7d0f4a19d400285e308c2203c44e88091066112c0018ccb0e8a))) (q (ReplayFast.packedGroup 6 0x48c262819d0f79033e2fa85f3068216c4a8a8ca90e1200e42d38461101220cc2d6811b098a05742f985f50e12046c0678cbf02ae16342f885ad0072169c230880910660d042d895151952130c28388410f8220f4405923b0bde15242a985550f4a1404439849d0d8620fc33286168b63166465640cf8072169c23088090b5e16c402b877b019e549a3dec087010608c402c80570f7a141a664c5f30bea331664983490696331a65fc599198a4c3465f4cc7801e04ea661cdd119770a440348da29973203493c864a995b38bc9868dc6995316646ea930d1d31325e2cc8cfb261a337a64ac04d0b324c3494c8dcd003a4a12649c5991c8a4c346e44c8b8b324c42643c45f0e11320e14892e4984748dc3c7413b8b3204ea5cac0ad056d2d3e00684a70b6920763ca881c8e0f003468a8707094e360a511c597015e1252383c00f1aae0b546b1400f801e1294007800d00061d143a98d150b6a354c2ea8a231a7252fc26f86d71a8a1b1c38386671a49288e2da8d53000616649868d1d0baa13746a084511a6a52fca8f85f5049e17543e380110c3634845918d3c92cb186c3e347078be613746a084510b32137c6a284ef0c1a288c43b8815106625943e3401184a21754a79400f8e9a1d1400887230e0e0044006800f172a308c6418745042e11145a74c838eae1d341148745043e07ac13492b1248e0bfc20c84170b7616f49d58397257630d40129388972b2e54611cd490e1a354a5cac745042e308c3a282171729308e2218b4e972b07ac8df8418969f2e5438687111aa62d3c7384b959a923b643878e69169f07ac20c484f86560f7a007c707002200340074823871e1ec60b593530865003e3a28003042e1d4c2cb88230db246fc427800f1c061b2465a8caf18fe15ac5db812d071e2d72007c2170e8a46fc00786671cae1b241888c7e801f213c10b8745237e1d5c1148597195a32dc63e87b1001e0c0c26d8c2d172a2c8c17e484f9db2386c72686670d9232da411c0510eae08a492393eb04c20bfc2e985bb0b7a0a4c42788231db2386c6ec8e871a06199c02d8c2d060a549a411c2290eae0bfc2cb8c231906208c3d886671aa6126c5a747b18f622ed2641ce251c1a370c70a844b08b2093c2fa86751012202c3e3923b0c861842611c2290eae0bfc6118d251c4a07ac0638e07056e0b346f14c238b2e208c5ca8b23092a02bc6a982c31a412e563a2821709562d3c0f58667088a2bb41878c7c969f3aec2a38ec2904732b41838c228e0f35ec0088d830e1a1d343a287231b06000c3ab82290e8a085c6b1866715da0c3c1828c7d185a2ffc8df828d05fd18864118bb48b6b3bd469a4011801a0044a688d348023534477a400d801a2c8c00886210e0e16d477c8d888b6b0b042da46258c821832310c6210c4a0032455d42b2599229638686988c534cec22e462596460b3c16d8de28c43000c31085d91d251886310803f1d251886001800d0c52360c405923b101222947618451164637ec128883f199a163433a87c70c42189430986110ece1afc39e8893058219b2452c83f09b63a4c76885d9007e118440586c7247920fe2cc85f50be611b225ec4bd2661208e65687b18ad632ca008c2d3001a2c8c1638de2801b0044169800c8c531184749400d801a004425182e11c4916760848132802300442ce803f115600fc749803f05b638322cec00d0022000c2ce86290bae3a4c230880b24761ec426f8ed08f63166436392cd298a17d42364629894600322dacef91b19167600185d5001a004426e84df05b6383470b8e1508c21b1c33a8503901e202c44e923b0d32192430b44fd901e211496344838b32017402d846d9d564c346ef431d89be36ba09ec631057104ee2fa85f3007b361c9868da4802300342518d8305b6358a006c0bd0006166410b821f0b1a00346bd8d6f197607d4227809f0bae35ac01f84611012204c405923724861e543cc923b09d6148401e8011091e16d430f8623027a35b4986847b1ab6335c02d86eb0ef64b34041827102761afc36486c30f6205aa09ecd7b1ad6175c01f84611012490c04f80bd042e087c0fa85210022123c311861f0b6a122c01e8815089e12bc0df813d08de017423e8cd6827b175c01f84611012119c09e877a837f12ec274413d827a00f42eb803f08c2202c91d880f10b232ec2cc858d0b2e35c422b92951ace03fc0df869f259906fe2828841107a1f0443981bf0b3a15ca008c03d0bae00fc230880f113a202440a844f197616642c685970a8e152c6b88457252a359c129867700221afc36187c70c3e120c441883f063a140c282806108d90c762cc8c810ad62e5201ec5990bea17cc6ad930d1ad9004633b82170d321c0438687110ad215b419f8d831ad22ebc6ab938129321062007c6c90d8e392a006c4fd017a000c18e84db001e112c2ec803f001a0044756867508c2202428087c7049a00f46d345018b3217d42f98dd3261a3a5a008c03f0006176422584db0b32163404f88231992140422f80111012204c4058815246e490c3ca87992476123c24686eb0a9618a474c930d1baa17d402d8d8f04de52b430986110d42195c09b86c3173518a62f9805d095a18a42374823807e0cdc32cc81f08c1140626d8658801b13f418e800f0006136c2d5800d1d5a027c30f86230a02196623e8cfe8a03) (q (ReplayFast.packedGroup 6 0x174c1c082931daa0afc16b874b0e861c9412f828d062219a418983071db609b48f787110b7a0cec1a89195205230d41cb8acc84db16ec2e98eb91e2e02b4666826d1827304c3e6426d8bea16fc2dc874b0ea23484136805500c60d5c0178f3d035611d423b83db029607f428d4edb8ba63c3c86c90df0e22360c01c880f10164da444e923b21b6231423b86c721b93b568e9924b1d3e3cea744ce8908c13a7e2fa8e9e9d97360c3c68de69d8f40dc14c951f0b7648dc15f904f015a0adc1728d2108f2018c8504eb980b600e46c18809102648dc3ca8de7061a02024c3c5f50c21183e75c860f1307260c16c82d71edd260e7b082db2129183e75a860f05b20b5c45e8fcf1eaa3a649308f7d101248dc7658de71a423bcc03184791fa1183e75a874b0e861c942e98ecb1d8e199c16d898717fe260c5df92cf1f763d3432282f324c23ddc404880b0bea48ec3078ed18d1a1f1a763cfc923a6409c90c92611d32202486b92371d8d3b2e2dd85b905ca1982763cde71a423cec0318ec188f2476274cc5bb0b723a6275cc5bb0e961d0c252849b0e524ac475c8e871d7e2ffc2038b669d7f0c4c54c840714dd3ae63a587430e52424484a8667058640fc6668e8717fe2d9c2b6939917e13ad602882609d5b08d47224ea58e1a434a281c3670a06368a750c70d1e6d3a7e01c8e9b9b06352e02d88091026202c91b87952476352a74cc2f3244e007415b4e978e960f641ed82f3016a0ada746c2f305690cbe2de85b906ce368c00f832e9d0f4bfc98a8bd71d070c4c5454e778bb250b2735c59327f905be11d816e8dcb03743724e69861a4f8a728c31327d9393e18993fa9c9b08f49d048a58bba2292725c5d5250d39162b494788bf3195c2fc4e4380e2483271cd4892905387e11a94949c231dbc9bb4e0f87e24d42460c23d27451ed61f687b485070a0c4604e03860a236a681c23f1a0532fe2b58cbe9447148c5114df98bb24c7a6f9c5f51d05377e01f84609bb71084a724dd9862a51026ebc0dd23fd37562c393c49ba716149b14d39829a34e26e8c1451d4137361f994a09b9308cc9f04dc7846a4f7222ec44b08b9201e3b888069b8704640074dbf8b2e48a2236c46d1bb536de2098d878832069c1ef4d838bb222a245bc6b9116d35b62be8d6c9afb1a841b14d7b815a02a417e4d6f8b46301c25c4d6d898e358e0d485609abf090c9914d5b843208440fa46338c6612526a6c7590ea216640a7851d1a7b01bc1154d3984f60df225ac0d3096934862fa826e9a3b0cfc1a9901c9a370cfc1a9901e9a2b4b8c144814326352906341832c925b141498e87388de3095c22986050de124ae495892d0ba120de119823d04722952081c547020615d442b8836944b28942928a409a1708dc11d8ae69a13309c0688ae69a070c340689413265922ce3b888b299f719243b0866c99bf034c32a84b8999b02b415c4ccb8e861d2c3914cc98ee61b5a663c7771db533161228442998748ac0c64cbf833a32a265dc235039532b611f949c995308d40e64c95881652f2645c86b100a3cb2643c28d2701288e3b4823b281a524a41fc353068236423dec0fb1a351cde0228d0a8e13155c39b878a8b5f0f0c1bd45018ed24d72236c46d1bae1c24383800d1a3a003c6c384db1baa176c126813b089a033c33a8dcf0b5e118440487c70a022d3c6ef47098e12377c3de84a31bb11c263848dd50276373c2d785d908c220243de8dd90cea20fc6e9844d019e186c00887c71b7e094c6e385850b0e0d446e688418786105a41fc13b089a033c591849d1b7e00446ef47bd8e1204643d2c56709d10cde2a38e4f066d1c262cc859708ae4a541a08dc68dc31e2ca26446d8a42373c2ec85af08c2202c91d846c8b63009400b80ca88db033c23692cc8b5f010c022800f1b0d11b63638dd688bf00d4a81413b82761764198413b827616c4654413b897604ec2d7803d001e046423b84e682770cc4225813b192e117c405923b0b5e00f400780cf1ba20d2c649828d08d916c62d7803d001e16642cb8457252a0d042d8446da70211b49438e10807b166401e45af8b5e0b542368353169d11b62cc846c8b5f1664708930d1b85152620687268a03186430d8a231ba50cc62cc86e0827711e470884790a0236941988b4f02750cc623c85011b4a152472f8dd1066217141a3833d192616c415e836706520f0c6f9454988f214046d282d11c21140623c8dd1066216e41479366866301ac19885b10a02324c2a48da50aab0d2c0074549866216c4280834919250cc60358341001a003c6458da51c22129c09dc2d51d55033e2f685f50be6033c64b806b1ba204ec38385490b620cc459d8c928a9317b42fa85f3019e325c662850180d6330a09dc5f50be6033c64b85ed1ba2152409d828f26ce16f41a583510682324c28085b08a930cf41a385b11976324a0abc4d709cd033e2f985f5019e16c41a0815686630cc41998cc68a07007c19540cfaa2a033c29081570232139a280c7570452374472f836706560ca400f83c305fa0a2a0abcb4f107e033c2d786c7190e169c2d68502819f17cc2fa85ed16a23324067800d001e1c1c645813b030a013419f834f0b62042409981eb192a397a067c5f30bea1c2401c8cbf0be2169c2d6858d06821184404881310661e9c3ca85b12a2a32a406780fb0986) (ReplayFast.packedGroup 6 0x4dc61c4007800e09b41c087430ea2318c96f86d7281a2b945758d0b24530f842df874b0e862b2491493fb14d15036136800718c64b7c23f84630ea21d0c36b830f281a0e5c3a193ab08721d4436b83810e96504c3498dd316b632cc06b8c42a8270f843a587431ba6067aa06c30f0b7e1d2c3a18653180e31ec63a852916664fee3488dd308314b7e136800718c60e041f087430a4214f496f8ae515d6479c5648d0ba7560e5c68552df84da001c631853d04be0a34187852107020f842df85bb0b721d2c3a186610a7e14c46e992df08720e5c0cf93fb27fb1a4c5ad53fba7da4fce3498cb2a7db035c9f4c69318854b7e97f838118f631d41d78b3318d6104c20c94ab144630fc0f481bf823206fa631c74b0e861d4475a8c6308fe1b5c23192df27d22baa96fc65317ee2ff45f0823f0ed2034c96f8d6e98c714f463153e99ba64f8e3498aec98c72ff43a587431ba61a4c5ff4c07861e31d46318c7b047e034c3b484b9180e169297fc21b25fe0be20cfc19f196d4f860d981a9082d4e8654a8305177d4ca65348305163531461e2832c987f30fc1108c50987f1d643ab8751045630fc1bf4d0b94d22acc06bc23b01ad1e5e3cb8ac906062a9206bc529026e1da4994400784da0e043a193a1051a3ae49e2843927560e5c18383130e961d0c06b8aa714b22a6c55187670d2604dc294823b1552103c3918a710ace047400340d786260f842dc874b0e86035c290847f121a342c34993e10e961d0c2948dd315d1342e290874b0e8629ac5738d0b1ba62bbc3248e4515c64f762bc84c709c1035e189874b0e86194c06b869327ba4f866e98a6ca7bb1d9c3a587431ba62adc574813704764ca62d2886312131eac3f3890881af2ad45358ae71a1604dc06b876d0b4a118c431847f0f5605ac08e8a81081e10242988aef157a2b6c37488b0921b1d643ab8475251e007499449099afa0d040b540d7956a2b9c484890d15a6342c09b876d0b4a4f24431885f0f5620a40b584b90236047c06b80d50f1e02029e2ceb9277b0c4c188874b0e862b2c3498dd315994e962948500a7470c6c6be53a186260c442df85b91d6a09840098eb9151610e49d0853f29624b129d0ca970ece0e041f085bf0b720ec452b93a1258a13aca1885670b0e2a44537819d045e04740e5927510c2168c54953a1952614842988a8f29561a4c08e8a99081e29ba995c6a1026e4caa9cbc06900ce0dfa9c4c769047614a42d24b4b80262d2a9bcc14906594dde40993638f2a542a9a8c78d1bf14cde0ec80ca9e73013479c532980e64f0493e82f890371f3440d877ca6470db414451e78482479a98ed0ab206e17d423c847d2142427485380631a421f3491b881b10ee1df429392cca637522ca5b8432a62f421c3339084a623202440a846ea5ff0f2405a93c0a5330f2415c5229847248a294ac7590eae0cac19483c5021a08aa943c0ad05f14a162c384eaa49707c42755241823a529a91fc40b065948f67a983411f5148a629491e6a41b492409951ff81d2549a799c3290656102479951efa60a408c40351e78ee24fa440351cb90ea020276dc74b0e8609d476d84a50e45437e01f90d98bea39da80fc05d2a4d407679780e91f713b6e179874b0eae1d0c3a884130832069c0f28edb236d3ce60f581331e6700940654ef58b0a1c8a500c11d045e280276dcea107bd3afea3984d69d731d0c3a887809d0f03a4444426d84da3a1c75c82d90e8611043a587510e4a1b648d58f3308823b6a6e8c2751ba13ae62f5874b0e861c942de85bb0ba63ae4146829305b60b641618fc723a2435479c91130072016c0568ccd1d7e3b6c77a8c7d061e549277ac2d905b63f1c38684a523cd3b6e18883130c922b3275cc2db05b24ac47e34e8784da47ac7438eb921553afe3a58743088a4c541cb820f01964e941ed4eb98e961d0c392825f05ae0afc76d8fd9223a0c441898ef5262a4942743c74b0e861c9413691eb1db61d0c7438ebe8cd72194449866a910b4bfc5eb426d9d7209b43a587430e4a22127e8c2f3052d22163a887430db2199c22088851e673b1c1878f3187222baa442c2c305b20b6c33385bb0ba6468c7d590ff015a0adc17282f3110a4322763cc7d0d2631ea75cc74304da11043a886d91d72425484382bf085a1b248278bd918f60a5c1798ec69d731d0c3a5872508823ae476d831106263bd62018acc9dbf100c60b4eb98ea21d0c36c84410b7e16f43a591ad0d923ae412f83350696464481381090ab20cac69c802f035e0f741568ed59d8e31ec1818c2a9d8f0c441838c149d732ff41888bd89d4b0bcc3304e978b7a16ec2dc874b1d2e0d9c195801f03560a2c17983dc9d43043419548898072016c6f38c23010122162fa860f8c2221dc43f923710224904230426d8c1e09b416d82d9058617ac2e9828d05262224252888491133eec7bb8e9f1dd5221633385bb0ba6126c75288891e62473c8e5910d0e1a186c056864b056e221417292371bcd222633385bb0ba63a7c7998ea11e2a186c056864b056e221444482e5246e2044920929c9d4b433c7868ea521a2360c30d8cb884db183c2dd85d304da260c84a82bf213a413c05682b705e63b1a136c3810ba61d2c3a1828d05261c9476a82d71db63ae4252826c9d733f3c7be8eb91de53b6e201840107ea2ed498a8c7c84db))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcca4d47b5910a4f143da8095153e30c6534830f16652a7e3da93c500f2001c3a18751153e1b641cf86d70a6e0e04290847b187230c418783f520822b92618cc752a7a30c254fc7b5278a001c3a894e12a7e0c3c798830f0f2e024c04680790b8216fc54f8135026e04e45598ad904ea0dfc298851b022a4e7a54fc30f15ca14a49cc8a9eaa7f4f143da8079000e17a4564879729c254fc329875118ea14a43b493c9180e04d409c846318d614c428e5543872a0e24620554185a20b5c7b4553f87020e3414b8275186554f63b1864f18f919ae11d866aa73f48e4985939f005d54ee09b93c88f6b1ed444252299c8a2fc274bc21906fd2b4609b8d7c8f6b1d0c3a887810f2e4f143da830f15a21654a70876b000e17a414c82752a721a8414f83810b82194c57283f50c9e48a44038aed1d2e1feca5c8abaa7330ff43278aec8f6b4f143cb80070e962b242f4829904ea54e4135863f0b8216fc63a823f2a6a193c24c84a318fa100c722869118e24e643da553995660c3c619553787ea479a9acc77126b2201aa9acc7b166631d4a99c7692a3554c634f8506aa3708ec9f34feb8eda16927f3c76d0b3d346e68d8fea9a3b34747f354ed84ea0eba9f3d48b0a524f9a9dec401171d001e2e08006a76b4bfc1155379a396336298bd24902a530c69e48135026e04e461885330a3919ae3b6866b0b4949ce3b293b4a09b044411550418ee24ed2661c5c10b7e330a79ec5bb0b720a6414f82f30f2e0adc1cb94da9e1f3cf47878e738bf639ca628c11118a1308e6118de6915b08cc1ff88aca067161c9be41d1a7c2158a0e7c1cf03fe0742639c2310ade371c624886310c203a43d5927518e53cce10181ca9d3f07bc2554e998ace12aa003d273000d31262b78dc724fe0742429c31314dd1ed663e8c75171e31242d7c7630f6909b6986928f05f1001e3a1826d000e214c74c8e9f237e084479990331a160a5c2dd85b90ea201a41798e8d0b5e0a2a819cf330b76174c02394e52a364134820847908fa53b4a0985f30d9e347a799c743237e08449d5875100960a3c36c837d1e663f4423c847d02f6147481994e90626327e6588b590a4a327a7e8d01d06263b6a799c7510e8646fc108837d048a083c2de85bb0e96539479983df1ba6105a783c58709553a7e74f826d000e214c74c8f071a163f443cb4f078ea21d0c36c828f00961e5c97f93791e0e4ef498b94e0a6f316fc2de8751112a0df461f937906f13c1e783831106265494a96c38715553a7e136800710a63a6474f87970e861d4414b82f3209a546c23e86df28261b3ca95d4e12a4b0c441898acaaa37421c161903ca63707c420c4e9f851e1e5c04a80471e7211f474f80db24964e1a74fc2f92496494274cc853000e1d0c74f8885237e091c9488a851a163a6444a82e500f21d0c3a8931b161e2fdc5e4947517fa11f436f5317a06611f40bd5033a9021b1c16d8fb69d3f214c003826d0e86221402391bf048e4ba442e4e83a46e348254fc76b2769214e003826d0e862a7c81991bf0422091c74f829d0e861d4414f86d910a63a0c98b8edb04ea4ca41c9950d98560c14575531786260c1c80e8275154e0e4c52c501da03a0e4c1c38a5aa03b2ad41c28a6a90a716ec2dc87590ea20bcc4298e8c9d3f3a7c8194f6f952e0c4c5fe4e9f8e862a1417291bf048e174c3a886d9262e3a0c74c88951ede2a5480e8b0f17ee2ff45e482db28ea3dd47db8e9f1f593dbe1898f6f05b6199c7db5317a62e541e587950387262ff298bc313152e0e4c52b5033910a0a743a187510db240ca429c3c310a60ada819c79704ea0bcc9de8e831e0f3c1c187838315653c1e63d838718653a0e7418fb90582442a741c2db05863e0254fc00704da2a7c741829d0e8646fc122820f0b7a16ec2dc874b053e013ca7284a51996105c1ef8f3304ea1982780ca71023a296276dcedb07260e1c5924edb98820e145ac4e838e8646fc1228a852562091c10780bd07c2174c3a584a50936158c76d8e99015a22549d78e831e022f241c28b0e9e0341ec78390851d3e40ca76dcf01209a410401c8461101648ec76d8bf7161e2d9c5f893a50c2d3b6e18993170cd2295c5498a6f1522059c9ae4a9f800e09b4442829d0b7a16ec2dc8edb0cc11e5e3cb831106260c1c54f550180e20a227b7d1c71e5e46c444490cc9a17342c7b7428388721d643ab8283012e4bfc99953b584724ed2a7ac2ad08253f9e7f3834120d953ce1898a6699db33b466c5041a0824272a76d04305864282a75cc2d060a2bb299bc0ab266d5396666840924a15386575830f18f552fe91c837ea81b503484e54bd834a06bc20b540d85b63d8a9d0c23b1c894c767b282db2141001e00394a10bd54c6e71c83132636199c52b8e9926393a0e189940d14ae04745374a85a7420c4c1838a84910b22141888e8285071d2c3ab8743050601a41cc8096a96f10249c354a185264a42820c2c3208152562bf8722a8f351e418883071771520e0d983dea09b4134855547997ae0c0c5df544180ea489aa16d293010d4c8e0389322800f001c2f55413a14e0b0c824540d9fd6199c7f653fb8a7e0eba98dce390cce3dbe82782c11edd4136161904ca50f036c94352df8a624c323e7c5f51bce1f3c3084f019e160b0c7804d0b85b60b0c7ac4c638ed608e498d4c398272) (q (ReplayFast.packedGroup 6 0x56f4ae28313139a0e3449a55c591ce0e3446955c394960c4c48755bdab7a2734ae0c0d7126956f618988e701ae234aaddc25904ae0be410995bd2b7e46fc1c095baab7f56fc482830f13f956fe188831311dd56f65248313121556eeadd89cb01ae24caaddc31311ca035c46855b98ea250fc95192c92b6b56d44ff830f120d56d6188831311e525d64c4831112e956ce00395b52b6622143a1825904ae0be410995b7876246faadac751254656ce96495b191be0c4c4c452a384b2095c12d92a290a7214c5b355af97fe0c4c54c55ad905e200aad5d3eb053d56a611f85a4ab4f17142e4866087e704741fb822f08661ffc40187ab0f720fca6b1c5671ac505361bd8379029a489aad2c1af056d568e3b1811d0ade3732ad0c5051e61567e1f580e2a8131da4a04559d841e1112acdc53d09d556663a587432b2f16243915595833a22ec62b55938f661fb45185591809a04caac7c62b0ca1563612b825b06f13cce3a587430b0a1c9a6e6c22f0b42218c43087ab24ea0fce799816a863f37341f9819b063d562e2828862ab133cc425c558582a256146ae55878ede228a6b1c4cd1ac54a2e915928a8f6308e43d855858d120dfaac1c85f1fd5490609b823b070a49023d8c11d07ee1ec2ac0c4c90a3555fe13a839f0539147e2e8814708ae114c28f52b78a724adaabec45708a6145aabdc58909d155e612d84570d121742abbc7430ea255d629e86dea87f0e5ca1f957384ea2252ab8c5370dbd5026a8d940928e955be23195648a0b1a9409f874b0ea220f43f38504aadb1a2427355638a62558aab5c23b27da218c41e87ab0a521a7c09c850728ce05ac2338035010155a6917851c8a0b141439c84bb2acf0c6434552b789924adaab2c5310992145aab1c4c924b9558606f822aaabf08d453a555d8afe158aa21c1472885556e2068724a82702c415b511ba236504a45dc8bb0395446e15e82d52235487e29884e69a17487c685555994b20c0c52f45838b064dfaaabc3c3056955562c888a2aa8f04743da4adb87261da42948adaa7db14a49f0c7690b494f160a8837e8fe7136425547b5880a3122141c3c30651001e3f987430f6a0a0c9d58007278a193c5ff53c58e864eac663869317f90a0e14187f30f6a001c58793c516b2193c9fe53018626295a94ac13f0a091fce18980070f6a1fcc9e2874327560a0c53586930c9e29b2926d287278148a66638be78d263dba3f9c2830f6a001c1898a57198e3dbc3278be68f030e1406b45818d42107c3a18653244a4a9462a8cb306361ba43af87f31af90a0e2c08283000e1ed45fb93c51962193c9f942838e861d443c080070f6a0a0c2c0815508561d0c76d9229249a067e98a92a5048a0f840cf524d95d62ecc08e840118e6193c65b52299e7a193c9f14f3d978a4a949f64bc58a521da406b8b7b15b71004aa348b1a54a22c22c0c581000e1ed45e293c526012ab6350876707c2228c55c840b11631a4c57445818e86001c31f87b505062f149e29229062608ec3b6844507c246fc1c0874b0ca619ac55a8aad244a4a9455e8aef1c8a1ba457188b10b024f842b084c715b52ab614180070f6a2f149e287430c7e48a418991bf070211143358ab5026e08ec3b685bd0eb21d5c5568a810432088408e9295294e148479e8093249a554e25184ea9e7b1d0c3da8445000e17a43a58f3d07be193c20b466b8476194c06b866b254a1a4c55b5547847616944309275023a529c0b7820301d20722914c0070f6a2f149e2922926030c4c9808ae69147107c45153018d26193c57452298f6a0914108822d000e2f149e2828302aa18fc1898fd1155b1db40aa86530ea219ac5408ab5023a100409b94a70a4253a428d84c715c615ac0ce881da602168a335c76d01ae14a45398aad0b4a19ac08e840110be2184a53816f105249d41038203027212e40e4803310392f1614181550f6a1d0c3a88bc52a8e46fa5e2c2830f6a1d0c3a8822d048a48a442986d90dae14dc08e83810a4230fc3b685a510c61eac0b5813702722f12141c5bb0b72198400387b52aa217a4141822d041e0914aa9922926bb1d2c3298a9517ee2ff45f08b670802030c3b48529023a4d742d28c0b17e22184240856324ea159c0e75553872e09d414b5229800e3dbc3279228aaa31d0c3a8954b87361b62914c31317cf1a4c54c42838e861ed422283e1287e001c31f874b0932128c32781d105062f9c11b8bf724522ffa5f3cae515da4e84570428385061d2c00384a30c9e1d0c3da84450932074425391bf070250fc22386531ede1d9c5f3847f08c613ac08c954d187e14a42d2954b10be081c41484b92a9f0c4c5464c3f86262a4a5f3c3e10c7e14842988c3f02325534aa5813917de2fa47228be6aa9b08ec11b8a92aa9705ac3d5869310c63fac5fd4c3f8bd2014c2e085bf0b7a1d643ab853109d2135ca39811316fa0bdc61f84168507001c25187430f6a11148df943f02aa0a0c23e804909d5552693f85a0aa8f1e041d850758ed22ff268dd0751a3555162928bec903b0174a63881d01014e8e5598abb026e4e8aa9fd53f1ebe0af47c0553f85a60b0481e553d95ca0c14612549b94fe0c145b853c98eda4f2283ac34106a641d29e2c7430ea20e9436c539f860e0c4c5535399860e0c4c54d504186260c1c5514f31903639ca54fc41f0d4a) (ReplayFast.packedGroup 6 0xc14368819f2a7a14a43b492a514fe08bc54287430ea20e4c08e84011b9a159c2b584b315c20e5c8df8441041e0844205925524720dea484c909114d231e2b5819d118d242618286d127c523768df821106f5229e0cf88a70da23092453c8a7254a067c46e86d116e123760cf86d111b923c67ed82c31fd9237656d8aa4914f1b440cf88a691b315bcaa48e1e914f1a4c61646d1833e1b42451c2c31f191f8631a82b48da34e7c820839306260c1c3cb87ff254a29c4294823b150a1d0c3a887811fd64e6443183970fc246fc220821107c2102c1bd8a9d0632047436882bd06a91ffe18383130d262aa22c0c01d01ba4f020cfc7ff0b02067c44acc75061e2b923ffc313062216040cf8ac68b031ffc2c0819f16a51ffe2c0819f29e516060cf858119620c4c2c0819f15cd16060cf87ff112a32242ca8581187a50fc5fb45818e8609148df8381026e160244ac7ff033e2254a1f88a7114522c616a82d31ea9229e1c98bad19122b9461e811d0802165409b80e314c23152451c7ff033e4fca44ac7ff033e2fda3ffc313033e1ffc48088948fff0c4c0cf88b10ffe50fc7e8819f06261d0c3298751159e2ac453e8595045e0474451852115ae132428d8219042211145568adf0af246ba451c1370d4205ac3d486930fc62ba41b18f3308160c6c55c48958626067c003890325911ffe0cf8c3e8da308d40cd8feb0fee0eea335c04f24a1153e2a782d9057e442a2a7d0ff058646b2280d219259d134e179889488cf521ca42446585aa0af480041bf846a168c43188610fce49d41b282031951067e3a1819f08ca06fca708bfd237e1104a1f824517662bac0618b59188204dc1f0823f29c2163c7e8811d2a8e038c65b840b18b506fe232819f2b661d2c3a186530ea21da40df846714d22c9459e830f0d422ccc8df8441041e084412283e115fa030c2a795a9181614044318481169a20f42b284bb09a64a545a2454f8a42148cac08b4488cf06fc23295b308ce54e41c6890915920e34294823b11da0fd43ff880688cf14a411d81bf08ca067cad9846709672acc1c688f088cf3f4423394090da1119e46e8be0837f11940cf95b3037e29a41878b0f287e2cca0dfc23b08ce221413a8393037d119e3a191bf287e083c122935c88cb067cad9874b0e861d4418984652a4a3dbc8df943f042229ac55a88a70a425604a74446586260c440cf95b30e961d0c329846508ce297c52d91bf0882083c1f086a10eda163c3498a6d081629744518a65099a15ec2b0446788ca0c4c188819f08ce2214a048aaa88cf11947e884650cd656ca232c31306221194980943f14bd1196ad9865308ce0e4c2324467a87e0e4c233419f8b1e1d0c1c088d90966153ca708aeb18822d6409b819f1766100408e80e318e6316c65b8a6188163cca0cfc42b033d153e46c854f075d24261728653061e08fc599953527da14a443195a1180d153e25988d90702153c534823b0a5223c655981370d262bb49528f33081629fc9d1811d29a923b609b89088a9f1da425988d9070256cc2c786530ea208fc4768b25167a107c35080d311e214842918b452aca1324231851b097235bc09a8219106220b42b387c10e7a46bc2a78b4c91e3034c3b486530ea256a4431885f0a0a20a45a2956f097123b61c08f3c8da32f1495293e889672364ad9874b0e86194c3a883130eda1b44a928a6b15a62ad411d88a70a4253a426495650a36118c10c8211088a12cc2d18567235e2b8ca4e856b15de4a9454044b387c2217c43087ed1052222c25984810aca2b8c518945f157a102c57748a784761db492085a5150221849529225262a222c5778abd07c21924a2f94b31ac62b8a368c76d06260c4446c83812b660b9432986d114be2aac4768ac111e208ec294813728ea4fb49f394a700b6218c42f80350fce141441480811afa3cc425c878f01f20352368c76d062623641c095b30ea219ac52d86d10a42148c53184c90a3604d410c88a714c208d452a92a514e71a4c5364a618b46159c8d78a65293a15ac53692a514a9229e3a5875110c61f9cab38d7c8da3296c350841f14c20e042c7874b0e86194c3688a630a0a20ac43188730b4a167c100822d046a159c25b844514aa12042a592a503a22992368c74b0ea21a4c53684c90a623ccc205868b0a36052c193466b94e614a411d876d06264fb406b8863155e229c34f86d10cce19aa539c3130ea21324298851b026a14a411d876d294e19ac06b811d0c7e19245399599156d236646c943f2a562364ad9943f04ea0e043298465186206fe11d85291d8e2b241fa880723de1ffc2b387ab107a558c56c8139292606fc0b54ec78a5208ec3b486530ea20c3c603846315b62e3cac28c6b0272288ca5384bb1d8e0464abd44658ed219c4188831314be23b456088f1047614a49f6886310be20f4414956308ca2b0a46cc8d907612376294876905ca194cad488dd2b162f2246ec5290ed256a40698bc910be546c414958891b30e042338b0f0702119c7b78a95110a2b6c5b38695a54a141e34995ae88cf3dbc3b495b30ce2194c189954f2602236446e823b0a524fb4431885f107a20a4ab18a8f08cb1a7c09c8a232ad6141ca3394a701f61e3c23284670d2a00d441980d50f8e1dec2628487096d56e6493838d137d56cead980070e8656e4add92c92b86))) (q (ReplayFast.packedGroup 6 0x4db29c6c3a12719568635685330dad4db69b680f2ab3f0c5492a55318272149ca98558b8eda56a2ac4c7730e4556167a183411eb9021e39081f4810b1ab428e4001810e00040425581a4c2215c2ba556f8c021d6aab5d13d0e1a4502ab4c12b024a10a4985822b034a4f32ab3c687005e4c2c03482fe8603095c1805565847a4f8aaacc45509554f7e9ef837eaa9f196c9fa952d05dd1f6e2ca84210cb61f6c17755498ca212aaaa2d36d01e106360a2818ca70b4e1407a55438b72170c32855398c5a1942a5fc5890e554dd62c2872a8ffb054445b925d288252fa3eac14507690f0618183e505461dbc32b83c105da080410287fc87831f5494187ef0ff60f040ff9374aa6b32349fa952d905e1f629cec76f273a10c29bcc05d0cce17549bc41c78386071c8035361a6c23e82652cca5196615b45d655259f420b1c878551b806a1182a79c5d91bbd390e0868e428f2709043c94e0f860e383a90ecd0b24393a9631a8ea4a76b179c9da4c11846e3042a78c6b12b0131063b38c4095a30e3456853b18cb64ec2746c6351d19538e01c845a8b071bcc2c152b78d624adaa20c6052881512e206944aa78f28d49e34b9b8b222e6a27dc59509f550962c89424906b113441a54ab8a4652aa396ca350e594b1680092c48a0b400428254e1a2823e4c1709052a8131da42d0527b8c9649ec22c52218d9648626a6c2df1a99487690e942d24420b1c7d142dfa8120b8c16682df1eb15026a048f6105923e0aa04c2e12811529e0bb822a97d32fe45f4852716194d4e0b69353085d215e42b880ca92702dc2ad81b4a90b3d5c165902e98d331a463b534f8eda4d3c3364b09a90a2c442918b08a90b14a4aa2489991324952a22cb0f0a4a2faa752c5ff1d4950b690e82c92441502616782e3207d4fb62fe8660a7d3128c39353e3a6ea226644c9222a7ab029ca7853d385ba0b147b8510f9f86423c163910ea663018c99853c19266287c2928a3ca76b177c2ec90aa8bc3176c2f085e723e14a062f29280a74743b41649178903f207c2464aad85e62ab29aed22b03294c06454803928591dfe07d877ea1b7017402d90daa3ef017402d90ba970f47dc5c35295a0c643c4164917ea3ef47dc87982c520c947e687382cf22a13f9e16591f921e524367f3890c970f439c8a882c920a924365c3890c9a9b3f2488a82c721290e2e1c58d4c997706742b58cba8da30174368527d9f3a417c16390eca4ab1dbc21b4c6998d2149c59852418d923e821c5c38b072a56e2911c76f0cd9486689d86c922ed480e3b686a2a35f0904885c7710b4a408ca28504d8f720722820cefd2b4a4b72800c45308fd3f9e5c3823904662bea45dc8bb0e291fde6e387f727a535366a689388a3f4adc28f4f55812a0a7279ec219044202ec9154f338a16054a763c06304e11ec629387b09cdb0e4c29495a28e6b047409b838d0636066cacf8ad10e6a39b43f24e7987d60fb45c94c6b880a316260ec29f06da0a62608c239045e29d256cc09505312b2e12085a4956b2ad4a968aca956b0e44a224aa19542538c1ca838d15552a865658a6b07122ad2184c30915b22a82607cc111cf10c26607830d061231aa608cec7062a3042607cc0f062a307273cce7915c92b66561830b15b13b1e63a8309184930461868c1082af15e40ab4e7995460c2c5634c1f8a4a307a60dc5290a4e306a70fc1551cf1372e08584e09ac707e426f81f2871756e41c589209a9b280c1c489d099530f7419647598eb21d5c086904c993f161c6ad4c9985260a3c1be4c83a472139a639c37b05220dfa624c76b08652d1664f8c49168a2d4a624c5290a4e32625a2c523168931063b4876b18e930fe2ef8cf8985b2c941c58b32980f550c6e54bc58996146a5c3c241046a08ec57a4b71804a0cb2010c021003a004c13d922d00ed2b86abe95689583480c5018393124d0f8e1f183f707f22e1a486cb31045e2e323d8c1390f61141696285fd08fd134611a8c48833f1d0c003819f0a0a2434560865f0cba22141238445237e0e640c581770302320c56282f901b62b84023938703e256c456485d109c613449854ae18e86221422291bf2942001c685958f0e4213aa56dc0ab015208aa486c19f0a0a2b0429f847f0a7e1d0c4428247237e0e64222865f0eb2114c8e092ff121a3534a58911701b64efc564c9850626236a562c7590eae0bcc17a93b48fc31d643ab87e1282649f2560c50515092ab631a82b690e70c6c39c482b816a08aa282c0070e86067c9d595bf0f2e56d496487511ba21414187831115d62acc44a882b0a464adc56c482b87160c44a9b88948a0b001c3a1819f275656fc3cb95b525921d446e88ac9062654945608aab158e14142918aac8a0b0e1c350841f0b2a1da4189874b0ca62b6c282882b10c621cc7f58fe7040208d42b384b714ea12042a5937f15892b6e189875115592b260038743033e4eacadf87972b6a4b243a88dd118f631d4a9c8ac915c2148c56d4ae1870e1da4ad488630a0a2b6a3dac2350f692b6e3a889ff18d64adc9644ad78516004c91a4aada56e2b0a552c45709c129c6270810b0265298614582968967086c1ef419f8966067c182830714d1067e0cf84b314b20c4c58d4909aab20c141878b14914f4f5491194b28967067c25987968da31764a9344b38da2067ca868909114e) (q (ReplayFast.packedGroup 6 0x27d2605c1eb09d12336b2389f6897f04cc271407b93fe23cc189807a897b1614255407b93fe27c447982e52c9601e403d853d200101ee4fd876d047e19540698453140601ec03e89f50a46169435188650f3e224c337853f289101f62298457028e14e428c407b940627ec3b6823f0caa114c22a8457124e4e24294807b00fa217c43286a3181620a43cf88930c7e186c66f94150cde02f404f85f30baa12ac25e84ed1aba3cc49f389be897b249c50189fb119a11244fa8a230af227dc25f84bcac9723cc4ff89f113f6034c11f80f30f3e2194ac5932d0a42159c55255e788aa115caf3564993b21b9c9d689f6a7730a8c9dc5647835228d29dcd41527723232b22d20f2629590e1cd8440ac830e6c357837b0422111aa11c3a1284558fe1219462ac7b409c1a99094ac770d3c1a8833b1fbd58e62c284e8ac6f0e448f75635846a15ac40e56338ade08d43f8562fac5e26125e1c38f070a2f0a396c5790e5958c65ff8bf7161e2facafa8120aac318ac316875aa8ef14a409b838d28ed54c656d9560907b20f4a984e6d880a39b2b17c973062a236ab16c741237d58ae35794a2ac53423c1698fc2ac4f41ac21d875aac4b47d408b561b9d9a586608a925ca76b58641c2961a8bc30b544c141978bc24ed40cb562384260bf2b10c6c923e5587e6bd9386978b052c5e2561d8996555ab0dc38316652fa65b28b690a522bc2584cb0917d1364e3ba8d92ac332c941c78c32ac2f18043568474ac2b176422c4cf38bb217d46795613818e04cab08c1eb2b21583e0039234abd755dc0cf55638b0a13aaaabc6ad0a35547e17f9513800e563a9f0c63127c153de11082fea9b3114c23895630ba14ade2298471256e1742a69c529161d513e2ec85f51d11055e0ab84eaa8371b1c84253e1827a0ad405882fea78b48e4934453b828e1ab429d851aa71b067419c53858b0e20ea94fc2350ad6168a80cc53d0db93f9e3188ccc9db308fc9f048bd87c24b3c45e8fe6915f0f8445782d1130522be457906505ba3e8a766c6b9278922ae4558d829d93091c0c643b38bea0eca75ec05b29b13abe0198ed89cf30cfc1a78353203139962a18d9e9c6708841098091025e063a6fac6af271936ae11e83fb01864e126b9c1372a262b426a1c3a3295d33a63bb95ea87c71dd4207944e867308d42b5929f2836155a043c0871a6108561f18e791701021e6d580871c66534c273408799d23b346a180bd1b560ce42128215043a108c208808708250ce66d58d73067239926d5cce91d9a3be46d54d4399d23b346d594d11a8536ae7578dab1a86356468b4dab99d23b346e08df5058e36aa757cdab1cca33a476684291d5e350ca2a82c51be93abe16e8daa9ab310942118d5899d3177c2258425084e10a475e8df529ee3abc30d8dc51a8611744048ce91ae60d041a88e331cca0ca42e4955699d309741278ce91c6619dc3e385f51d913af6a8f960f1d79547e6b983412a3e38cab07d4d31c66109421182cf1a860cec6ac8e64aa3f0b3c31e4ebd9d7a19d476485df089609742fa80112a3d5836123818b237d582e5ac831314d54fde2cc93f6ac130c549f156078c924d3ab02c5e9053d580e0a886b924d20dfcb00c275076906b60d684cf0abd57fe28a8474abaf301c5ac42018bce377a07ac0492bad03be077820101e957f620f81370f8157ee06994b4a88f034ca238cde8e631cc41df526b81a649aaafcc30501a203c2954c6f52551053615982b5004a0532afbc403267d57be3bb95ee90570acc058882aaa130e6c35786dea85f1db4727958aa77708c49dd414d8b861724196814ca6f31b247ec53178e920dea747d31704553826a1780c4860309641804ded8d5e0dea6cfc095032534c67048d9f1d1e37b46e282db1a6137b66cf8e8f1c120b0c6f64d9f9c12367c6e082bf1bd9396601280150265367e7048e591b8237b415e8d9f084a085410e84231df2104c20894d1010d38de11c823d14cd071e0e38f49038a3e526d9c03f08b520ee41d8db3001e370c1a095091c6d4cc612793309db303a49bc4e1b89de531a41dce1b107535269378868903f207c69b483b9076352270dc4a71db20b5470d4a5d94b60c6c52e55f5961e04745b35023ab16408cacf55e9842246fa0d8c1b12bd157ce0a395f18486063aaf7c39b198957b60d986fd07b557ae1d38247088557a60d6802e9903163c2ca859327ba32029d6c1b32759579e2bd8df6abcb15fc2ae46f78dee1bec2e855db809e032a32cc03f0cb2576aaecd5dd2bb2577aaf1c84510f957862ca85930b1e3202aedc5950b22576a69fc4dd1a7d13062c885930cea1302aefc5910b1e1c342b855dd8b2a164430d848888d316542c98468abb7027c24555d9a4862152aebc10b005d575640a94c6aba7017423555d18d9e185aae7c7750881573630d848eab9700cc04055238bea016c4049523246e4d32aa7c0d92a9d4d661209358ab93109c357875aa3fb1a6c3a8836504d60bfa21ac30f0869406e8fe828a9fcb3f941a9833f203547d622b84cb261541ae1e591f49fcb3f941a0906aab8f1a0c19455c58b7a1aeaae1c2fb05fa037414446858d0a1a043ad53d18462101c9e855bd8dea0f7a21ac23d07fa10d23d1c2310f4556ee0948131261556e62a094a2ab6b200c43395a8ab671aac35485d0ab4b1954336536d847a) (ReplayFast.packedGroup 6 0x441227ec45308ae13f4836834924bd13f62c28a270b96171c92c85bf0b9e24ac98389c308a6115c5148cc709f20e0c8c18fa5230a461c34b84fd1bbd497e8c284ef230d41b6229845720de13bc83652598a4205546d5d2f9005a006c6d5521b8ec62872900c58712a91c26425859309de13dc384414788a6115c0a3519d8a424be233fc30f018619fa7c5d19d05ba0b147c5519d94063da41659048a337446c9d1905e8fe3256c3f88902a33346647c582d321d9466615e82c71f393b1e10f875a9bef0cfc5018df70676423a6fbca03066a4204800802d00362a941a08fe9030236ae0f781329a071abc1bc4a19834e0f5a503d16f2b15280e2df801b246927fe521962b13910e2e221838a93f7331c27c49f7a4be15724fac3a1065527c622a8457233a466c2a3919893b301ec15b48d98ec623624d6c7770881266eaea880892a7177c454494f8caa284a493c9531b922862479c5fb1d8d23363c68e728e4b1d2439248c793aa357451447f1861e36aa34fc2db0b5f02f427fc63f285913e64fd84f9140e13fc6fb89f70b5e02f403d89ad13fe266c47980d10052172c11f8d0301e215ac3cd894f25064a9c15b82a30d3d16be4fd84ff0b5d1a7e96b89d88b5f23cc11f807b133627fc32b89ad08ae556431f89f1240513feb2584f989fe27ec27c894f0ace15a446644ff89f2253c2c384ff0c7e27ec3b1807b1336556405e88f301a208fc2d188650f3e4804078459f89e2155a27fc07b1336108427f89fb0b5e231c27c894f2c8e27dc2b4859f0d3e280c9f389f508ae13a408c812d124e08ec09083450fe1167e3b1858f08ae220c433859f13e3148427048c789f259322d0c23f269d13e627c89fa89ff115422b86e92c9113e62d784f914061d7c34f807b1336108422a84570b1e08d42b784ff0b42217c4338883297259222d7c07b2612266a27fc5230a5227d403e892689f3486c03d899b084227ec2c78763046a15bc9f389f50b5e27dc0ce86e709fe50944f8865b110613c427c92590aad13fe0ce93e713ea08d42c7807b133610842d088c710be212c2ab84ff10e24c2632b89fea43701ec4cd80d111e516be4fd845508ae4eb42d789d8911f0e646f883c3087d222e4ab965312d11fde5278a3f149624d4736895e897f162c255407b80f612fc3fb888f0b0e222a8fec4092c89222e49f888b074a0e8c4b189170f02256a445c88b12be173c1ab802d0656159c2df80290b96006c4ad932d10c61f9c8fe89692b3a573c39082b9246a032c90e51fda3fa52643498962a3fb256c1098247122e04dc1c2878123fa258c3bb9574911f1fdc03d888f097d25fe1b78288928f251c49c89d112c60e64b2e49478b9e00b44bf8917128e33a491f930692ff103caf78ce91241223e447897f287e4a9449f497fa54a251a447c88f0d264c22447c97f111e264a4bfd43f128e27444b8c2452931223e2b3898d12f224fc4b695ef08061024ad8898912e21d8432a888f24351fde03d84bf12fe1fda984c9d5287e264a6f8c24707320514b16837a93cb163c2ca8a0c8fef222c06181b70052006c06582310ace16fc2e586510fee0c4c7d186491432034c078879f10ca4cb452347f78186115422b8a11149e101c6f88a2f275a279451f86e9287658cc16187f69be308c40ce81cd24ea21846568a3e92ff161425f48eb88a6115c09b81391392357450e488f911e33ea445c903120e25fc46b82350ace1db42d1886111164c24475840108ae11549d688ff28be37c2984c76d0ace0fbc6f8921b8c9252ca6f8c585122525fe47b85950ace115422b930911ce107c4bf890f0ed21a8448386552436217c43886e31be223fc373858b1225486e3b493890b3e234c291807d11f525fe12294990b7e006c13287770b1616fc01485cb244a4c5432882b903e2487225fc07b12fe241ca3a8903198e234c3bb823b097e591c9529225262a23fc48988eb07c21bb42b4921aa8eb243c48388f711be50fc47394751206243c3b3859511ce107c32a86a12b8221c442f93890a7e234aa3ad00128ea240aae0c5cf005a115422b86e30aba23fc37686e711d6244c195959ca8eb01e404a947511a54c26a1f88de92ff01ec98492a512fd5526aa48a430eda292aaa4c7670ed228fa4bfc5bf0b9619444bf943f048a5264b2f84570b9e13a41d19549005a0cac222920f070216fc01485cb003648d415c8b87062628fc4e695c1149555262df85cb08aa5522b31c5310d75598611f8e4492ff591c4bf516fa46250524bfc5bf0b96194422a84571312264c4bf95b10c9245bc8b9854722f9597e122843f0b7e172c22a845709d255260f59548a91f0914a47565d848a103c96d530980f64c24014801b0195594eb298a46897f14f4016801b08ae12fa984d3092ab2596e2df85cb0ca128d622a8457146a157410d874b05f9595e39f8444aca715ac51d564f8a4a245a984d64f2612173c0169653247e595c49f5659a2560cfc8305657818656c4b2acf91067e3d6ab29c775088a084c39380290b961d2c37a82b905f937de22a84571bed594632a9202ac9f00b42df85cb003655643288775275604ccb27559d8eea102cace92dcac9f115c274495792ae15b42b78a2a92af256c2b48956ac9b161c4a7564b8b0a281a0a3c1470a314f9e29b89bf8d5a55f234fc45308ae1a8434f89bf1aba)))) (q (q (ReplayFast.packedGroup 6 0x16142c3857911ce244c46b88ff083e1a9437388f7028f1db432a838a81ab148406a89bf028e073c18f89170a520f9e2c3895a863f161c4b141cf88a61484abe845508ae146410c87490aca0f9c20f869b028e26fc2c281cf2a920c7c5218a3714a6292c4a7858f0dce0e2e4418867253d0c7e117841f0a520e345158a0d147e291c2c8819d0caa1b9c995887101b21fec34b89a8839f24c449c892f1252279449e87690dce4a7c49a947f10bd072e18a830d03950736800809512f503562c281cd143a148403080d50b0a073c27c824114520f8422b8fb114360cd41a084e7297607bc40189550f7232ea0e7ccc71b5503564c6870101aa073627e8a2681ab161c4aa80610ace035427c898d0632173c2df85cb0b8e0ffc0e689c3260e24ac08e9465282e25b20e6c3ff08aa115c18d838313ba22b49d6880314361ee41a0904281ab1ddc2c28a29243603541078443074a25ea06ac58712aa10ac2c28a2900f6268c03083190ace00a42e582b7080e0f5c16f88a713b901861c580612402018406a85870b0a25a206ac061039e073406a858712b60c7c2918962839b161cb27895a81ab03540e6803f1242027c2b3858712b6148c4b1845b19d2204c27c8799018a0c3c9ad43398b16256a18fcce907f213e2030c061063e148c2c28693148d0c7e030838b0b0a13f20e5c07b134501861c585670a42115422b80610396287450d8235275a15ec4ee8a2908920c7a0e5c061039e0ce40e581cd0052172c22b84af09de3d9c1fd82c500f60adc7c444af8052172c2298f65058a0fec4ec8f868397072c25782dd08a6115422b909f09de428a257c4af09de114c27882dd212d13c604f803f08b620244079243113a123c2d485b3080a1a62257c40708ae12bc16e9098895f027c01f845b1012203c921889d091e16a42d986988397114c22b8921013e035401f845b1012203c9218833113a123cae685a90b66187c31181cb0946477a0e5c2350b26159c27784f1098a397407d810103961ecc43887630d310356229845701a90ce62bc8a2a81ab473427791c880c3018406a8a0c8403161452340d5839e0e2c0ce806101aa159c1fb88f70ee219fa0e6c45308ae3ef42778fc081ab13e45048525142633a44944061833a16441c581cf0ace173c2df85cb0b8e161406a8235039a01ec27c8201144e28a44d18ce90dce1d8ca4e84210cb60364495885f10d635bc425878b10e257f42ab80610bee19e4353881908dd08062928235033a12bc069833919d224f448e87630cb608046b74339846a06744da8a4b2a92294c210865b0dce167c2798338895f243c67488d2839b14840e68a2907fe1dc411a819d103a112608c92f8839b1dc420d8235033a1644229845707f6073410091d709e61b82100c709289907363b88235033a114c49084af103a4d641a3908a81ab06742248453148628744678a470dce24fc20d823307fe24842f087b90ff250940e581cd0aae12bc01d80fb2116472406a8809040117861ff8765100622e46e487150c7e17822cfc591041a1efc441884d0b3d24fe373819d0b2201ec27c89a919d2108406c8931027208bc3df87c3109a20b42ab84ef27612486229845508ae475427791da8717073c290845308aa115c6ae957d0a3226fc0a3869b0e821d2409a8219042215941c583e706c61fa43f187fb124224e451b8a130b0e258c117819d1bb626d403d88ad0b0a294a490c1cf08a6115c6ae8521137e051cabe87410a3208441c589210a5224fc48bc587122d24fe29081470a52114c22b851908aa55f449482190e921594497869b026a0f9c1b187e30ff61fa411a819d1bb61a5c48e4921839e1484abe869b08a6115c6ae89bf028e1d0428c8211071604d41f383630fc61fec3f4845504321d242b28931145628342c3895b045e067434b8ddb13511a5e03d83fb18910f9e290845308ae051c4df8d5d1242274429489c887170e041c541cf8a42073c0a38daa839f148497c81cf03de0f9c4aa852312b50f9e00d81ef005a04cc0e780230b8e0f9c215807b0d2e0a2c49f83a3039e1a4c4c68523130126362c28a28927f173c016832b08a6115c36590c523063e948c2918720ce018c2fd820109de4c4234bc01b03de00b409985cf073237c491f869709fb1a4c51443e783de04641f0856709f20e443b582330866200c3dc8693208625b429190591f6228ea0e7c3e10ace00b400d845508ae13f41c0919d023207bc099898d09f2073c1d08963127e200c3dc83e7208627a49d68a36927f201c52141cf803607bc0168133131a13e408c83810ace173c61a81cf075224fc4bd496d88aa115c1f3904313ba4eb450d493f927e1ce44b6493f89f20f842b387e90fc61ee43fd880720b22714821893ea0b30f842b3857b12b628ac821c233033a072a0e7c3e1144e258c4e8906d04661ce43f487e30f721fec0e782d3085d26361d183a7131927161f084f91f62286c4e287390fc61fec4038a2a9f63115422b93ad0afa105227ec3e10a42173c01685bf0b96171c22a845724b2161c27e832b065a4eb434b8a27125658ac3578fb12846091c20c4fb1943625540ce81190db61d74b1a8a1c8d2f173c016832d0786114c34b8fb106923ebc16391029f63114c8218f650582416234bc45709de1a5c1a48f67208e0b3c25190a48d2f115c83f8fb1058e) (q (ReplayFast.packedGroup 6 0x27844e4807b0d4a0fa4ac342038472008c03080290b9611541728307056e080c27c876f2a6e0fd421887fb0fda256c2c192d714564e4c4f042038052172c17282b702b20554011807d0d7a173c0168ce9074e251c207840b247e252c151831b21e905663d4823900460184101815911a624c4a9b85e1095d080e11c830706260c4403d88e282b30184800807900fa26fc11c802308a6081c1018209027223ac47d876d02b205ba229c2390046018422993c91205114e11c802300c208dc0b687ad0f561e7c43180f31fd613f218fc23f1cd108e64c48239004601f435e80610b9e00b422987a9200237dc19591892326467c8cb83a50522531427c9129218e21dc18180631d0508e603e85c7073e0e6c4ba823883971dc40e5423980fa171c1cd84f9063e114c22b8d5d0046018449a8a21047204e43d4900100f20fd49a945c780fa14f401180610052172c50190810b8e01ec15b92708b8f0c7c49a845308ae3574510813900c2400403c802300fa1abca5183f524e6293a18fc31f00fa0e8401180610856171c2a1809512ea44ea2e3c7e300f9008e01187be863f27ec03e402380fa008c2a1831e80471ec4011893100f2008c469823f00c224a449a876d0626171a3dfc07d00c21efc2a1900100f2237c4c089892b6208fc3b685c712f11f8e2a190008f7f008c48c470386220f9488545c781a61c0a011c023071e01ea011c07d02aa1ec49758381071e13e429e807d0eee008c2e38a032a1229823d8d0010f5314f403e47158e961c9a353c6af06f919fe1a48fdc8c3f00e4688459f8e921c9a224c50f0d750fce9e99484839b0c3ca0a40d5862619b203ec07d148601f406a807b136a243c03085e1149503561fa807d148610ac30f80611582479a03ec44901aa01f429f81cc8397322c56540d581aa0fcc298859e81ab035422483f30b9e16fc2e585c71256288411d8769271221943cf889308aa161447d8a090396034c07893ef2b4913ce2ec8df90be64cea06ac44907e6287403e893108a6115c6ae89c9071a04dcaf38a2b00c2240c11b80d50f5205b403c85312001035648184fd0b2203543f1878b09e635f40d0831928962782224c4490c3f14fc1f9859f88ae15962c284e089e7256c06a8903033a13f43c5444987e6159427989310b3e112403095368b3f0e04b2e8ac08acb0fcc2b284f90ed60e4c3d8813907ea08e43b5839300c2115c21988231006046443384e90ace1624982895a8acb0fcc95284f387e6006c016813308ae58e21f9c3f314a6159449e839309e6018422b859f09f21dac11c83f50866208c401811910ce13a42b39305148d167e1f98a530aca24f41c985cf00c200b422b861f0d4e0e5c4ea832b0b3e13a42b3867f148e502447688628d2f3f6c19f8ff68b3f00a42e5842b00f60adc4dc85bf003648d401681330b3e28ec3fb8697054627b4384c40914311a5e22a84570d2e1c543df85470e111fde03084df03da07bc7c5910e8f7f0cfc87d4715867e43e2384c33f21f91a5e030845508ae4124823904509be1a5a353c3f313251a5e2a3904a8cff08ec523461f8b7e006c91a83f314a6159449e83930c3d19e6a9f867e8c3f00a42e5842b00f60adc4dc85bf149e194418385b3a1ca414c16491408acb0fcc52985b30ac9178611f942e8b6710ac2d9456580c2115c27c83910a7e400427385e107ea04b420c91a6882b266c6c143f3882a159427c876515820184349893928ca200c43383f312c6167c5218a370ad24c121f9c061005a006c22b81b707e604cc3d2456588ae006c20a802d0c3e04cc27485670806115433c8417275a159434989388acb1a4c2b28963146e292c117811d0dce067432488ba8cff439482982c71f2519e62df801b082a00b430f81330b96100c91a87f70ca21924b1e46238ca2487230fc5bf003648d401485cb085601ec15b861f0c46596c90e462388ae07c4605461f88061a4c2cf8a370b0e243c521842b00f626d418285692299105620184148bc3115c0c5818109cd105620a85b38b66178429f92f88bc300a42e5807b056e16fc26f865109e116ce22b8c90882b115c20a85b30bc2159c64845e180c20c0c4d49637136916ce20a85e1061e16ca2f0c0290b96115422b856709d204b44ab93ad057228d22d9c061120647bc1c8890e882b10ac2e785bf003648d4016845508ae16cc9d6859f065a1054902857908ae13840c284e88b67115c2d98567111604b427445b380c24bd43498a428b531d8cada84348b3f15f4b2345658ec21d7c52545578b26164450d44fd81a62832279c45308ae04e409b88c689e30184501919a895f01ec48e4449a54a13e21ffc6552c110186030852115490fe614482fe80c3129403043e78432064218fc095200101865018060840353bc22d41cf87523992030c3ff00c21484229847f00f2240c506820107ce034c11881cf00f60c549b78dc8839f034c1c583f910dd035620d842100f626a2030c0d500c20c642b3852108a6148c292847f00f2073c11f932d063e2194435879f100a03cc06980d1133e16142c3892700f50ffe06a859300c20c6451f85230a4a292c49a85850b0e15e49838a4f12be28bc4e6819d083e04fc11a8dc7120e28449a2885e87f30c1c4d4438b8caa283218fc315061a01ec27c891d198e26d20e7c5250a46164c469890f260e) (ReplayFast.packedGroup 6 0x4a8403c829a81831dbc120813f0eda0e2c12a825704b21a1c17c8653019a189418a80c11c9a1a7c9f140c184b60e2c343874b04b2095c17c821b07be0c5406085c68c4b096c1c586870e96096412b82f904360f7c06686530ede04fc47a88e907ca12de12084b712220c4432493e2896f0c4412d825907be23a420d876d28a2200c3fd8801105e224c25b866f09021894aae88fc8e53215c22c46258b1e1bb4438869b0d82332448543f387c20c042e340c181820fd4afd40c18caa09043b6825504ae096406083f30c8e0b8c17082cf28a240bc40188010f4220bc44992a119be19bc79885230a4a4b621f9c0bd08560e2c12d825504ae09649f188990e520f841f2862507e60b2c16e85670602484c90b903b27be0d644dd47ab817a20bc9b247a9817a50523b7c13f0eda095412b87a91d4e1dbc56c89248edf0e2c3438751254626f41c087ab04b2095c17c822104aa05541d7829900f211e4a9d80850edd1ea61c586870ea24a8c12c825705f2084c3a191bf275652641c087b10f5223923d8c25904ae0e2c17c82130d0e1d0ca4c93ab04b61d2c10d83df0ea24a8c09f802700321ec4491891f126e0c6c349893b254a032c48a831301863e423d8c25904ae0e2c17c82130d0e1d0c8df838129321eac3a892a304421db412a829900f211e428e87b101ae519c09c89c08f63273c512953a8f57095412b84b388fa0a6209fc38b04ae0964482868705f21d443a182132546272c09f89fd237e4eaca4c83811266035c524413f871612cc1db8a0f085604fa3d4c8d101ae242a27ec52902720d04a54413f89fa034c11f825504ae096434382f90ea2194c3a5821b04424a8c4e5813f07020e2414a8095126504fe3b8841b100e4d648f388030ace148441784b9096e118c240851d0ac6287c51686a5027e2e6a259c25b04ae096434382f90e9612cc4f14765ab7a104221ac76508691dbe4fc89250a4a27ca398c0d326d91ca61c583e106021ca41f289de8e5309049a7462587c20c04312894d07de275a312c3e507f625222e5ca0507e2275a2e3c3e513b513f64fe83e513c50c0612d825907ae0f6410d874b0601115e11e83fe871726ac22b84fd071626642e38625085e200444985cb0c7e267434bc655244518961c58999061e23822e5c5cb0b9f095412c921c8b97269c1c5899911c20c3c27e85c708ae10bc40187a1017a50544ce45c78716266412089a68b7f0cf40e4453b84aa096429d85571ec20b0481f4557857a0b4c7c1453b84aa0964a2c44fd87160fd44cc44f9a1220cfc8c744afa5f60dfa22bc38b1332095c1c783910706246c4d88df5132911561bc83770e8257a21c5c4550716265c1f583ed08ae26da22ac455136e1a4c4d884f908aa26dc34989b10716265c12d82550b82173412b8d03132a0c6c4d586510c9246341a4907688ab115422bd2a51281115622a891b095e26c40db838b132e096c015825500320e4c08e813308ae13f47ef831b132a0e5c4b544fd84b2096c12a8697067e0af4801445784b6095480b833f1fc1115622b89b70eea091c22a91be895f096c12a84af06a60d0408e834b20ce0e9c48d44af8716265c0cd81b704b600ac12a82590032269c11a8cc7095e04cc0e4869705820b1c7ee44f18a821b72257c7b30fda1edc3f3838b132e066c0db802b0032246c09984f107020e6c4ca813706361cc41b14457836e00ac00c8457095e246c099838b132e13c427cc3a512d513c612d82571a0626541c2831b023a405a257ccc708af1a4c4d8445387ae083cb2b83d88717096c12c870907163bf41eb83d9136e083c39f8453088511561d1896a88a72504202825b0056095400c869313620e9c48d8133023a39e47f1438b84b609643848941005226940ce802b04aa00641f0840b136e15b41c5891b026631b408e87b911721a5c4d3876318ae0b0c1648fdc8717269c20589b704b6096438489410052269434989b10a820e9c1c587eb0f76096c12b82590eee4ae468186db07b2265434d86ad07c2268465d813f16550e2e01489a50ec615ac11a886b0b4500a60d98028867314f43a48cc884730f6c1eb8639172908263088459040f16ac65c42038bea176c30941c7849e17d431287c680fb010c03e41c18ea21d0c36b41598d56181a03ed2af08c101ee2fd933080c3071c0e0402d846a08cc1188ac68053096c12c86fd07bd008e0af81631e45006e011807d00c2173c01685bf0052172c00d923502b20ce4101807b09f20adc67487a92102441c6fb82c92312082491f86508407080c43588050472008c3b78311040d0ce6101886b100a056411c802300fa0ea41d3897509f21dbc103c3f50861080e03e81590a8216fc2e583390ca2579c101820700fa056451586bd00c2173c0168df7071627c41958357074227fa1c5c4a30673080c10381b7047200a42e587a9200213c403c82b700f61dbc3f842078472018411a8fea8407056411c807d0b7e172c1018651040e19242a0820982b2008c03e80610b9e00b46fb91c313ea4682103c20302b2008c03e8061148e54dc4fd4203804601841018207128601eca9b895a840f080c03e877302b208e4011806108aa160c10484f9062254dc1fa838b040e4e7420686f50c7e0ce43944209874e5972103c07d02b2173c016832d260e115c29d855704720e2c4d48a1d1456))) (q (ReplayFast.packedGroup 6 0x4f8a428c6f30ee616bc42884e11ba6193426685d0911f030c1878e4c91171fe40fa4887817218ec15b486b84864bcc0f9484d868241a240dc23f2679145e28b88b70d620caa262c0fb09890f5637b83d50369185e40d88f28c2b185c2d38614904700d46a746cd8cd21b3430b40eb81d60594000481f8bfa55ba00dc01b135d03d600d80f48def006c37b41b1803606c240ec01b2acd201600d95ba8ff3006ca0547f7803656ca3f8c01b2ad11fae00d93b28fc7006c9ae47e180363cf2010c01b00411a4600d86908fa7006c9e647bf80364efa3ddc01b28c11ee600d88868f6f006c96447b3803650a23d8c01b117d1eae00d88c28f53006c94d478b803648b23b7c01b24551cd600d922e805f006c01745d180361742384c7e90fca1ee43ef87ef03920d5416383ba8e074e7ca8646a9803610a46bd928b270d1a8e1798d0a8cf70b4c16a8fce8c8f00fc70484608c4b0d0482845f7838656022e7c53d09c9172e10e8ec68b8f08d446c45b7848e223a2d7c6f3292915f6120902286072b1418145338a66587229dc7772c8512de30095fe885f1bccaae43ff8a7e38ca1f2c3991d910f5e1208e36872b08f4acf438d8d5233221c5c0ad20d50e2600d82e501824c2a1afc3eb0e690d6e298847e86b30e1c476431f87024882181c6350fc10bae20295a285d308bcaa342e78b262a7a153c41f1cd50a961c48c6281af1f1c4048dde8057035c01592a5054906860d08c20854b0a9417380c104b256fc9fc42a585ce096c12c802b1dfa030412a88e9060a278c17489d70afa2e1c29d90e7047a18fc25082a7054a0ffc8a1881f228d0b167bf82c51eb50b9e06b802b254a0b9a174c02b254a035a173c3f504b609640158efd07d2275a16fc76d063d035e06b825b04b200ac77e85b704b209545c384a70a75035e06b82bf057a15f206bc0d704b609640158efd0182009c00c80cb11d20d7c1828f7e81af09640608255004e006406582df01ae256446a895d0467195c3b692a70fa6035206bc3ef0a7500ae12c802b04aa095c06b84a7071600ac12a8259046640fc88a82d5170d08ce060825504b20b9c5c340d78a7600ae01580d704b609641fe84070b9628644a6402b81ae096c12c8a0500560f941fd89eb1432259a015c9910182096c12a8259005627ac15190f7067e40fa015c0c101ae2814181825921ce0d641c080d7140a0304181825b04b20f5c0d38967046610bc3fd8803005228e42c8838d13a606641ec86e30842095c01583a914a21dac350887105d642da015c0d7140a259c11980c1084200ac12b8019127604cc09b811d041a0ba47f843598182035c502830304b609641ac82a313d600a41eb838d034e28e40cc89d312ce1644119838306b6200c217435981ae281412d825704b242bc87b90ff06b2274c25b8efb14a20e5449d435b8182108412d825704b20e0c8c090c921fe0d6c174820c8afb030412a825704b2415481f82e7206912de12d8257073e340a1f9c1a90afa4df21c6c25b04ae09641ec83d70e923a5a1c5d0af206a0b2486b40d78182096c2e085cd04b20e2c1c680d707e6272c25b87091376194432483f10546445225bc0d707e60e2c1c6894504aa170401385cd04b2006432880cb080e35321f9c3f307160e8c12d802b04aa096400c85af2c7604cc38484b68b5f0e2c06b83a3074a16bc06085c7061a096c12c85cf0e121a4c12d8c4f13cd173e12d802b04aa006409986931cf2258449b811d1fc5171e349890a8b5f1a4c52440d787160e344e983f30746035a1f9c25b04aa48121c6c25b04ae0e5c1bc83770e82084422140d792760fcc528838d01ae29121f9c3a513590e2e06082550b82173412c8e030ca22e1a1afc949018623a209fc24725b50306060838b027e27e451e825b004e095c12c80190d0e0be41f987510e96086c95183df138e277c2d7835f094e032c2078a450c92314a2d7c0c112020c4c51e435f8182096c12c825707160be410d86870e960f7c4ef87512546271c1af831b1f210d7e060838b120204fc4fc83f304aa17042e68259243a030c3288301881e256209fc13f07160304505825504b21a1c4808653147a08f418795fb0b5e582209fc0c107160f8418089df0b8e0f944fc40c1827e03044bb88db130a2b2432a823f2b161db435188650c7e1e7c3d485ce827f0d7c09f85c787160f841f945b787d210044a444b788060fa44f543f384ae096434382f90e86503a1afc38b027e03044b983e106020f944b7413f818204fc4b980c106be26121f1c76d0caa4c3ca0a435f87e60c4c3b6823f0a4203044bb84b706be18fcad288970f4220bc950938319bd0d7e32a80d311961db411f858f04b6009c12582590032173c05e80cb093603c4a01870907c6160c3cd879f0f42191c321896f0dc625f43f68829112e107439e81a10f92337c33785f709ea1e2c33d86c106be16da25bc65501a617042e689910ca2192467d933f2806225c2b387aa87e7030446d413f8ee20904060838b04ae096434382f90ca6033409f83f31c9a02f44c2825504b213fc9f143f387161a1c12c825705f2086c066874b0ca6148447a84b7120904fe215962e818304fc29080c0827f1dbc09f91e707023a9a09fc13f07161dbc1f9824107c20c0438188e887e709047f5886507160c54811910b07020fcc3cf825504ae) (q (ReplayFast.packedGroup 6 0x349246cc119169d1e761b383b0814736843ce8d91014611623cdc79b1b51235e2ec8d1e91ab15a45b148d39d26199c70648d19e724afa467c4ef0ef9232e6c6833f1bfd231e5f794ab162517362cb85990b9a51ec30b8d70917f19d433b88bf1b51230e30d861d1b4e2c8c6c448bb8b32165c71d947b1d8522e62b388c2843f087c2b388b9117616d4461cd19001a04641a084e9117f54546c845b585a616d416a8d52917736346928353001922e610f85670b32165c45c8d8d067e0d3c1a98dff1c0e1c1ca3d83e7030a138245cc003043e175c2b3874d0e8a129c39188b91b4236f4333870d17fe0d7414c847d1b5d22e645c80ad04521d5c17f8745042e2a143cb82b3053252dc22248b9894e0af416a8dfa843f220c149846d1176016c45f8003001e370c2b384e92a2a087c10b81f51172188c2da88c3068238b2461c5d72a4e0d040748dfe9173033c2b3874d0e8a18fc39188b91bf2202c91d8e4b118522fe3a287571b86003c11482ff08da093c253874d0ace1c8c24d84e92a2a12ec27580030a7a14fc23b82690b762e5445f8e931d7638ec6fd8eab089619dc31384f2917f1c3445f866711870d046ff48bf8b3232846598cb714462d6a45dcdc30ace13a4a8a800f068233aa45cc5971c1a34d40e180e9150629ec2b48a7c8c0f174423b8606916b33ac6c18e2c914f14fc27548838ace165c1318261256250f2437d5231b05103e574840f158d20fea3d8e48902f034c32a86491afd1f666a28daf05a6385a20dc41b01a610d411e8d548faf38c42778e2e8fab51ec70a479d9b4e151c6d4479b867e38c234fc05b027519f642c85748cdb04e4a544623868238ea30bc3531b51173641f8d57067e359a2d1c6550482229a2a5c05b00ba04ea28ecbfb0d262fe228bce7f2a2a38b227fc58525f513de326864f0fed061e00a801d016a025c0c394a689eb011ca134005800a2cfc2918b38800b1494002442183ca49421f3c1092c210d8628b814b0a310d7636384590617203c405889d24762312180c0c328650bbe3ea837e859348ec6c783570dcd0a8ead0873f1ad9092e19f91228463414c19f911e81e7090c9be812d07cd03c611f80f080531db433740279e060cfc78c401980560f8406087d70cae00a4151830d01a2009c00c9565296a51443fd9283059e4a9a013c23f0eda394200cc7d704620a8c180935719be00642408029054608fc3eb876d0b1e03042f08e4f0b46159c2a5854d004e02f49b8852108c6030418686570842096c12b85f90cda4ffc44b869b09ea376c09a836106fe14744e04027847e0304068830d0eda163c32b8421282a4e6c3cd84f7250621c417783610c2d006615187d704620c049ab8029047e03043b680f30fb24a9c00c94d7104a393c42c85750b450066060830d01a2195c3ec82ef19be018c9539357014e1db444b8b35089e06dc06086570eda225c33785d50c3a1f64177858f0842096c12a80270496006416782c901964dcc7ae867d06ba220a180c02b018228544f7840f081625449dd89da81e708fc06080d1061a00ac3d080f101e628544f7840f01862542079c23f01a20c343d080f101e61db443385a32b16163c210935719be027c18084f7041a06ec2ba885524865734a6b82328603034418686570602223494192a705de535c40b877c86030c3432b8b350cde573440b94c6854708c43eb80290eda00ac06088f512220c04477840f081623544748235060e066c1518c8d0fb2219c4178ddb1fd64a7c9d8813509ee148447e846311f2131c28c43018462244447a802901821f5c01583e10616514440187fb105e4a0c9fa8c8d090222fc46a84ff054623a2118c7d700521db42c780c10cae00ac1f08421060223d4118830b26b646bca28824127c615a4382852110061fec47e8871105e1a6c9d8846309ea51ac47c4231818223bc11888d5286a371a180c029047e1f5c3b680c10c9239a405e870104aa17042e682590c4500a606087d70cae00ac1f08901061a0c0401489f9148a1924ab24029860200a43eb802b018229144ac840911710c06014802b060224043eb80c101a20c3432b802b07c2095412c89f92aca1a7ca5a42318056030420488ba805324043eb802904620304068830d018603c43cd9283254e030415189de8dcf184ca6480828b7f400c19f8fdc80531f5c01484ff0462030418680c32bf21e7493a8a45004e06dc00c80cb00560f8412d825504b256f40cc85be89ff06dc01583e10182095401382590032244420580cb2b7e23bc27f8e1080531f5c01480c10cae1b9c18680d110dd1b9e3b0802b07c2030447e86e70ada19249a188b4918349d49e848bf80560304206858311d21e4c47e47d78182241445f895d060a0304507865b0b2a28f40158421118629343b188c113fa10244f186e9054632343ec87d710ce20bc39e95a9195a4ec434d84f50a4228b4231946b143d230651e8a0f118629343b1802b07c203048d7945126b6230440185670ad202f44178a2d27ea06a4240855f2066131c9e048c380560f84060840f081a27f44f1945105464a2245fc0c1120a034451e8a0f00560f8445f88c3149a231c4fe8771111d231e01580c10816278c06193b89187030ca1d48bf920a0c1406045bf9eb616fc7c848bb9c1e23a245cce0f13bd22b63b7818e80e701cc69e48a78622) (ReplayFast.packedGroup 6 0x2024409880f102a20cc3ca8845119e01fa01bc155040633dc73f8037063a4b1c9b188488407179c0228461101e21140aa820319fe4b1c18ec6c70005080e2f3804508c2204c3ca81552a15040603580fd063a05541998cf7066204043ca888104050cce2f2804508c2202c91d8333295a1d32199cc970407000c3638202863b01ac0aa8da119ba52b401e40fd80d636bc07e81551a023a0418e94ad16a10c767408d01006e4ddca4840fd8aaa38d41998d770212003c051883b03de56443ec406b80d60c743838251001e035c2aa80a3107607bc02481810266167407b8d911c6238b433a85e50e6d01ae128800f01ae1554051883b01fa07bc02481810b3a364471a8e2d0fae011403580030bda11ae3638e7686670d4c6d7431d823203f612884e6801f03f40074101806e3382007c5551c52003c6ce83531ad2042406b80a31076000c00680cf1a5e07b4ac884df0302399c72d8cf10d8e22aa07ec49f0cea003c06b8555014620ec1a783511b22355c0848da10bc6000c0068d1903da564418e81810d8e33745a794e31b7a203c387946e80ff32f433a80a30b1a00f4199805d258e130c235852d00fe1b1407e810101a608fc370449f801e09446d4834f1cc50946051883b097613742e6424da942035a007c00f06a2127c697849d1bd60944126449d809e035c3ab8229246a4ac42dd828d05fe2e52126c5970b32370c126947b001e0d4424f8d2f29a239c4731867508a2000c067849d0022202431388b519e1189e2cb859901ae370c126947b001e0d44731867508a2000c14993671cb616e4279806b1cbd127e2cb859901ae370c126947b001e0d4473180fb0cea114400185d7019e00ec24f8deb04a2027424e87c70f8a20243c3854b19e20a4ca0c8e5b08ba39c224ec0a3107618743138e71093a398224fc00f06a2396c06b800f06a22c8c730809f0076000c2eb931f093e5284678449f8006152c405923b10261e5440485970b32035c6e1824d28f6003c1a88e6301f6114400185d7019e1d1410b877b049e11b41b384450dcd09362aa8e2906a2359a06bc12301ae38f41a78351001e365206bc1230b2e16642aa8e2728f6392433a8451014620ec00180cf0bae2104465824d1b2a09a4695849f1bd209443d28e57093a391c31380d71c811e9609180cf0b2e16642aa8e2728f6392433a84510022202422e8e40893f1d1410b83c3237e104a126c1230006175c06785970b321554713947b1c9219d422880a3107609341a9800d1a5639043d2849f1cae34a445c8e469197028c2c2883a9083048c2aa8e27014620ec42087210bd6028c41d87211cae16ec00180cf0b2e1664a3d8e490cea11440078e4124c220240088de90786499c01282b89173259440448418006048c051883b1172003c2f48e571c82161c06781230b2e16642aa8e2728f6392433a845124c2202400888411bd122e60918d9506a6003469587a50bd522d66c18e5a9107360c6d045558682155241fca6714c6148c53545558aaa1c1a3d3c0131935155619f85548f4b028c254883a8aab370c0068d190146129441d431d81460c7441d445f8026489a091c55502450cce6d484ef0079048e051883b0666137c19980a310760d241a28d9d03de048c01e84dd1b52117c1c082250e8a166410b87530f4a1b6c27786cb17da1e6c0ca8cdd02ce2d1a3cdc049012a167222fc3350f35048e091833386920d2c6ab4123814620ec26f87a5066a0d2400186cf02320034051883b09ba0e043a9822504d60df410b8da91a32364402681ed021216741958155032a17146d0806b1be63694af192c68147117c08c800d1b86048c0aa80a306663654695833f069e20fc71347a5869236ba34fc7830511117e22f834b0e0d117e38380a30f4a545422f412382460cce1a4869e82471a7c19980a319de048c69587a70e0e220c19f8e269107028c2b385990b2e51ec2708183069e20fe1f38e3c8f4f028c2b38119068213a4a8a8e268247000c34f85db0146390469488130f4e048c006469f9106003c34f80a306963902091c0a30b32165c0e1803b02460d0407d883f1c4d220e6d0869f9106010c00780030bb21a7c22c48838006176423088b51b86003c00185d90146159c27495151106117a45ac0a31b2a000c2ec84611107202c91d80cf0d92184a34fc0a31b2a202c91d8003019e1b2496643338666003c34f88831b411a7e1a4869e9107000c34f80cf0d9222aa34fc003014639046c18039295a204c9b18c92866704643d2951501460ccc22fc3411c4d0cce08c87a52a2a01e4001845f0f2a204c19988b488bf00d4041845f0d3d0cde9218833066d1e763ce80430072335a3cecd6b006a33da3cdc3491b211d3609d8002843f012409940a3843e166498680a30ace2d0427540a38146159c27484bb0e9a220c2e6474d8146087c2b384e909760a342e645b5973e1252051c21f0a7a14fc26d88d902321d146e1800d032e16d4026849b0e9a36a43ce80a28e9b1d1410f853d0a7e11f46e18119001a136c46c81970b6a0134001879d04d604ec22685eb04ae1e6c3a6479d86ce26cc90892250b391e6e10f853d0a7e370c08c800d0b6a1d1410b879b04fa23423cdc21f0a7a14fc6e1879d11960ec41408a848e9b0934067874d0ea61a2c3cd85d10cea18643e38809067e22d22dac8b90b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c39f877709521c0c888856307262be20c6c2d7057e0b440c68f5905b2129c827418d831a515416b82d10faa1e5c22087770e061b247b6418d831a2a120d5c02b005e0a2c0d583210471063645780ad172a0acc40f82d905a236e43ea802b106a06349c38047034e08e44158243011a0ac4590482b8566069c216802b042e0ac40178109156a07dc182858b1dbd063641a88af015a0acc5ca85c305b20b446dc87d500560a54785882b031a24240af8fed275e01340e982390c4e0ac4197418d831a032c3b781a725c2189c3e9418d802601340c6828a905722bc05682d905a236e41088213037a20aa41ac8af015a0b6416887d525a24ebc415c3431fd9207e4d687968fab1f5416882bf05b20b5c81e908728aa3d7a3f8d5412c511f663fc80ce8faf042401747d5a0f20af416a82d321fe46b4a2a8faa8c4b0d4c31242b186420ac401747b99ed651b483047b3836215823d4cc07185a575a3d2c46729c11d4e90e875325a51e76422852a8f0f009400d475b816e02cc0b847578e1a45d23a9d4a511411d36154832a8c6f18dc24a46f78dee158a3a2d23926f651ea39bc1af005d1c1e249855e8dcf06bc0d5802e8dc348ec30a46c584264eda354c427028a033a1eccd8707b11a9635795b88d0b39e44268fe28d070ab40d793d905f91a061e192388a6b14d4a18462780e201b40674115822a1a246b246238bae48ca30bc47923b247ac8e985d908b2202c91d85e78d8e53122e6d0951d8247ac2ed85f30c2647ac23e86c723c9166603380650379165e2fa8d4a8b1b012426245558dea102c39345538e6a04c46ad436d88460dbc1b6849d0aa302d4067454b8d5e552a296c245034e10240f94517819e1fe426240738d5a55c2014c0d3047e1e7c44994490051000e001807289eb000c27a44fb8006207a0c3c003030d13ce00195c689df000c35444c580064832261c0032a6112b60019560893f000cb1f449d8006589a243c0031d1d05e60018178890b000c415448380062902236c0030fe10cce0018ada8663000c342432f8006406a18ec0032b9105c6001817085cf000c68a42a980061a0a128c00328ad093600194628457000c3dc4229800651ca112c0030f65085e00193328407000c8db41bd8006432a09dc00325c5048e00187a88203000c92740fd8006492206bc0030eb5033e001822a8147000c3428ebe80ff13b4a3d407b9eee0a3c77540638b8a1a041bf8c73271500f691d8cd8806f0674b1a400f972a16ec134400d8cea0042001c003049a0032001c225001e085c06b800d1b86063c01b87450ea6000c36b846d02760a3464392b107620d9c0804037807a003c0068dc300b61c1c2aa80370006208c27387950976204c6c18516806f00346e1800f0aaa16642cb80371c6900f600680d72942003c0068dc30aaa16642cb8ceb006f51ec273400f801e028c9c2400f806e003c06b800d1b861c1c2aa8757045216642cb94a100061e74067813b04d6093c17f803d1bfe38946738e0d0bae51ec2a58d830896385440480fb0cea1f1c008877b0c32378c04c82b6807b00f4749806305b634d2031c00d093a0b0c6f7403d81ae003400180cf1b8652843ce85e31d36343c01e849d0586338a01ec0d7001a528416d8cd0801f000c2eb800e806f028c251883a801f003c0678521001a370c383855508fa1e7428b8df91012204c4058815246e1e5491d8037007a4ac49c088bb1c9616642cb87d5020100f600680d70aaa048c146846d0efa23cca8581390d4a24b201bc5990b2e33aca3d8cfe801f035c0068dc30e0e03ec33a847d0f3a003c146846d049e018c01e803700c6093c07d80cf089a165c6fc84f31012352c30c88330ef6131404c8487092a33f201ec0fb089a165c7068df909e6202430c88330ef6131404c8487092a384a007c07b01ae00346e1847d0f3a19d4007870701f6048c051883b25624e0403f86bd0d8603f46fc88091026202c92188330f2a48ec26284c3092e04041018d251c26330471285510aa600f46da846d095a13ec1b382e7037a2dfc64a83ac8407080c68784832982354a101c0cf1c9504060068dc30e0e155467586231a4e3abc6ff40fd801a4e049588cf71a6a3a4c7578e0c80ff01ec0068dc308fa1e7433a80cf0d32227c44d88112476116c469860c80f700346e186750e0e03ec34980371bf25414405403d902a093c02f8485106900de22680d7001e00346e187070aaa028c41d84a50946125c7168d351d2639f401d809f0c3601ec6e7828d059e37bc1e1832f04c50036051883b001a137c006847d0406363466e803700ba36842f1803d2a4d01ae9a888f2807b028c41d80e9094a346201bc2030b9a114400688bf1b4a00f46ab847b01f6000c66e85d70a9600d401b8809110500de127877b0132033c12792370f8e1dec69088c305520b946de94531b11003603580fd001a00dc3a285990ea6000c36b813b27862c22006c03704a2003c2aa807f1c62173430b83e7001a350203fc06b01fa01fc080831d0006386c67b431d808a5244404883309de19d4261800b08de033c001410180fe00dc40a8809063a34dc080431d80fe080e1a987068203003c2aa81191c5a0f9c0068d3480ff368407e806b19ba09446d494e31012205470d8002806f03f4035825102aa040401b8da91b4233742f1803908c2) (q (ReplayFast.packedGroup 6 0x174c33187050da21f4c97646d1a76a192c18886d08e0b3cac8d591a3235a46a46c186670e1a202c91d82088cc74b44331842d02524bb49da864b0da30c4c1c28aaa8cc70b64135825d0a9e0bc403883512049192e32583111861192e52f83131665186e3d4831315411736135825d05520dcc25685d08b2f3eac16d91ac8aaf3eac16090fe89df3c540af8ffa891753440724489851a4ac2219c00704d10c5e147929085a30a243fc878b019d08ae00f881c838b1d2439f86d8831b00e42ec8d830be64da445587670c2d0596388857481cb03940b282d10456063416c8f09211240d401c85df1152165c849418d9e1640dc84e8039032e42ac2cb88a882cb129c0b240eb8eea56ba03ec1612a3601f4409800b0f2a208a072c2d102ca08ac0c68429094e129407282bf05b2413c78590a905e201c47f681c5213a42ac0cb8d831026202c3ca923b01d60c4c66c90a108ee429c0b08823001601f2075d52705aa01748538477214101c60568071275d03960b284a50936129c168822b031a0b9478490952112423484885df12a62024409880b101a490c3ca87dd247649e4849861b1b2e366c333861119b2192c2f885ef21161c2c382847710e21cf484787fb105a03acae88433062e039425c8c890ad2122216ac16124c24a4c00042d185aa0b6415f816504560634172802b08f211f425390ab032e4274853904f21421164404880b246e48eca6286bd0d9e067c84382d11ce640da168c0ad008e207400f925105e20a4416842d58456424c23c908b0be642240b2818d05ca129c84a82c30cce40fc16a9521119a40d216ac165008e4944115818d08520bc40388fe30086185a168c047110a025c12284ee8377547c17f87430e964fa20b2c22b1306059416b8f6d03763b8c16b8f630bb20b5c6c1880b24760b447b2805d19b20c4ca9342d189463dac23b8f690e22176a0ddc22b02ca0b5c7b6818d05ca11e47b18f650bb206ec7ab8c131ce506ee115898302ca0b5c7b68f6308f23d9423e8f6903760c4c2ec84a308b23dac405923b298a1b3c7af829116823d0c0fd81c514dd06ee115816505ae3db47b185d908f233b47b241658456059481a818d1ec2424c17281bb211639cc3e6881129e642220ddc47921123a1c7844165845606347b0898305a2422478480e921261b4484582e50bb200cc0748463093211dc846908f013e53cc980952702ce056c0b288091026202c02b92430f321f7491d80c50d9a027c6cb8d9b094642440dd820d0f82200c4188433062e198c25c848b0ad62b3a168c22b211208ac84989831ec200fc23c908b0be60b44189861685a311e423e9093211617cc847803f0bb2128c24c8e7721224234367809f20f2191c5a081c31fc508ae2ab82d505a208ac86b818d23d60b948e985cd1e76151e11c8313111108ae16a82d10aae0b4c7e482bd222a474c0c682f10852173479d91eb015a126c2528d8323ba47a4404880f1066216442081b700e2409c1a3833d235a464408a91df0f7a151c2d685750d2622aa038c0ad037a077c038822a90834ebcb1e45cd85aa0b442ab91d31a6e202c91d85cc9077054c06742a5854a2aca41ac1090e9920aea7186c70dc2202a091c7f702451fc63b7849e8de3194437885d10eea4fda2f3c1fd09d1155e25382d305a2155c7dd45db8d8e0c2e18594e28aaf34dc405923b008a0b441698fc70bb60b542ab8eeb0bce3ef466c866926d1179e16882d31f8e155c7758d37101648ec40987951012490c24c8fbf09463f142ed8d2d08ee1fc407586cd0b4e0c4c33195270012016402b86c7259a16ac2f88b9b091d169e36386148aaf34dc405923b05a60b4423e84790fe2179c7de44a180b600e4040878f0f2a48dc409826f0b4e22a20c6c5570942260c0c6882b10760afc16c8835209d20ee41585570942260c0c69095058640fc41ac797172a17242e180ad05662a1414c83970516004c00f92511aca47f2415c557094206343cb847d150a0a441d2870310560b6485586c7214d20ae25087030aae424c84a86670aae12844c19093212a40d42ea82c3049e17d481f8611110e2e5443b887b211a186493c844f1da2192a40fd4d926191f56276877c8c2f176474444a18aae06343ea82bf05ae1e5c2538f6d1eb2514c318801d004a0ad42508a85072e0a6430b881e8473016c2fa80390bb208e2250d4530162129c2118557031a11f40c38f69074a12823eac4a70aae3d84160903f0c620ad4a2980b50162009400a8d99031a1e5c54283970faa16f4195906923fa04041a08fe28fab18c415a9453004a2a1434e8617874a0e5c0cf82b08aaf1e5c16a82bd05a2063454283970aae185c14c84a7222a2e5405685c30b920acc1458013003e0cac8fe92508c2f0b54168847d094e185c8f24557831a1e5c54283a5033e0e5c16982d505a2155c7e494530c62007401282b505621f5414c881faa860a2a3eac797031a2a141d282d105a63f1c23e87f109431b1c38142b188461dd43a6959c84731f3c3088305239506ae02d85f519a506361588a85053e2a14046809305a608e40c687d5052e06ac7e3879708821ddc364870283572e5405685c303560aca11cc2390563063454287d521260a7c23e908f0f2e1b3c22087770e0508e60c68557150a0a7c16a82bd222a1f5404a84a10f2e4b4421f84412b9e) (ReplayFast.packedGroup 6 0x1a4c6508cb329562d6a3dec69315ba29b4a558ae88e0b0e941d1843908520bf431885310b2e033c0a980250572102c24e95c50d390c96253829904ee09d413c829f05ca0304192853d0e0a001c3db838d2b1d1c1603d84a308fe1c14110928f2aae084c10d82e5018214b420c873d900a07d2382c4a305fa566c96282e5018201ec3568cc90832104c0ea81e1055a1eea369c25103c2075441d432580f6067c1d7832500f60ebc0cf82e5018210a4369821b04260884178818f08da104420c95bd0e3a20d2369c07b09460bf4275866385ca0304214817302fa11b4067860f87921042192c4a305ca03040c2818900a6183c10d82f1071207d42088419064a193432785d08c1f10a417e81790b2f0f242a7c0b5027914b617280c108521c74326864f06621742280c7170e3a035a16cc179075e0b5636986d501ad0afe00382fe83e70b5436486cb23c506ee3fb86d881cb05d40bf80ce80f7039403d92b104c64a442f4852c80f701ec0dd82bf0e0901ee16c81bb057e4b4403d80e500560a740f9804b012a14042cb92350b76001c38586d085b306ec15f92d10f2e01ec15f80e504d20a7404a80070b76174ca68804f03764b4401582e505f61c2c368854f05b246ac86491a30aaf17d4333860e8a9f471c23e817b0dba1b1ca9541f383e657ac17f44efa04a3cbc25bc16123850b568d586c7234d0afe0dd807b01ca0a4c15f852d0bd23be491a81fb002a12dca2982d4896f07cc2c5951e857f039414981bb00f609a4a6885bb000e0afc6668b95034e0bfc10984b70b0e07da25bc0e504d2013c14994d1057e01ec00385bb172a00ac00d812903750b5e25b850f08fd0ac608b85090d7506ee0dd8d4300f6039416b82b1053a10fc220804b04221d043bb923506fa17a47e885968563039403d8397074a0a4c0cf852d05620b563de84ef05aa2034160911304724432158c5e9246a005c9f082b10fb914b603d86630f8214b440682db23d608e48e942d78376350c03d80e5009e4944a6882bf052610fc220854f04221d043bb837d1fa10afe03d82bf0aae1cf416b823922260b0c8f542bf857e0b64858911d1e2e08e488c473d9e760b0c78a42d7a21a0b0c8e941bb80f6039401581bb00960a4c04a92350b7617a400382d70a02165c36887970e170bfc00d822101624e3c15c42d786861e5a0ddc7970376039403d82e5105a01ec16b852d0f821cf4385880c8f833cec16d8eea8e7b1f0425080331f750b5e16c82d70e7a3bcc7be84a11f9d20b60279256837706ec3cb480d9f8e08e47dd47bd857e0b5c7b88f8d1dca08e47c241bb81ca17a403d81bb05f61d0c3a593e92b1d06ee07285e9246a005409e80311df253443de84a3093201ec40682e501ca1f7437a81bb0436158c416830f06262e3c63a8c71018615ac7e2482d8f823bbc53f831114e920367868f7721aa3fc486790d321a203a42ec81c3013e191a3e0c05b0942020461191d08f7b0b5c07285e9246a0b940188ef929a201ec39e87bd0f820d4477047c180b612840408c231f991ef61a88f448e7b0c3c3de466385b20b5c2a3cef31fb23df47e782398a8e0c1c11c4557a15e0b0c86b452d9eee0b6c86b450d8156032a277d0af05823dda245c0cb004a0ccc286815286874a1c9c342d59e2a0b04775407b80f60b5424580e5068614041308263002a01442dd82b90a5a22121a1c0e5270201ee16a80e5051a4b443cb80e5091601ec13a828d05aa4b441a1407b8cc603942f482d5051a4b44147848b00f63be491a82c105ae0054a29855709de21ac484466389160b54072828d01ca07ccaf582fd0fba162c29dcef903f507ce10d82131df207ca16ac2d5150a0b54245873d01ca214c29d95cf087e1104ad782130e861ddc20382fd1ede1f742cb8663080e1f023eec5e90d3914ee07293810a0214ecad7826104c6004c00a85b90b76368cace82b88f5316e4144453b81ca098413180130b720a2429d8be68e7b0b5444244f18c0625fa16ac48b01ca0a3416a85970e7a1ea422087770e060d1427887c185b61b248f544f189160394146859704d613c23d4c7970e7b122c072828d05aa165c13a873d295e11043bb8fd08e7b122c16a827501ca0a341a1c597051e1cf41a1470b85b603a479d44f18e1603921a1c5970da20d0c16d8f3b01d213c455a43438cc60d0a39ec6d10e7a0d0e278952a85ab0394146826b04ba17a491a8013002e0b54ae7843f0882563c34e86512a72550c107821104261d042e483dd05fa0cb446442d585aa1e5a03dc48b01ca3be42f49235002a514c146855706860a3c135807b1e9a057c98c890886870afc16b83431e8d10b6361936885ab039477c828f051a122c21682d501ca0a3413a8ef9051e4c6436842d59f563cac8d591a3204203a42ec952705aa01748d38477234910b613a80e51df20a3424587a90da210b40e78ab50f7b0c4c9de47a985ae0d447a5473d85b20b5c9bc470b9f8e3f2403d8fbb0baa199c4a980390c2e202c2f9923b1f7a574423b8fc28b2f165c16c82d71f71198e3648fc68aaf155c15f82d71f01122e07292b101ca0a3424586630e0b4b443cb466381ca09a42dd8b950b7a16e4027826b04ba032c00e802501561e5c220843f0e821cfc1088ca91191122e24580e5051e0a34027802b04ea09dc2198d7b019600bc96884a504d2))) (q (ReplayFast.packedGroup 6 0xe940cf86e500f610e421d943f01c610a409c8d0b05e20f5420484f30a621124378834106a641dc16d8f5c8893075424343d581c603b41d181390a620a6468582f124a638e413c83a5033e1b9403d8439287e065c33d803d07aa1bc41a98477263906c60d8856287ab0b940608429098a137c24380fd09b617ac00a83c9036a0f54969855c82730a6413c80ed07460e940cf807b087650fc07184291af604e40ec840909e61124298826d00f63ce40cb8e531a3634747f2803d80ba360ca93880b062600f2224c43908520bc424e8ccd019e1724224413981da0e940cf8d7b00f60e8c14c82790dca10ec071813905fa086c24d84a50a62067c6bd80cb002e01ec79c82e5018210a42f584e906621bdc26b42d988ca23c209cc0cb002e09e41d18439087650fc214838b05e2127425285eb25f61c1420b40ed81da0a5c13a813901c6119c16c80950da103b607682d9052204e407180930a7a14cc2c382e50182070417f801b04262df2299cd0b05ca030403d841908220abc66482a58bd61fda09cc0ed02721b7429e80ec827301ec16c80ed05220ea41a18f3903e2566a076c0e32a5603b471c81390d92119a09cc13905b2067c14882ff01b60374109807b25fe03b417280c10f7504e616c8095033e0a4417f822101c603b468582e5018201ec1d7841107860abc1bf949f0d6617ac2e840ed85b203b414b826b04ea54ac03c80950c96051c1af948b0fd21ebca3b82a481db54ac16c819f1af6011c40e829105fe03341c080bd00f2025432583af08fa586c03d83e1054a14a411d938923ce519c43281390f3e03b456142d981c60a6414f827904ea09dc29992531a161a8c17882d90752192c68582e5018210a403d86630a7a3f5c0b086f103aa07bc0f080cf090e1ab42a98cc929e91d4e23f85130ea612aa331cd0b05ca0304214807b0832104415785eb02450b66a95829901c614cc68582f10d4609dc13a829f00f60ebc33182d902f306dc378925305ca0304214819700a619ec3fc807d02f23f5a16ccd0b1c7210a403d841908221bd41e482d9101b1b1c7eb453381c60a6414f827904ee2034419853d08fe0b9406080c7019211d439a8533005d20ce03d841908221bd441992c50d5a3322419c42905aa1294665480d901a0a6413b827504f20a7c0cf8d7b075e20d403d81eb03b20ebc0cf8d7b10660ebc17280c1085205bc0bc4835a75e14fc419d4b1258920c6566831318f920b6a9982a4901b0a7c03d81e5101a0ea4124480d80f6084c107829904ea0a7c214819f05fa0e2c03882d90e0d0a9644a8311054919ee33d940c8fe3172435d47bd8b763332383c4a509d51c1617280c108520abc1e485d1019e4fdc0a946f191623d0c16d8fec8ddb0b9406082f1055a1fc2192d3e105f505b631885d081c7038c253816d064a11f436e440f804a054a192c07b011a0a441d282830e42024c17280c12b3614f475c84e10216006a141c07b25fe0b94060951f0832084c06d87ba82db129c0718095012601e4214807b033e0c9414b827502da3f4433c859705061c5c38e872108164a9406b813d25a600942b1813309d213ac198850909ad0a0e33c807b0d3a16f423e817b081e1bb4169833f05063e92376d07b1ebe421401f8e770be611e483e440f8d961bb20b6c26b00f654ac325861b028e0d7c09b948b0fd21ebca3b86ed02da1a4c6088237081d1bb6a0d82d30a2b1b1c7db435f95560c4c6194325833e038c046809305ca0304214807b05224bfc17f82fb00364f8411080db07860c94a1f849d0816550c34e85bd0d7658940cf82ff01b60b9406080f50a62128c2704325833e038c14882fb00f64f841e1863105fe088410982e50182024c00d92ff094e02541d7949f06fe1acc2e88325094601ec0fa91b2864b01ec19281290e421062192c07b16fa46ca152c313158d067611484e882df084c1d783ff0a7e1efc456414780f60f8418783110549038e253829904ee09d413c826b053e0b94060842900f60c9421c83a3074a067c071847f0946051c10d822101b60bc4947816f0c9e1934378416f8c7e0b94060807b29e21eec20b93dd09d60e0403d83e1023230d41ef86e302de582c0ce8313046e32dc6588e45195506765778ae72c662a020b7c19d054e4fcc9fe87690a5246640b780e91ed10676189869314da2adc3c08ae8828f11fc21c842905fa165c06792c50b2e18c4251843b05ca030421486f10a2a144c24e80d70e0e193c15692aa81c70a7c19283a5033e0e8c03d84390876129c1c0829904ee09d413c826b08520f8429084a30e0a033410d80db05e214c43de840b0e2e4a9406b869b0d760cc424c842f2bc213a408c819d2c16051c5758c5b176630e4071414786262af45698ae315ce2a0420e86ed028d067603d83e1033a0a9c4068c3d175a2d4c1af8c54901b1da476c886124ea203457e8cbb1699203661c94a8854f2acc534953315c9067603d83e106261d9c0ce8acf15622ae456f86552aa906763e08a5514b629945318a5d046a067415347c18f0219b455747bd88ee01ec290819f053e0e0414c827704ea09e417280c108521eec20b82eb0f8254e41e385d30f7a04644068e5306a603a4ac2480d9fca394c80f8d1c8f83035c1ef82a90d750baeb0587c1062632dc65882eb17651f065778ae705d62a023dec7bd0626) (q (ReplayFast.packedGroup 6 0xb94060807b29420a341ce83a925fe09440cf82ff04420374236818f1b0a090c17280c108da104c1e582ad078610a40278269005e16e408b877901ae14240a04123803e015c07682e5018201ec20884190cd60f0c15683c902de048c14e8efb009602243b7802f09b23bec0c181170c961fcc1af88a12a5612be3b985ae8247015c076801f02de01ec20882af078619ac20c82e5018210a413c827505e612bc028825f024614b6a95835f0c9512be178827500ae03b400f816f00f610441e1866b01c612bc26cc6dd2a560d7c11444af82fe192c1af85412a550d7e1c3839106bd05be146807b29421044156816e87ff1efc0c7416f8752067c17f80dd073a0b94060816e803f015c076807b095e007c20692d307fe09a425f43ff80f6103496985bb199a12fa128c07b081a4b4c0ce804f097d067617280c1246a16ec00387870571007e257805701da01ec20983c3055e067400f8013002e012c027825f053a19a4128430f9dc23d3c11c8f5284a30ebc03d841307920ab417280c104a2070417f82130f75094603d8413055e0b9406083af0fee0f2c1e482ad078610a416a82f50f6e1a2c1ff84ab099a18ca00fc19d00f6104c1e583c9055a0abc18784af00ae03b417280c1246a001c00f829d0e16154c03d8f3900f9007e00f86932a55007e91a800705fe084c17280c10036007c21482d50f7601ec79c924a833b01ec20983cb055e0f0c18784af01da015c17280c104d60a3413c827504ee0bc4368819d00a2013c12f84650ba2051c3fb868b0a6613641a0918b0e1a46320cec2ad00f60f0c17280c1085200bc128864b00f6094421081f1033912be02b80ed00f6104420c83c3055e0f241e584af0026005c025825f0a5a0a7433483af0aca198a334c2e5018255fc07a819f29ee0dfa2b2c2e5018210a41d782d50fee0bd43db8ccb0d160ffe1ff8f33019d14b602b866b00f610441e583c30a5912be02b866b00f610441e583c9055e0f0c07682e5018248d4003852d095e0a4c3858552895f015c91a80070a5a0bfc11082e50182006c00f85b900f61064076829d095e045c2b28663075e580c947847e8cc73324b0b847e8acb10a416a83af06fe136497d44af85fe088403d84190852042c2b282d509be12bc1d7452d80f61064076805704d60a3413a852d0da214cc39184df0c9711941a0918d05b63e9230dc7bd04d118467a282db1fe50afe025828f057e48d22a9c47d0a671b74a95861b045114b63b981478c9654ac0a3882d06bd145638f80d689df08a4b0584e505b613ba272cf511dd108a627282db0451139628a8fb289c73eb47db8ee91f5e178c01e44b98a221aea232cf4b05b640921ffc1e904910c460f8961e861f20c4187831115d90506012814120d6045c06b83310d7508a6a4091c281db08a402b85e900f603b491a801507fe119438e84872bd6588c8df4487851a0e940cf82fa88cb01ec2f49235002a0ffc00b8013287e0b94060958f0ca254e417e85c90436084c19583df0f76105a1ffc7dd081604f21eccfff05823d4a1eacf4f05823ff21b2cfad05824402114c057283e015c076807b1df217a421482292bd60a7413c8275246a005c1b282fd0436084c1ea81f50e42194420995390b920cac1ec43d58822106438e874d2b790d96af5807b1df21f7439082838a5a13a2114c05701da01ec77c85e9051a48d4009822905061c84acd42298bd201ec91a82e5018210a40cf832505fe0bec15783cb0fba1c7406b80f507fe0eba07ac6b70d661742076d4d100ad038e17280c108520ab41e4876f019d015e02b901900ae038c07a8467053e0254076943f1fa103d602b829f012a024c14b827701da038c07a89712bd6587a07ac07b05ca03040cf961f03d607c407a82fd08fa138c88d91f5168a0c4c09cce1f107d03d60cf8d7b05ca0304017807b2c3e07c40f5824508520bc4114847d09c9015e076943f00f610ec1d2819f00ae0a4421482fb05fe036c24e822125fe0b940608093071203d420484f30572170c2e488052c4a1aea07ac0e301da0e8ca1f807b08760e940cf8057052210a417d82ff01b6127409c82e508fa3f5c049838904424bfc06080f506ca102c27982b9022e170c2e491f50d750d961d183a5033e0a4417f8093071201ec17d822125fe0b9406084170786045c8fa83d481eb03b41d1943f00f60e940cf86e500ae0a4421482fb05fe036c24e82e508fa088406080f508ca102c15c85c30b920d9435d446581da0e8c1d2819f0dca0b94060805705220bfc06d80f501c604e423e8fd704420d941ea444980f60f8418986670cd22a045778ae3045e56521eacb450626387c53994e886cb11e428c41978bea3de209cc19f00f63ce4b0f807d83e2016623e84ea80af0a6407683a3074a067c372807b087250fc071842902720f5468582f100ae06dc7eb925300f6065c33d807d0de207540f784490ea6033a02bc0e301da0e8c1ea82991a160bc409c8fd724a638e413c826b074a067c3728381287e10a403d81970cf611fc01c803d08c2204c40587952476119437881611046582c000805900ae1b041898611164a17bc1b287e9105e12e459e4465874610e41d284c501fa005424e84650d76121c2e4929888cb41ac28882d7019e0f2420b81b525a657921eac13901da0e8c03d8f390e0d04e614c80ed0746) (ReplayFast.packedGroup 6 0xb42075cf6f047214a405e807b07c2214c1368199041e171c07591be85ab10e41b6405780f60e2c115800108520b5410980dd05ea0ba43bb80d7237e585c02b42e985d20c3e5f395ae84db3dbc11c80bd00f60f8442984a50936158c0df826d274a0c4c54842eb9cda214a174c7752b6d0b5616a807b000202b405e822b292e493411c8853081656bc17481be85ab01ec1c580bd0456000421483e105e20bac00981cf087a1dd416a95af037e08e4429811d09a10bae928842105ab10240ec8ccd019e170ca8042c38ee60c7215fc26104c6004c3d4426d961e2fc45b393a517f9094603d82510e2e1c742cb863100020b9406084290c9e08ac205813d003a009406d826d0ea2067caf587b70382554421c8327019e1a2c2858cc702a509b617280c10852035c17f80f50c060a22128c0012b5e08ac914822b00021a7400385bd2b5e550c214807b04a2102409e93e1003a0094144832d2c822f9a128c2390d3a001cad7807b082e214c1e582510eee0c7406b86ad037e048608e856f04da0c4c5f58121179109b65438a8f02430e14090425184723dbc73681be8473295c1898b0e84570004442422985e20dfa0e7c13b051106fe549831317ed06760fe836081c7038c63c416f8c5a1be42e84117802608aa076d3f70d6a1742074c5c90571038e59b852518dd015e16a847e803f0cc4274400180f6015c076801f01c60004074943f090e25c41228409053a067c13c82fd0436045c6c2819f033a0bf208bc19f05fa036c110821b05ca030403d804f04d207ac1c485d30b7a330c1948fd1022e47d4136803d837e0b0c8818f13220200f488440e980ae007c071800101da05bc8dd829d04d603a20cec2e501822012074d01901d1051e1618ff881d3067c17e821301b603a403d804f04d207ac661814682df015c00f80e300020a3417d800708664fac03d92ff05f2084c6c2412384a20b6c09140e380960a3cb0782fa8003007c076805701c650fc243829d00025264109957705f90006135807b033e0bf410d821301b646fcaed873f0eea105c1ef82210426000429f8194800351f400040e380ae007c07680e323760a7413595eb05fa036caed901901d354ac1af82290a7e051a071c07b0832104437a8057003e03b414682fb0e863bd200fc05700f6007c071840901d2012c147819c81d3015c00f80e312e201ec204861b25a650fc076816f053a06dc0e793191fa213bc2328531061e0b6c01d8f2f2362471c8dc80e91b06027c70441cf9d3e01ea0b7c01f00f6015c07184090c36091414692ff033a01446c240e3803e50fc076805705ca05bc071829d00960afc91a82130ba65264335829d012a3f440e782db219a46c401f8461101248dc73984792369073e7ba8fad1f6e155c7dc41bfa36a46c4797803d238d00067e88465037e0b6c8d88f2f238e17646c1803d102646d43ca8477096e00020dfc07b07c23eb47db8ee91f7217646c18667007a202c7d7923b1c9617c423b84e51f662d4c57e8b250d9a06fc2b7820881c7015c147816f039e038c80c80570cd605bc00f943f01da4c6416d8fd123623cbc8e384ef0bae00f423b91b481c7073c16d8057003e0a3c17982f104f205bca1f80ed085201ec02880e320324fac2de807b1fa24aeca3e823923623cbc8e380f70216463435d8d83237a19dc2768d04839f05bc80c8057003e0a3c335816f287e03b417581cf26320c3e7e8930d09c50bae02b801f051e0bcc33582f104f205bca1f80ed085201ec02893eb0b7a073c35d823901c74eac12380e305631dd420b423980a24aec2628025087a41ac06b41cf8a6249b47e88fad1f6e3ba47dc8fb30cce20aa0c7d2d3095505be00f807b08520e940cf8057051a0bfc06d849d074610eca50943f01da05bc03d819f05fe036c8358429039e063c273847f09f61444947418f8cd60b6c091807b033e0bfc06d906b08520b940c780170e9a14c411c82b10bae0bac1a09194856347c47a085e305610bae6fc8809246e3c3c158d0db23fd08e621484fb251d048e30881231dfe08e481441cf80f6046402892bb27d6042c0ce85b90b7a102c35d853109c2159c17282db039e4f7415886c72c1611245d980c315d50ac641390e11e8203a425041cf9e7e43748f68e8723e505be02b80ed003e50fc03d94a1051a10ec1d283a3033e10a417f80db093a05bc83581cf09ce11fc19884fb0971073e00f83a300ae0a341d2819f01da01eca50866b287e10ec21482ff01b612740b78381031e14c400b803104be1d340e782b90b861fc2128c30f0c21073e2a3807b08160abc0e785ed0d6a1484175923d0d26199c361861716b6328465984fd1f4d073e2a3819f05ca030421485d106621ac4290807b07c20bac2748567247a1a4c3338b5b176a30e4500418f833e0bfc110807b25fe0b940609235033a006c2dc85bd07860ac20b7c07b0cd6046402892bb27d651f4085819d0b7216f420586bb09da14c42a3816f031e199c3638615176632dc43f87b5108e14aa0c7cfcd1de23ea47e994e32692530a0b7cf7b1dda3f2c11c8fd4800303a40004141a9025882091cf5305b640b200fc0ed00ae01ec091801f081a4b4c30d84be803f050400f807b08263d54156807b07860504091801f00ae03b417280c104ea09dc37687d3009e073c2964141803e048c121805701da)))) (q (q (ReplayFast.packedGroup 6 0x6fa152cab3060a3012144c0010e062a140518117084601ec21c83a3037e09ac14c8187024609b4140c69329d509b618983071e0109460008a85022e550c13683a504a109b614f829d0bd22b5a128c0010e06550c11c847f150a045c211807b08760e8c0df826b053217a432885c92cc612b211cc001150a045ca6f829d074a1c0c3ff94eb00022a1408b829d074a1a4c381418780a2131409987a7030d073e0e788a31fb1073e16082db2239028e08b80a300022a141cb807b039e05e420481f103d609148df8741053a09ec13e8423009e0064063878b119208ae91c84e8839f045c051807b00022a140bc80eb033e013c99b8397053a09ec13e842324a2576c01284a7094a09a42de81cf082e0cb43ba92fb2bd223220e7c42304561cfc21e81ce8457108c8df821100fa035c1b983de839f0ccc72183de82f30e5c14f40a38146045c0bc92a52bb600740128001150a1dd49d5842300f609a42dc828b053a10e419981531e72013c252835b091613aa0bcc0a3009e01ec99b8001150a045c21182690b72073c0bc83a3048e0cbc14e41cf874a25c414e94db2bb505e6000810f8e06043c0bc953c821f0c4c1838aa315361e0408741bf837e0a9c1828c25180a54cc58d41bf86260c1c5518a592a662a6a0bcc69318861e045ad410f963a1a4c58f40a3822e108c000807b150a0a6414f94df074a10e421d83a3033e3ce40bc828b0b8a180c09d810f000e1bcc23f853109d2135c0518187804a037a087c11700022a1414c94df053e01ec1d18439087611fc03d842302f20a2c09d8019094a126c0878409018e03249569437005d043e03d842302f23ce420b937b0a62043a0bcc013266e189a087c28b0b8a04ec1e684e90986043c26b411780021e5a060c13b065d01b6a7e832a80af14f49fd40078e321452000c06d000208ac06092a500ae067c32f95eb07364b941a1800680af01b40009291254a015cb0f8d0b030e045a060c05700da08ac00080c1033e544c66392911a16011c04b80692641030602b806d0002030494882fd01b6084c10d842900f6342c18884f52a5e229a060c05705fa084c000822b2b5e03042238be680db08ac0368179033e0e6caf5417980da08ac0bc8187254a01ec3ba805700020bec17e88530436084c11080db237e0e641b782390406047438c86f30c6e06fc95884aa837f01ec685952f05b1061e3ba8057085201ec38b854b033e0bec17e80d704260dbc8df4179845601b40758001061d048607a80d680fb1d241e3837a80db01ec000807d00ae08ac663819f05fa0bec03682890b72098c06d8221048e045c685952f2821045e03d80c10eea1c5c08b400780ae00040038d0b0eee01ec06087171d72045e21482fb05fa01b40e7400784c609842dc800700260a2417d40c1aa86544cae1407d8002015c03e853d03824c9417d407d8002015c0cf82fd0456084c174405780ae08ac0908cc7033e045c00082e50182024494881790ff240cc03d81eb00f905e602b81210456331c0cf961f000209447b7807b1c7205e420b87752c1a20320bcccc71ede01ec20585068243000402b822b04a20484075819f022e3dbc04b80470092012c378869504720474429412180f6000402b8121045609142048179252209441368777237e06fc214865d05ea061c15c41bf80f60004115805725220484122840902f209441368777237e14f42148117012e005400b8049057212742e486ad02ad045e00e811682f310a40ec84f48243000402b92910456094403d81210eee14f40e08179082e13fc664417985ca030421482af07960a9406b412182420944000826c824312c402bc22b05ca030403d8057198e091c0cf81210b6e0e641f28145279646fc23682b0824308ac1288057000201ec09081bf08120b4c096853f2596064c110814302f106fe1158057198e00047b7807b037e0bac28341bf8456094402b8001024238e40df853f0cf61c049298e390bb63f5a0dfccc71ede067c12382e5018210a403d84170a7e0ab41e483cb1fae1b3c233843b05ce0bfc11080dd07fd048603d80ad2a5e0e2c1158057198e067c12380010852048420481d9199a170c2e481bf0d76035c24e8dd70d8a0fe20dfc5392be5048603d80010456015c056952f198e067c7b7838b048e10a492880130a0e1dd420580d7039e333417f85c30b920884a6686ba80af08ac090805701d71ddc2a54057800208ac02b825100f603ac20492d31e0d03ae11c8f6f00f60f8442980eb08164b4c1c9811d037e1da42948e991b9903ae0758f6e824308ac02b8251000201ec14082d105d656bc090840905a50bae20582d384c2098c00a8af68243214c11c82d3024206fa169c47f2382098408e805102450486429853702410b46128822b0002015c140807b24a608e4168840925a614f47eb81611d3e1bc2168c2511c720b44380853d1fae176c33d42d180020944ad781bf10a608e403d83e11b8e15bc43092750a7a3f5c0b084d119760b4c0618a910af21ee2140c26d05024a94187428184720ec44298fd104c20474028846484db3f441d8846681d708e40df82eb2b5d015e115807b0716015c0758777088e0e6c269831c81d701ec000838b04563dbc075821b0d2a09b2075c0010456067c02b93cb00f60e2c05682e5018210a417f828105aa06fc07582450192) (q (ReplayFast.packedGroup 6 0x506423c847d076a0c4489d91331f2644d46d98809102a0b5c97e90b50faa2c2216bc67905ae04f230dc4c517dd18463b986d88c1b1764a62803f29f508763ba821c8b8f14b42df44ef89de010c01f8f488b87166427045bf8c4a111a2dbc34b0cfd15562aa906286230c441c7839317b10b9e17390548b67416c19f91268b33042c10f4589823a0d822b2c4d90b0e087a2abc587082d15561a990128aa71624270454b884e1abc25645478c4a16fa2a0c7730e4d048621381208a6748dc13944e3808a138a296d56d02ad11be8a08f93227644cc89f9135007e177c23085f31012205423784ed161114663a4873f0dad14561a0912080bf49bc02f450ba2960b8c7ce4509910e4872283c21b05f913fe1608501058913f62de8650821f1934087431f863e4864363913e80b3128c02c44ef9f2e00ec80444e59f42418c16e914e89c700fc7ad44d9802e4b9a269c00120be3e7416e914a85af414c80282d707860cf488f4071aa3a01c2268c01d0b31106e2ca841a898b149433643fb87f6223a236c24308d9130e0009294897f000492d40638d12018a00dc687003512e60008b86896f00643d541798ece05e2258c0db0d0512863ba8554893b0f0c2de85bb16e20ae209dc26b0275071e2ea81c6891700043d1448788461272233c41f1ae503563b680d488cb1ae43fe445f9fba3fd41638f4883b7079c0ed84f488ab00549744449a0ae457c1708f96888f00047ee901505c23d22219d05706a64022218d17921da0b3c7ce4377869e0cec83942a586f656343c54257854a095c1bb4421ab1a1faa207c111019d0ffe01281af109d0fe639a851a87cb02d415d43d9852e507c14e40ed81da035a1eac759064d0f36313922687970f1c24143c98696401a01ec1a90079087637980d6807b08742e581a700790eee3b5843086db1d9420c413b84ba04ea0d5c5d703550d9610c80bb0f150d8601f8e091b65036606c87da83ff1764a7d860c8297052c0ff424b8496415a1afc425019d0d6e0008f9720ae0b1c874435584c609842dc845e868711cc017431d8bbe1c3493d42eb8c720ad210ac2eb04290c4e0008d231c460b846c54311960a0e44588430f96260e4c60043079f2645041719130860b22f400091f9259d0bae1fd840707de3132174c0011f420b8c8bf42e786a6401a16dc3f50802100c5c942c580020b6c16282dd059640e2162c00105890b066e082c085b70004a2c42d980020b5e8988f9305ba414a169c001115e41547ca82e122a10b4600085b2858300046f0945b1a450af6000927c856743a47cb82cf22bd0ac62ec85d522bd0abe0009276854f000499c42a581ea0dea140c13729aa522a128c04725d20942136c0b52531094642e82a683ff132c28c41cf83fa139a0cfcb191836309a0bcc7690ebe32ca0b4c6210ade15a45d44147ac3249a208bc6f907bd043e3fb86d681d712b432840a38c72073a03dc6fd290500f625686fe80030004542803d00021e5c1d29018807b00045428251007a024c04a80eb000201ec3cb82810e064a94205826d0726028c1cb810f08ca1e943cd828f08a9043e03d8f39021e051c812410fa4a202b420482b281d70004542807b054a1c7401e8001011a043c08b83a501d6507c36c82970d560a2a087c03d011a01ec15287170e3a0064000819f021e045c21180d7283e0a5c09d82890515043e01e809500f60a941c08117254a102c1cb80a3807a01e4000807b07c20a04381826d014604dc0bc831b15a21fa43f287af0fbe1fbc0b4835503fe043a153c047266e13d2152c03d00021e5c542847d04a20e9436e42898c9e193407a4239803a103a0e7c3cb056906260c4818503e905e60bc8abb060a30220bcc313060e2a72091c2b3056a00542dd9234821f0af41dd40a3a7320a9201ec117000201ec54281230812043c0bc803d07ca37c49f585bd0ab100f600081170146048c0878a8502f208e403d8397053a25c4381840905020e4c0df85870956221c0e783650bb200f211cc245150a0e5c8df874100f64a9420485e91df2194491a85c9002e0cb464f837a821f00045428117024625c4381810f053a09aca6f82a708fd043e08b8123254a000454289710746043a0dac6bb030f14c4275412380022a1400c80a3022e108c11c8775275609b4091839702f246fc1088187036a1194140839301d61c0a140d32906260c1c52c41bf88ee4c340ddd3c524b906d69f5947d262e374a0c3c07b0c9e193438b95eb0241048e08b823900022a143ba93ab02460a7413594df08fe06fc29e87028247045c03d823901460004542840b036a06ec3ba93ab04da108c21c828d030e048a136c26d051106ee000829929ba342a0dac11704721dd400c8001150a193c32681b5074a06ea0dac23900f6045c3ba8001150a06d421c82af053906d608b82390eea01ec38b8423033e035c0008a8527563f44381840b0c9a0ad432787210032028c15782991df248d40098015002e00c424c80df056211fc29082c1019e06d42ae850906621aec2f682d126520a041ea861707b10b4618983070ece09b455187c114b10b0616b8152856311dc27d92c50d621742157c0010e062a1408b93ab04d606fa144d32905030474a4d4239822e08e4075825180021c0c3ff8280847308e423f82510a7a0004542870305120a7413582a78a7e) (ReplayFast.packedGroup 6 0x32e494e4565a8762cfa293cb4916ae148c5ae4077843601da078d23101e250540688bba8987340c0eb4023a57a159401143fb82760f321c3c0c31f290c1e000830682871b740a141bd825a064a0a1c1bd070e050c1f080010c7e0c7c5ec8a9717fa115c5f14387870e064c75a82d180020a820a1c387048e050c3ba91be82870e1c1238195028649b429381bd870e064c09686dd0c9622141c381930c663ad41f0834d02324acc0de8b270d5208b41688bf917b22da454b877128a20fec0618803040a4132168c2d10c5a38e43678fd685a3466c36784c2837b1e940de82d08c970e1c12391bf0eea13445fc8b6917fa2a5c9eb8c008c670e1c0c986331d6a12e2319c387032618b475a82d28c5b0d340c981bd84b201340568dc50ede06f21a6c21326810a86903834d0541008e89d8023201d1896b288b5e8c432a5452b8a93151a17eeaa696508b9f00045888b0d14ae2bc45838ed9018645ba1dec3bd06010806100852e8b7f00048af914305c63e5a2b2c16702c63bda29bcf291e060b8477345338c9a1742296c64916b9149eaa192c48a0b203c363879c89fb32d42938c9c89a3000418f43c5ab4a499466f43bb8ad2527440d885f040a212c9a343878dba1414a8386dd0a0a0e1c1dd800109fa2c4429683112cba2c4404284d106960f12268d65d15e208d4934925d09a22c1a1e2c6c9078a0984028902a8a5b1a4c18744fd8dba14141dd84fc89a31a2432a852d0c7e480a1e2c33506920c443ba8087078a3fa4838840b09a113f61c3823b072613f441495828a0b0eec23744d18ab21e9c28282a88777000436e8b0907760c440428387116e50c429984630aca2c445838a570d9e49aa1ddc6dd1612000426888b72862118c2df83bb0a6d16fe29b85330eda15945838b0b14ae195411f80d31ade15a42b58b132cba2bc22b2c76d047614a45f18bf3152e19540698d6f0ad215ac600965d16d114de5fc8bf717be19543b380011526337c414888d0d8e19ba1ddc5330a6e2c4458283f50776200c417847f14ae118c66f8b068a6f14a45ec8f2d100620bc27ec47f152e118c66f8be289b317d445544d180020c7c26886dd09b214dc2998b0900022f2c5ec84fd07ea3cb49b587fb17e61fb45188bd3081a44c2268c6dd0a6e14cc2688b088a6f1b74000831f17f1136636e8b09000214dc29984d92cba0c7c27ecb0916222da4200811d0eda4f7401b8bf289b314cc268c4d109fa300432484d889a318fc9ee84a309a213840fe92090aca14a45898b0b2cc2295a2b2cb1118024e845f9453797f22c345e3851d2cba2d94200811d045e07cc2058bcf0636066c3848ad0870f2fe41c98b0c810b02145888387160502161c980848a67534c5fe452da4d2051c196923f1b25084610892f689fb14a43498b1289b300048a041d79786075a268c79104c1124632b920288df000489d4455802e135a207c33520a10f161a48345211d0d361a49054821b043419642a1a40e44c2139c3eb080a317a128d255086e3104658424d8b9213f20f4cc7d0ad231c20f3c537116d077632b865516d5076e1b483c5019d025eb1d868480cf07a40ee80ce80cb1d543a386d6809307940ec80ce808f0a84024853d008d012622a8049270e108c3bb824504a21112023c04908aa4e1c02381e703be13aa023c049008e025c03282a100ce11549c3824d04e606f40ed84ea849b0124023809700ce019422a9387049a0eac0248047012e01941a68455270e0a8403384270d5e0dfc0de81db2472173a1a6c049008e4bba150c2a107620d342118455009209449689386869b221418882a1076238040248047012e4ac412884d106990d7e28a900685af0d447ee42a180020b5c02492b1084e011c04b825105421344188834da00a414c1a6913085af0ed4150c049084e011c00c8455012e09449c3878b00ca134498a824503b609343a0822b272d0436086840e84e71d543a386de83af2c0c1c18b048093000422a804882cb404c1a0912c82234dec91c405f822204341af832880ab16dc82983532009012600c84d908fa0154211805f00924bf410f8097048a019c0328225049a07540eb92d1088a1d043bb83b106fe48e42704159a98a17d485d4085870a2f2a02fc47d00b2017c27381fd252216fa031d0050682447a02fc47d08f222dc23e84d90a5a055c2de93670a8d015623c847d09b2018c16b846f00924bf404b856500aa0eac36e405580ca019c02a83570d5e1a9c9cb8381199212ac2408085043e06dc024801900f2070428c84e10dae20740ac868909ae48e43ae8545092209342e881e10ba65014150816500be54d4139845922b2456c8af871301c61cc455442739012203c91b88590c4209cc29985fb22d1188686190bf0e2615d2299c5f504e505968a89143229e3e548a290b70c4211742f995350a66202202fc16522ba45a4860805f08b105960b2845922a6456c8af88690e2619f440c41659012203c40a885910d205948b34621a286453c7ca91451a9236ca237c06305ae11f423786dc8b8f48741e182d288df11e423e84d9075622dc23793670b7a055a237c47d08f2018c1d588b709b2171a16bc47908fa0ed4188846f00aa025c02587a480c711f426c849909460b5c02c8049043e1b7423e8479012e019c04284d90756070428c84e1103a4dfc03184d685af))) (q (ReplayFast.packedGroup 6 0x2e345d686f7172d0d7e1f58baf176e15a45d5435d8802100c3db8bb6842308442e842dd80024a0412687d509ca1b1c46b835d0bea100c85b41dda0220d0489541a387d2068c0ee8b97175a2dbc9d887671ca107763b482cb03ba0b74431883d15f90b765b684911741068e53e8a7f034629da165c64b0b4908be1f48565012e08bc16582dd0ec2124432b8ae71a12122a16eccb1077a2baa165cc8f196e594465a427396ca18945b340f581ea0d920d2c0010595040e62587812299025e6158aa7163a306461382372ca1018625384a30a62069403082dd02064e04290863f0932025c72c835f0dfe167c139435f82320e0400085fb064705e4349861a812f13a43a28096834b040c12281a50b0e4fc409e806127020b1216ec06127020b42081c06127020ed418888852262414c16e84a71f2501860308ef90ada040c26f8e590dfe167c9d7832304e71284139432380c2040c72c856d09be167c37f864f0c9a3be400c835f075e1c0c259813d0f220c8c30347038206018472c93af0ada137c381429b88fa0a6a381c59f0dfe3be427f44b3906a4844259456d80c2040c72c93af00c2040c72c835f0a620e041268ef9023215b4a2987bd072e30d4000870324151ef61d7847d0ed51c0e20084030e051ea613a879724151e061f587f28ddf20140674103894e040a0d2c1a51ac51b668fe813c8adb018477c82c48207128c1af80611df2040c1d7824503f34fc40fc81a5027a0b12081c4a309320d7c0308ef9072e11f40db84db02050dde1fa840318fd040e000829924220ddc2d9965524160b743de840302064142229c131025200ba220cb0107261c0a1f5c56d0ade15ac65743e997662ebc54085e116e50d7e0308ef91031068e325965080c3018432784a307d21dd439386ef0942167c37f853109d21ea40d18017004a16c491a8273827a13fa030c4a3088201841f441a3848a068a030c39709d207f436c85e904d21f74229800103f601841af82730f020faa220c4a307d214c427495cf088210fc126873f041e126440c85630bd2115491a41a383ee068c0d484d68f53108c37f87a90eea1fa21f4c4a309d214c442083810a42000425d863f0932129c3a281fb00c20d7c486883f07d20fd441d937b17012106000881a907f10041fa8b8c9077072c9de92032ca21ccc5c4938d18c11b7e28e86df0bf72c445f18bfd0bf62fe21b2c36506f520de2eb835c906b18c482093ce8def195437b464b8476192a17ac2f5282520ce27484eb0a62135a418c6c90c4513e641886570bf21d8427c48319962072c63d482d869242421e8c74107a120a63ae85f8904f08fcaaf481fa10646a240ec0d108cd206e40d83c9868a0f2240dd13106a2401240cc47d053d2036aa6864a8fff0d4c78147fd9fde0d4c81847f7842a453c363914a8fe72a045c88bb308ae2e623f8d063067e44b23f7c6c7229d1fae21380650759171600b8d650b8a368a3f4c01f09ad17962f285e30bae426a3f2c4a3030213aa3dbc7b717611f7e2128326861b067c09c830d16891f6e21d87788f031edc1f68af30f022dd23eac433186a092a3e0c4e107aa135a3dec34f067641ba32fc1df0cbd1eae9ea8f10880b295c54c8a9314de2a44aa6811d0c661d8c2029594833f067c3de87ab16391ef60cf8c1b183d01be03780de87ab372c275432381ea0c8c74b92dc85ef53fc27982f707a91eee2118397065e0a623dcc53d08fd1ede580878116fd179e3498a9686b32bf41ac8b7a88a7179c22942f987120be236fc1790c66186a139c273176e0fb45c243eb8dbe0fac635456d8ada32d21acc35910c51ed653c8a55144629f23d7c7af16c9186e30d8b128f5f2d84a558af08c37186c5fd47ab8a4614a458b47a9884608742bd859e8f474a34905479d89d6138408592ba87cb07e496a83e48f3714fc1da479180ae14f4b0044c5988e1314594478d851a4a323c3d1e715ea2e2c5118b9089b3453c78e914309b242da3b5c27505311d9640286d28ebf1e346c747599dee0d0478c47538f060a2a39ed4ed05311cd61c482fc8b9742dc78e94ad2285154e91c85530b390f4e1b4836b07a6172c067473188c6337a38ac81f23811b6636c84e88e2705a4b1847038e062c020eec1dd24051c2e3a2837e8e1313e4614865719651c160bc87630eda32da381cbb7174a52ac5d846ff8e861c5237ccc67098a2cba2cfc7410b3d0bbe17783ac8def20dc44c43d3819e0f4c08646f18f160dfa27cc4f918f2480c63e44f9839613e2376c23b2ca1157e0d4855e89f32264659437786ee13e2372c11329251b7e5d883ed17051b660fe809687a31d243a8875501d9017e02f832a857702e41e882ba8daf1f4c97046d1982a0e4c58a46cd83de4bea362c0011f250c0611f83008d83000c06780b1005d1ade3b792e08aa302c42a846b58192031c3b746b182ea1a8e19993ae8d2b0424241468b8e1e1c448e24687910e12aa342d1510e1a453233fc0010cfd1a0e16790e88cff405433ecff5059e3d22165cf9321ca0b2c89840f1818603c21b2c22106c919ee109873c8cdf100c1fa8bda8cc719bc3318b308cdf0e4c1c78c768cdb1bd420846698b7a48d2331c39116a9197e09481d3000600ba103c461040e185a325c23f046a29522b2d2c115fe2d74535856516a915b62b68ca68c6715bc46a462d8bbe) (q (ReplayFast.packedGroup 6 0x550c31f801905a20ebc908841308321dac13d937b036e114c04c809708fe4b1423184ed2caa596412580bb007e0d84230880f108a0c8c295870503560f142fc8c18835732dc2b48caa812f06dc16581190a4214c4b2a80272cb2092c1b080e7035613e404b41ab988206ac34987088357072c2d281ab03d2393c60b42cb89d2061c3a28546858f00dc2f487dd1df254e4acd84e909d6061c3a2853f1b6e0b42075c2c701d6128c16584e1049a00dc1cb8c3507460e940fc84390846550c00c829908fe1d4c3c1930d0a264f7400082dd017659641af83238d8e1fc216ec131100a145a165c24d006e0e5c1638c35023203ac1d183a503f2128c24c84a72a860e0400c85210a620a6413580010596105c9bd87d52caa16cc01384e308b6027c40987992cb20d7c57c86eb05021a4c22080c3156d0b2e14c843907460e5c21181d50f76189c3b242c781d600dc1cb84a3050b13a40fe81b58002151a075c03707460e940fc843b072e108c2519543049a17a477c81b501d509fe7a483411f2109ce2e8813b053106be3c383bc83571d8c2b486f88313185c85c81ab1e3d06063ef874c81e33fbc1a090b2817744a419f905e80b30ebc3a987bf025e47d40d782ad017500de0c080370a8609cc0c08059006e06041d3854303820e8423f91c12aa60554097812d024e006c20c947901e1060601b8181031209ce66486ad045f0e3400c84a3070e1f020c4c53d006d06062518499094e550c12693810bca539c01b86bd0c7e006429e84eb09c20f5428c817909da5684263875d0eee221402383ab08fe0544231818107c210640f081d51baa1b0415e835b08b2138c4078201108a553429581891c8a2f6c5ff8a9908ae2f920c4cbf115220f145ee41818cde1e8c26c417987aa13ac3e0937f043e1e9c962411d83aa04ca03bc18b008d00f60618bb6806f00dc08e803d0fc900de08e8037075a00f403b84a3003211fc24c864d0c9e0a240a284e1256e1c54385411d806e0ed203bc037076a01dc02cc18100b101de01b84a3007a0ed403b83ad08fe22140aa95430c7e0064348841901e21e0c913930d0f7e14d425887f7020503c633785ca80a700642994037807a014c21d8423006e0e6425180f108161c5c03b818108fe470427d80190c9a193c2e884e1256e0cc423a858127d903c602984a3006e0e6401e84392702108c2539543049a126434f8077186a06040b9812d08fe09340aa8019082e4dec000812f07aa138426b84730f7e52f4360835b2caa009ca569031058e42b201bc03d00a610ec2118019008e0ec403b8037254a1c5c3d3847f09f6193432794d9258900de0298077094600f41d88047087610e49c084230032550c23f8499006e48940ea800308ea05443778464806f3ce408c83b108720f8420b87a71cb24dec23a83d50d720544078830309660af45f4851d0e0a00dc5fa8bf10c664cfa078c43b0846035c24382110966000415e8be90186595203bc4a3007a13aa029c4a7007a07e41cc93db2a861a7c9c082dd09a500f6253879b007a11dc23e92a500a64e04251840b0a7e179429083810c7e000403081191cb214c409e80770b3a00c42fd862106b61ebc061845b1dce3e642168fa080ef000431f85fb0c42595406187ae80c308ac2a340538eea0f3201ec79b094612649c0847708fa00f43a183cd0a7e18fc29084392a8618ac33080010e961d0c3a8824d070200641d88061244a014c03b85fb023215641174053a64609fc10181d500a61fe2030c74b03a200043298521070218fc2e7851d2a9a14c49018712807b0184078842309461264126954300320f3421c811d03124894192932306de00f437781f4823b14fc20b937b07c214841c0863f000217ec2e781790a3a55342988273023a1b7c6e640f181e2018621d853f00c103c6542842309460934aa1938108ee11f429083810c7e00641e6843901e24894142818900ee0e6408c86950bf608be766832281e3148431f853f150a12cc11785cf0a3a05e411b82cb01e209ca1e6d31300c101de0298d5b03ea01dc4454189876214e40c486bb00790a1614283cd06de00f2259c5e71531124657d947115fd0f4698183d088bf207c1a2882c8893000422f444580021122202c761102d0e1e29e83868603000418043d187a2147a108c73f04210c4e20493f0857718ec15d421d88460872160c2c106250bd631a82f484b7096c3eb416d84b205b2014c655005108262ec820887d700649e343cb84b617321c3c57f10a108463a583ca82830e040a041f9894e0fac21180610946006427083d503f2193432787750b3e1bfc10e84450662084426b41f985a2018425184eb252e07e431f954309a6011c27587a7258a4f74000840517d210041c343eb80c20b4424841f985a201841f58491048a128c0fc4491808e0ed40a143eba52e128c0fd43e997e615ac5fc4377965a0a72168c06109460b443ce82d10946534429d435d8b8613aa168c2d10946018400c84a700020a841cb84eb09c207f416283771cb204f4250835d24150dde21182452426485c09886d9003a145a168c001094e018425182d1058a0ebc27583d509c20ddc72c821f0ed6514a1bbc4a70946485c253806109460b4426982c5075e126427286c707d20a6423c88b70e8a31cc905859f06ed0fa61d792110f5209d441a8376877b) (ReplayFast.packedGroup 6 0x117c39f81b106bd06ae1f0841726f60d7c0d582b515022ecc5db95f7175d0ad60618ae715de3ab457141ab9f6a0d247b540f39ede1064150409f8bd2027c04a82d0813f128c03485e906ba0b42034c0050bd20bdc25384a309320c8c03480f3008d01a603c8313048a597400086dd036e16f42e98069287e0c7c8df83290e7e16ccb2c96550176092c9bf809f1bbe00fc40788450c8e13843e084bb09da0804295823b03560ad41c28230856b31141dd8c3a80d30c4c12280010b8216f42dd85b9056a0a5c8df806900aa1d04098828b0ab20d92191c5e905a10bde32785e90b8216f42dc84a70946126417b430d81121f4a17bc0010dba0b4416084eb025a04a402382a1052e07840ea841300d208949bd82f70f8211e404b926885ef2c8414582ad0cf1017e1e9805e85bb16f42dc850285a30a7c0a1400d88a20032163c18f24390af6023814285130a243b6907485132fdc3b38bf881d30c9c194802501d10a16261831085031dcc27b86da84fb10bc9bd841684f712049ab427381ae0dac279407185e201c212cc2590ede09ca07ec17502560494121825904e60074058846d01f909ce15c82b70712127a119c58b03f508be26f84aa843318e415b42158f160eba108c4510efd007e38e8717003d07a62fe9262816b0da405a80ce83971c3c8be41af87b61d2428c9518834712f40cfc5af0c6e1c8a0cec2d30a9e0b120c4c3e916d105e687882cd22fd05661938329002e19a20a5c4950b92156207ec17504b203f4072873709090486391866d0e5502d605a83cf01d20432005c00b1e51046e2f185d70bba47c2089c579092612aa05bc113016e156c2da41038bae040a087d4a525a60ae437d855c82071b1c34c40f1a25e03b61a09014811b43a4166915e806f430c16690ac804f2034aa68b0c80173c441668f1c800b00140138037001603c43568cc9049a0e7c35e829300024a04276829108f21f5422c88091016205491d80ed02b24b32013c03700160a4c00080f1012a07e41f09281000a13b4049808d052218fc00c84790946052c04b8187005e3ce410f8099036e126405d824b2caa16cc22c84e30c8e202440a80ed08b2202c91d880f108a20249218323040214ac11b802681e314c400240eda2d21df486040ebaa4a418a06ac02509960fe204bc8b7033901660638452800b002c002805908fa08ba002c381006e002c04a829308fa016404985e503f2558c25183e10e2e1c7408c84e10b3206dc952840d075e154c380863f00325784326864f09320a24090800118e6194c1259659017616cc09a845902722d14407939d10b231a42ba859b000a08fc06a84c50a9a034c449841d0f85016625184992a8600dc02c824d001611f404a851902f1016601b800b052609342f2809503f2128c24c84a72a8611f404982910c7e05e43e083d506ba1d2c3a782110a8a1bf400d81b708264f841cb82bd061a04e45a2819f0b661f54b2c96551bbe2024407924310b2535c119857280631ffc77b40278c2620dc2d58e45091d007e32680ec801700dc02c800b004e11fc66486ad0d560064018801f053100c63b985e9021d009e29e800a803f1e0c23a400b80b2128c01b8019001614fc2758ef90c9a193c14c83d11659002e0058059094600dc00c82d1075e1c7438b801f09d63be4326864f024209cc3b595a6803f002c1d7842700b200dc168871d003e1dac14c836f04fa14042568660803f11dc2988521006e002c16883e1075e000402c84a30e0218fc1c080190bd20a3477c8269246a13a4277801709761264144874506fe03c40ee827f0432356c21781af09ae030c0e18671012e5174804400b80b2128c380803700320e5c1d192a509421dd416884a70e2e000400584eb09c20f543ce8e59136604cc09e8031003e1324326864f04e5007e94082bd06b604e423096552cb2030c407849110b215dc29485251745002e000803707460b4421c80590e2e4a942538775094612841cb84230e0218fc1c080190a4211dc00f9281053209ac17b82850232396426d813d0c9a193c24c82730ce20d6c271845b1012204c4079655004e59642d9879910b2027c375945d0016549c68880c3050215dc5bd965116ed002e005805d066e458a00fc4770a6214840008059254a129c01b83a305a21dd425184a1072e108c31f85e9051a3be491a84e9002a005c0fe813d04fe007c96092c3047603ac0618b992ca22eca075cad32ca22baa00fc0f104fe077432684e909760f84380863f003e194c07584cd012e030c3ac80e70206046c5bc8bad17061a843b3955482373b64901835882072e9c9018ba8812f1ed404b85f526c103ae078824f04fe12ec2778019096e03ac2e8401f81e2093c13f81dd09d212ec27787010c7e1404192801f0d7603ae26b85ed0a8a025c06180bf0eb215d48fb80e710aa216c42c81a30f2a203c226950b08b61dec08d9008812f13bc3da93610386062477b90090c1647dca934059894e126425180eb058e550c1268037003201641cf83a90a7a1464acd8299186a1d4c0bc84e10f0611fc0328513012e0004269824b241613942018836812f10640f082dc80b3129c24c84a301d60b1c01b8299058e00041659543006e18fc00c8097073a14fc34884e10f064b1420c84c700b2134c10a87ef0205025e135803707020b1c00082cb2502))))) (q (q (q (ReplayFast.packedGroup 6 0xb5618a91ae859b0194ad383308583532c34341a3a562098400a81a2831f33340c742b78a86332207ec3af00ae03f214dc06504861f62143c53f1b3d04ee09d829c809301248094271823644fc85a91331f26447c8a090e5049e17d4225803f08c219dc30e933a84cb0d5c0fe425d851a0b74132414f8002401a082c065020901de0618b6680cb000403b8e01029e348c032834b1ac1053e698803f000201dc70082870bb20974a7d883080ef053c03b82c1017a09c20a7c00104ba0a1c2fa8d310bb2109c2118ce500b622aca64861e80ef0a4c03b814e850f000470e427180ca345a128c05b10461b1c128425980b61b1cae5825190ea188a120c00122bd089e02d88228433000478e42079b06204c3ca8809246e17d402d8de71b1e235ca56881d010107b6000914e839f0a4c0234157a00e0b347fa40679e3644cc89a8415227d012680485d326aa403c0f685e9202a1b1c0ab8049200619dc08188a5066a018c8088067094a3d22033c70103da17a480a900f0d8e402422585b91ac21174404880b2476071c7f78317051a4c8c1439325059e3fd417882f300ce0b5420c404983da17a480a900f20121b1ca9088d7101e17cc024900a82af174c2f49015200e1c3c34c833b103616b433a9003201a07f408a835702ae3fba024c1cf06ae07b42f49015201e1b1c2e980491fea1274803881b0e1e1e3434c8fef0b5a055e1ae94a11ded01260f685e9202a012416690068093320c2de81cf108a07b42f49015201e1b1c2e08d6106420b3c7a492b109ce055c02784ed0a261444239852f193200bc0aa802301520ccc1cb8049049107b603485ea80b3114402c409f844e027a0e5c06505ad071610c94208383102c95441af8482209a0bdc5d5040d05e6796825082d756341b2416989fe48720a7c4230fd504ce03286a2820b154415b4101853a050a07ec0952be10236367816725b1021e02685b100ca0d0c0994071809a01c403280ab015203940129612810b05a46524071801600649d7845300ca074c0ef86272a5e14f423e80850e8601c2042c06508fa14f49d7801908a6074c0ef8627001654bc042874100e10216032847d009a14f49d7812d0032114c0e981df0c4e14c426f84a72a5e1cac993800b02320a640468421010a0da4043408d8e560e0400d8a850042021e5fd88c7180101c60388299275e04b4a979315076901c614d8cc5110a0a8202cc2532a2100de986837880431a1438881ca80170064032804d25624fac2dd800b0cd602b45ca81d303be01c40108293006e03f402c8389005e525c001853d0389016600581290cd500de0ef81eb03a633340568065009a00dc084810505ce47f40d7403787120964017801b292e000c0e081c48043002c9f585bb172a19ac0ef81eb03a6333405685bd25620064032804d006e04a41128389005e033c9c8865f0042053c26b8c352bd900de9f585bb00162e5403892b108fa0a72005d2b1020207ac02c800b05264b42005c17b09b64ac408081eb00b207b4a68836b27d6174c05e8119053a0e04000800b010e00dc0bc808d00b617d46c195270072202440992370f2a09c41378083026e034411b816b27521eb20f6c28d25a10166080812902f60164026810125620a3417c84db29a207b40f5872b06d64fac2e98797010e100c1fa8edf159a31e42f08c7c80b3040418692b1053a006403281d303be189c02c430d8202031c032810103a6077c10b82db8032114a0bdc10103be07ac0e9836b27d64ac400c8065009a0b6c149828f042e4b4436e817b018e0c34112825b14662c8216dc101018e07ce00c8065009a197c23f410186d64fac2de85b925625344032804d0a1a16c49d78b4b257602a41a1810102e21294962926d27ba07cc380812126ea4bec39f841107fe37443cb831f1e464564185917683e71b7420c82db23c207cc1af436ba5625344032804d06d614342d893af16964aec054810102e212949f585bd0a4205542e985b9258a13b493693dd070e1c04090937525f61cfc20883ff1ba21e5c18f852f108a210c407887d11361164462915c870f148436e841905b607cc1af91cf1e6e00e4100436b818e077c0f581d303da148400c8065009a4c9c32f822508fd0c2685b8f1d00b60c22164c8091026202c91b879505910c2678e91512286177c30f422383da1caa043d14f22a2439c8a19149216e11642fa800d101101966ac836b04461d542148423070e137426f80870a36019460783090a463b521c3c36b1b8a38146f082cd0952388a1b5c0bd0c7a10a42118dc51ab21e5c3a3874f0e4e10942148dfd1c323784702871107720b3462c8abf18ba0b7c60643698d1646a438691ac86bb20846c7435b8e1e20da1acd0c3215a0b3c7b9417784860064048808b02ee019c445434fa2460d04804409f8162027a08ec019044a1f8a083c10702390aa6538956280bf0aa402f4239847215421a1c17f0d610b9e09285b085af3ce40f5817d02e61a8a0b7c2e7069e0b5a0b6c16f02da0f2c1ef4337851a0ed2194c8a109550c8e3688391071e2c7206acae101aa0d0a17bc3d7086d0ad63a08724836333340d841c5875e00841da41b184da07d20d5c85708c103ce0e28722813f41ac17a80d680d3001432786dd00d2129c2f485c10c7e128c24c84d1013e050c079835d0116024412381ab0886) (q (ReplayFast.packedGroup 6 0x1d641a7830b02c9017e37a955a80830014020805f199204b402f8005297e10342c580410416006495284ab25a648741d7805127d6491c2de84e10ab23b3437881131e09017e002858b030a4a9429e83af297e07540f0840d0082082c00c84ab00be004c00e833b09b61bc46df814a80bf0014a5f858b041611f420684ab25a60614952853d075e0d5c0ea81e11996009402f811b248e0bec3cb8359097e0abc2fa934d0f9a204445482b280bf047460e80cf0166037a020c6cd0569009602080251d6a4a9402f8061013e10340f581e103aa1c7438b835d06ca02c405180cf0286143c07280dd027a4f841ba823881bb19e417e835f050902c604f840d00c20094020871d06ca07ac02f8eb5254a08840588679074e049406e40b1816204f206ec221013e1034030802500821c741b2835d0e2e07540f0805f00324a941d3812b07120d7c77d84f7164d027e030805f0082009475a80eb013e129c1108eb500324a94162921305b218c405894130e3604f417880dd28961f4c08481810d4e0c42075c1d3034e067204fc05f004a028c0a1807100be009405181431d6a4a9404f82d8814705c4023409f81ca358c0f1859f0c220c42030c06100be009475a92a5081a07ac0f081d5013e033c051814501d619e4abb831081d7011c0a187510002053474682e50a7a0c4489f90b51e363b2c89940a380023ad44d982310e861d440eb8b2701ca1b6a04fc02503aa07840f5874b0e861d4402f8eb5254a088417a809f0cf20df43088b26813f080c1af40618b161bfa02fc005008352fc01281ef081a082c75a82c6804b08cc952840d004a1d043a187730e3a1c7c020800100c1010600092b104c2098c00a80170b7616f415c832d0cfe0d2c99c83b505de090c1aa850703e900962c580252702068a012c05f01460004119840d254a0104075858b1ab6027c01287511d1a00141be4025827a009400e871706ba0b0c9f0831709e20c44031409f8b16010405180010466332c39180cd013d03ae02080a3046610341218145071a0da409e95968083017c05180010466487407584490e4201040238243069607d433c821b02ed0106119844906ae000420680410a8e03341a987fd24723d6c81c8f03049e17d482e809d00b608449a6405f8002028c95892a5046610340f281f100be03362a3836700a9017e95880bd00020f8415b8ccb0e461b8c379838b05f6151c02a85b70632017c066832f15162f345eb8bd503422ee2197c32f17e22fdc5e88793177d0cbe00094cf0ff61fb419794b515110cbe1e087c917790ade00092b1000a0152051c001254a028c3a8832f270201541d682b707550cbeacc80a3800208cc206832f07760ef438c86f3078a027c05192b10a8d028e90e8261002a18dc255409f8e92028c04f82fe878b0afc0da43bd84661034acb83bb865e00049c08546875348e4abd4233a97e129c1194223a5a64872105c1eb044506ae1e283bd077600e41e883a900160f5c105849b069206ac76b83cb1d6506ae2f18461101e216410585910b1e06ac2b88e550e22072c73743a9878a0ef41dd803907a20f4c1e683a907b6126c23b83ce87b7082c74e81ab1d510f5e1058db1035636ea1e9c20b1af206ac6c043bd878a0ef410583d287770f141de820b07760f4e6998e911d0a576424d8e7a87770fa41e2820b07763b5c1eb8d79001636c402283d287af082c1e28ed700860f4e1e583d68777082c1e980430356343476e80430356082c1dd83da87a70fa41e983f907f6002c6ba847d19a90fee6d6847d19b50fe61058045035634341edc47d1d9d0f4e10583db1b02002c6dd804507a50f6e2f183da87d3178c1e283bd041635446a383db8e52577a1ebc49b1d6506ae2f181aa87a70eec76e43a9875249bc93043d18bc60ef41058d511a8e06ae0d595de879f082c7678d751d62010c1e543cd8b26163ca71816129f10f2ea9495dc878b0ef410584a5092e35446998d3b2bba209492187851012498468984c11a7d0ef610583bd079611dc23e8e911cea3a2c67a8eaf1c150ef61e683c5007e082c1e783bd1d510f3e2f18659007e4a74404880f102a21642348e95092e577c74e43cd878a00fc10583cb08fa3a8c76e8d07253a49bc1d443cb8b2a16442c78c8119090f162f18659007e082c23b845b078a203c76e8eb710b2577c24b8ed2878b178c32c803f0416116c1dd880f1d9e3ac442c95df092e3b12105c63f0e7616542c8820b0e5e163c24c84a3190a3224af08acf09162e5c263855e8777164c2c783ba877b116c93784688777141422d43b982aa06dca3e43a98b2a164cae943a783ae37b41884395834e10240fb429b872a56b466f408f847a5512044c019011e022414d43a5805e13543d943a18002581a139c3c304e50e361b4906a870f1b24809411d8e7a0a7a032c065023908e6032823882ef01940bb436b80ca1d6a1b4c0650aa1007e032801e84e7019413940b580ca02d202fc06500bd076e03281da86cb019434a435f80ca0fea086c06502190d760328500800f0194003434380ca1b4a072c06501c9030603280c086770194313433380ca1632001c06500050cc603284f4865f0194279431780ca120a186c06506650bce032833085cf019419742d780ca445a0b8c06502e108960328224842f019410b40d780ca035a067c065019d) (ReplayFast.packedGroup 6 0x67a0e9c10f065100ae06381f303d6077c0e9833b005507ce06381f303a6077c10b81eb005700ac22941f380160a6406381df03a604b4198807103e5069e18f8028828352040a0846e803700bc13b801a821b043419541a38072513a0c0c585055105e62158178829706041b9814a831349047c9402997f200a45fe413d8602371c10288c110c100a60148c01027a080c5b4402980522ff409e8b690346159c0c4937b09022f8c54b800101864d5c9a5941483472ff409e8b69152e10049af4029827a2da45e983ef03462f640148a9683472f4c54b8be317fa04f45b480c30eea16140d181890de60004a01863f0e45068e09e8b6907de2ff49af8a9680532ff418a82d528a214844018801105e2ff418a802917c505460d192b2827b2ff409e8bd9003e30041fe86490b462f8a09ecbfd040e192454b823f027a054481981a703e9054611f815083eb2f4c0d483f11c8a2fca09eca97047e04f40a8c0bd080a2f8a09ecb1104162f0454b876d048a262cafb85670ad20c4c5f9813d0352033c0fa8dd5026a04641f5933507020ec4a5481511611082e32480011c1e2f4c54b865705be168405e85670625081e00f8c008407101c11a856f0c920e8439996328387104c00f8410836b17640da41a584620d24207416d86721614ac440c5844208a204ed13727aa4392042c2030d8a0a9c31f8001034a19e4872913d04aa17a49f5809d024a00ec0e1913300c636cc4048813101e202c1319235283e1f449218799113a48ec00b80c5040e082cac7824d2a86194424c8c51065a0cac30c83d926f60edc0b682ab04d61d743bc85f906260212105c7170e3a04ec24c864d2af244dc1339138840f000489985e30d7a081c38087170e3a1a6409d86710a65081e35e863f00020934328832d0656186489f83b70a960aac30a86231051080e25182a683f700e42ef8cce83ef118c3dc41e38dd20c6c1f683be83b710249128319241d033606687fc83b3012c0288192835b06b44fb41d7851e3ad20e8c75f1b0506d61d9942b280106c61b587be8357051475041a38116024437341a1835e00b45c6419da0ca0cfc897417785ca003a0b5c673002105960ea81e1019d04360ed810c829b1b543ed414b81ae0f1c18b414983a2115209ec21b0cf504ae6018de4824b0004802411d848a0e52089c6c922fd00de93484750c0200da07ec0010ee20fd472640f596ce2d7c5378b65047e5942079c1091c55037e27082f30f8103760b882490665036e000853681830ca490e40b18356081a051c1ab27fd02260d5846680bf06ac9cd404183560832014c8930d2e1cc4014402586760a5200fc58b00be007c02080db0752017c00f92a50f2e00942a34041804a017c00f92a50e5610343cb80412472151a020c05f09d1009602f801f0082009495280b101821cac051840d02b21e5c0318b2101122c8413481e503b216e41738f548183007c0588041004a030438e8717283a507c009813b05160a72060c05f0bd209a40fd40b180be007c05880c101b74b5c206945503f5030602f80b10bd20104a68941d1ab6005cabd923924d20dec12b86b30c5e0302058c05f00821cac97d840d016209a42de804f075249a41bd82a5029202bc27480c18b06135a058cd5b04560dea02fc01f00820094952879700be1cac97d80a304160f8420680b127d6097c09185bd0ab203041bc926902d64e9c135828f09024ce4191866306ee12fc29086c92a9e46bc63240c1a7d616e40f081d50f2e0b9c14e8095164209c2058c05f0e5610341058ccb25f6007c160816880bf007c02f86f525ae10342a094550c620f9412181f880bf193c326801f279e01040128019025a04c477c84a709320a5c40c93910dba48e40fc80f50e3a07540f087170181007e058801f0b160104012801900be332c06e80db05f5037601280410b1602c402f872b003e4b4c14381eb095502c600f82430b1600640d392d7081a0ab405881f71bae1f4a02fc05f01ba017c00f82430b1600643a887430e961bfc06f81eb03aa049409582f9040612643f040df8b16007c020802501be022612181f51ab6086c04492f281bf0004a68805481bb007c020802500320c9406dc2fd04ee088406d80950dad017e00f82430b1618c47f3946904da4df200fc58b0082009400f87431996197437f80b100be46ecab9827503623be414b405f8082007cabb804100024a943808b2100be44ec8998837227d017e020801f254a2c84012858b0e8602c4665800110323be40ac8062803f017c00f40b18dea152202fc58b008200948fd827525f6167c2068324803f162c020801f00be028e3b980f280bf007c02f840d014607ac2c5801909564b4c40282fc81474a94590805f081a010400090050682447c0ac835320a5007e02f840d0b16009419282790506009402f840d064a09dc00c864f003e20141a1405f8082162c395859f0c2207e2020c0a3081a017c91c80412af5017e02f80410369028e00294be80bf0014a5f840d0b164bec012828d0526017c0208019254a028c6ad8691075e0ea41bf40a3800a52fc206858b25f6009402f804100324a9402780a3018e1ad410a40a3851a13a491c837f01f9027e0aa861e80c3016c2fa82c880bf0014000877300be01041d480610082151a030c77300be00941cf86bd00821c0414981590002))) (q (ReplayFast.packedGroup 6 0x13a40c384eb0a4211f423b829d027648d400b805328f6135c17986531d4a0b348dd8063094e011c00f813f000a18fc5908edb203a46fc0c6822d0186480c5d7839315f5014e02384cd00a5011e000813f049a009c00280470a7e14c40fc8499094620642f48ef9246a54e40a484e8808f04fc013805f0ef2001403484a32b1e13ac77c8109052d009e9c080052032000431f81a7003e011c014831f0a4214fc013805500e2062407a80c3035a594454641a7800a406400081a7000a40640008521005214fc28e80470c7e077454686ed14ad0776023863f047e59443498be4831b18fc7cb8fa11dce06347cc41c58eea4cba0d6c13f15ce0004002831f10322a4a0d4c8870389044608881ac82d708f453e40d58352430a00cc01901a9006e00c801a81170064045415980320e920a9c0190dcd054600c87be81e3006411240d989da4b12065c44b0c5102be22e880b247602bc7958f350d9e18543338f1c815f175422e8001101648ec898914b2ba219242ed407d910e0db203bc04f001609a42de802f25624cdc06585b10cd602a4252807d06da0cac03b810c80fb032c2d88b4b074610e41cb830d030e054a03bc39d04910186134802f0002018495883970b7a5344005807d202601dc1a081f1225a16c4195407f8682448a03ec02f0002129424494d100fa17d403f869311ad01863808001005e1224a5094d10236002c98d807700fa018403fc2410e1a456a03ed0c30e1a42fa03bd17f0e1a45ea030c24f08b2204422585f519e6235c34687c50c824054794804300c1019e3ac845900720182017c001001600bc09282690b76534402791412266010c03b94e521ca01f40499137253a2024407880b2486227491d94d70a8a019c252956a80cf44cc225913f02f620dc462846f0c120044006847d08ee19dc89c806700fe447a03ec12503e210241a0822b223d01de01791330896002ca689141227e049408d804f00ee3c6c45483411012203c405911f113a48ec0e690e50c3a01f40f8956b227a231418e8609013b1a3c008407da9a200bc8a0804f0016070c1db80772266049478d8341223e0734872861d023622a4405923b101e227440492430fa24ac414e826b0086112c89f84190196024c3808099013a05ec46282ab0cca1afc304816b01b101de017913329a244fc252956b106e11f4237402f800200bc134800b08fa0d2c024402f84d216f40279337001600bc2d88093094a09f4419402f818e0954027800b29a24ac4134800103e20a7499b81e5067606dc2dd80bd0d6e00bc03e897129ca102499a874103d6056476d901d093603c40ee864907aa4b7c2908151069e5854404880f00ee2164503857680fb095402792b1015e0a7499b81c303de09d43c58321001e01f41ef41efa0322c820f5c22b054902be13485bd0b724ac4a68804f266e002c00f80cb0cd6007c0548b4b053a129466592fb1af60a2c057836d06e2033c98c8248815f1dd405788dc83c7000489941c5a6f607141759394839b127491a41c9859e438a0dfc001056506ae2ed8649105506a61ab81d080270a340094109854201540d28109029501f603e8412833352a40cc419b837e537a0cccb57235e2cda0cad06506a640520b6c527291a13f20adc29f005105461a59012827b018c07ec34b066a400a069c05507ce0692057c01f0b6248fa049c0af2bb502469bd937f082101de40a924300ee37943d58f2080ef45849ea90ea80bf0014aa980fd237e024c12695430e7e1d0421f801900be04b420b815100ee0f7c034869c80ef30d40d5810906fa21e4354809501221ec202fc0fd087e3be404982bd1e72017c06981ef06260934000807681fb554c12382bd00be0914069c21f09460f52049c01f0eea46fc12382bd00be024c0c0407780aa15640d2405f894613acb0295aa808f01dc5ff80470d2600a2023c07717fe2fdc54a813f027a2d9c2c3805f033214f402382451baa0984069802b09d5034e2c384ab0626088a023ca9517ee01dc5ff813d16ce017c1028be102da161c09f800117ae10d49ad80fd100615a405e882f17e20fcc2558047090207dc25a405f80ee2a545fb8bff027a2d9c0b68001047e034c5f0805f17ae10d42d4935b01fa106c4018569017a1e845f883f32542056c587405f952a2fdc03b8bff027a2d9c0698be10a7a161c000823f0032065403c869102862c3c1cd8bc9083e04dc02f8041017a1fd418981e317a106561228bf700ee2ffc3b18a95047e006495087890f3e2194a4e8bf10352331c6ea872d2889034e54a80d317c104f62b7813c82db100c5ff413f800a406203bc01900ee14f40b68005050101de0cd8b0f003e2fdc0e482470eea04fc5e891bf152a01dc5b384010eea0e640028bc90b5e2fc4ac98cbe827f102c0ca813e83932f5c0cd8b0f003e2d9c1fb8bf703d6201c40187a1003e2fdc54a8077039a2f820cdd50302aa007c54a807716ce2fdc01485292bea10040cd81f308dd066e5fb8155003e2d9c01495f50a520a2454a823f076a06545e8819b039249fcad441f38a7a14c4014950329562faa0f5c38107220e0c01486a5179107660be82488383204c061950e8283050436e802883630764a0e401384ba004c2e241958b0a00140e0411d8b0e04720c8c52d16b1022e29f81950322022c0d8413382fa05cc099419f8eea) (q (ReplayFast.packedGroup 6 0x9c97d8ccb00c600b400f80530002015a029c4c90216136c00f8513114211c423c810105a24aec02881c501161cd402980d700d9015e04b94430f3a0692018c4db0b0a00c409d8056806300b403184db0b0a009c66584bd00621f0406f8775038602dc450811680af00b403180050b0a332c25e84db00624bec00f8057116e510c72c819f075d015e0028ccb003e144c239805703861b9421c80cf033d015e45095bd0436054c17e80510a1100c6085801f28f648e434081150d12025c20582fb03b201bc086402d8af600b4013872a805b009c02b84cd099e16bc3ba81c300ca0004016803100be01ea032c5af0eea070c0d986f30af6024497d8057099a007c000802d0062019426d807b0426092461a8171028634e4249815080cb16bc3ba81c303661bcc2bd809125f6332c02b84cd099e007c016803109b601ec61a806b00ca034c0b440658d5204bc059806480d73ad495d8095069a1aa202fcc350386007c0e585c71d6a0e7495d40578de615eca5285610386083c3ba91bf000a16ba018c02d0af600c402b82a1000a1caa02bc6f30af6015c2b180910b2e1dd42d74057805a00c4940801f27ca15ec0d485450e0238fc31d80b925a6092cb2a81a52cb209b4087840b1bbe001426384db0242203c25780bb10b207642ba8dd702a2030c09c40318af606a437980511d6a4fac77c95170b76332c395877504da02442b080b9099e006a016c6f30af6007c0168031004e13ac2d7872b19964bec3ba80910246183c02b40318a8e05bc71f8110805b15ec013802d22b615ec2a2801f0e0213a4219834f098e009c03a87450126026c7cb402d8af61cac2d787750386529426784cd00f607f41ab806b0012177400f802d0a8a1c04275845900fa203c42c85750012177422c8809246e0d5c02f8555019a363c23e803080bf002418c807701323d247d094a11aca06e4773805f1ee501ae808834b06a644f483094a11aca45ec79290bf03a2456a022c01f0e0214f4298853f08ee11f4013800926ea1614b1c84bd016e332c97d80450a8a087402b81fd1c7e0d5c04c83370142026c808917b217e456c035916681433e5c7b98ee703a23e8204dc68300fb0b3c2fb8ff480af14f429f813d06da01f402b8337018a0bfa022c009065251ec13f82cf008a3fd204cd339069619f2006c5f5246e00346c7826522ad02360138008808b0d048714041994621cc62f40098012010423e8f28801345e48af807520ca011400490c322fe17d4235400980ea419400480411e522cec1a4914080eb00240208f2903ae0104794800900163e8c8af803f173a4504861917f02264362020c075001202340899141248e430c004808d00163e8c8bf915f0562010467c4075801202340058fa3006601448bf8e2122be0ac46c18809101e202c3e8889d2476026c8a0886f1cee531430a90c30b5616b42f885ef22d601d4052912f04b6028404c90f30d321d8406a85f901461ba415540d5a6020ee41b040a581360cd48a040a18012023404d914100a207341a29150813702348bf915f1b06202c91d80090c46491c861408d813602340899140813701e4046829f0052026c29e9178813701e4046852105a10236046917f00120b4c90e915f033a171c07980d501d1023604680710011023603c800905a20226015804d0016072c92884b8801345fc00482b10142457c225808d202a3ca401a931f101248dc1a9906501da44bc00990c3049e016c86c8d8f1bce0104a56835705ca03447d1815d0136003c044877b014a43ca004d01500120d4c8324009811a0364146800925623e8a004c0a11e520ac48af90152a4e4c04004858881b30ac4050915f1e5233e4861409b81f603e48b981fd225d02360469179202a0284794914102be00d407388130f2a542c23b916a811b02847949015228200d404690c31d7a1e54409809a811b02348b59141202a457c0508f290c0a01d4290815f006a45fc36780d9040102368bf901501423ca48a0803505620232050d015014211f48bc915f01fe45040e7819481ff010c8bf8347036a419497890c28143025405091790316150c8a08113005102860ca809522be4054021917f2802202c91d852102821b1c1a080a10c4644bc16e90c281cf457c80a804322fe0ac4230409ba4c2457a020c5f501c2039c019805b049e3884158915f089639dc454944f0c3e1d9c40492371b1e09bc09b8b351122225c3f3804115a203fc04d4147a2ee456479181a32179033e05980ce827f196c9d8952d05d9035e443847928820a7c24b930d01ae4fac0c340d788ee1b7424c811b08f2510414f80d70e7e126c107930d09da097c0cd83dd087a00043bc831f0862007c0c081550a5e211440784590565035e03a803703d24c3435c80d70576126c23b81470932052c182406f816601ba091c3c301d2048c24e8263287e070a09dc0270a325622099c60901950426231944681eb04b41a140198a620062075c6c70c4502c60ea80ea80d304b40994063804e4dd202fc039016100b601681af02d60682029d2b3025a0db2023c8d70be6065a013c017004e011c0028818808f011c32680050b0a193c0008017027e009c2708053053e0a5c04a85ff0c060d740fc4053aaf2069200bc0530002005a029c0050a7e06c200bc047027e128c2f48027000a07e438e87171df2) (ReplayFast.packedGroup 6 0x19d402380190072360c0bd945d1022190c30481890f8a0a341278f72808f3e8497881cf08f60624023403f800218fc01085bf05c600fc22d880f1022227431f82d30002000c01b85bf0bbe112c028826109b607b48a48675242a0c1c14690b702f6093c01dc5f50c861f1201bc0010a15007631f8001000600747ce8fd722b20b3c01f8eb521da1d5c8bb88871c7e116c1729129101e19dc44e921508de52841468f231d9642f200ec63f023200dc01d93eb09b616ec19484951cb201642e9801d006101660009407059e43ba01dc0370c7e030201bc031092600dc0008f9f059e136c08790ee806f177c26d801d8e1a00b400e8545294a105c0db87290ae9007631f80c127d616ec75a870d0c7e0f840008119000600b422c8329101e202c24a84bf113a216491d801d016639644628531036e059436486c301ea15dc09a82a7072e0662018c63f000600048ac81bf09b6137c25580b903a500660008018800700ec2908001004e000c02592f1039e0c7c0188f93226644fc86f90b4806300040188037037e073419a9122806f000400480371f423dcc41b864919e500de000800908ba202c91d800100120cd401b84bf039a44b201bc6150c9220da018c0010b7e008c7ca81ed216e00fc0da4023800200241ad82e880333b9c1718218800700ec01185210002000c75a804904c5000e00080270012000c7738f271e3e36cc36388371016192437040038076008c0008521004e002402b805108fe118c2ee80031f2e16fc0df915d0d8e0b3c0e6912304a619dc00c861510ee490c01890b904b21f3c07082e5027e221c6da9154806311fc00092470f061b7401b913280330004290802700120b3c363802d0c92190c02c90b9248e1b745ae80190061016636385f501d621b443b844f142e48dca9a8de6800700ec01180010a42009c004805700a200e402f84bf05d207b40e6912d0cee0164324945d063e0a3400190c080b3008c0008521004e002402b803b05d207b425f8051039a11fc00190c1248e1e0c36e913f006f00dc76d40038002148401384bf0076008c004805700a20ba40f681cd225a094c08393eb0b7616e47d085dd1152202401c844b08fe016c67c80bf0ef6016407b9171257613740f084ab0652063c00180b91f1e1bf40ac405f8002009c0d5800880af000477b90130356402201dc5210075008e29080230077009c0154023804e008c02b81190a4200b400080090082030c942805e8047015c01d81190a4200040b1816100460014a508009055e0b8c1a0821902463c62011c0010046078c978831f227e436485a405f9602192457e405780021484013802b008a3e4c0b18009005a1b2c36e8190808b0004a508044808329b43248a6880570104222802b1fad0106000844509c63f5c0048649253a202c91d85a71c7100ae41b8e38803f41441708f908033017c00c8237004e007c65a802b18fe05e445988030f4220bc0208567196e02f4255827b191d0106a0a8c8e8057010408e802b0b0e0c4a020c01f008205540b6852100ae311402f80270012317c18d8063223e0ec4032900300563e442c393dd06520722032c161023e3c641489123225a436485940639bba26cc90f4041803e015c6228137003232d465b870500be15f4ac594a918fe218c08c87e7008214c408e8c5f06360d8c894869b178a0c9a020c01f194601040ed873880af006400f805f00c6015c63f943f0051015e65a8cb702aa15f4290816d116e015c64740638032007c65a8cb70e0a017c0138009185e0344014806318fe3764167808e80c7091400c801f196a32dc0aa8397087e10242f08521037605b202fc01902aa007c02f838f18fe0c3c1c28c45287e30bc65a8cb7046e05542f0852102da059c6478109116d017e1c0801f291e017c1c78c7880bf0e04a478019004e055400f838f00be1abc032816701c60a8c03181e70b0e0ca423c82ae80cb2f6c63e958b10be2194941879f00ca01e423e847901de45648bb860d22c9019663e957f053a50e460b405f871e007c1c0948f070a30da00cc01f15de019439f87410a7a006400f805f159a2ba40138587071e11bc2928add1ada018c194933880cb006400f805f159a14f4574838f08de14940398adc8033007c0aa805f159a2ba4576876d07020bdc4018867105e019400f8ae904762bb401387410e861b547f5852515ba0a8c2c384eb15aa04c4015801909560ca4059848105fa4fd45544065803e2ba4576876d02aa017c566838105ee200c433823b1fd61494ad08adc80c70324063801880bf007c4b88a9880af118c14d40538072068c0bd80610e1e42da022cf9d1f423b9c02280530f2a204c6c18f96808b01147cd80571eb60d1c19e8f93022a3e4202bc3411f22004c1a58f92808b3e5c2258fa1023213bca008809101e2274405923b0089014e1138f72808b3e7433a86c706820d2c0818f911f26009c1a980091eb6071c0098f72807b0b8c7a44031807a2bba016c0312c72007c2c284e1004e01c4117802d008a4fac2dd853f1cb21252022c027006258e42c284e100e200b4060403180c6007c02284db021600c4b08807703964ebc0e280a9015603741684045805a014ca3d80012ac6018c00f854700ee0112029c5312ac500c601384bd0b0a00b426d803100a651ec3e085bd27d600040d2405389b6)))) (q (q (ReplayFast.packedGroup 5 0x4ac414694a10ba6002405e90091e3e457485c915b006a094402d834122b2448c23b81230936454c874883922aa0034053878f10aa21dc09580810aee281c4c3400f8002003c80483512285003e958802f051a528400094d10012003c77b90131fde055c02d81fb02ee3482007d261101648ec404844b256200bc146800129a20024007835103da42dc87385f5013a188a007d261101248dc958802f051a5284000800f05ca0d440f682191bce42da017c001005e206a015c027070200ac0178001079100ae0008009000600ac01b8477006100ee23b8002806f0004004802b006e000c01d803d05c611f4773403d8076000c23e821880770004004805d02be00f401d81ec807b057c02e800100120ba401dc5d50c3e16fa01bc001007a053a018c0011f320b8c8a2402b869600aa00fc079003d00ae33f8123000203f200fc00300020024015801f2012060c018401f8002000c29f80470002000c004853f003e007600e822e805700041578123066a3c62011c1232259007e00080092012177c001845d101648ec00f84772015007e80983870f95007600184df0039006e29e8003804e000c015401585e20412003c001003d000e0008037000600ec01f80050012008c1ce814510f23ad413082631abe4ad400a8049008a0b8c00d801306de145420c836d155a001c275401b8002006c01f4023807e0144000801b8076001400480370006055408d801b09de012c2df801908c2204c3ca808300b6008c85b404b800200fc0028009007600dc0258059024612fc0d582ae80b30004004800302aa01641a0805680b33c64a5690b280a30a3415f404b800206fc8048033824601fa00dc001007600fc0028037000605540288eb5248e04b40b9817d27d60e8c2dd804b0832006c7cb8f1f21724574019805b248a03aa00dc701003612fc2ed82ae8037000c1b48303020a049c00d404b800a000c0aa80010b7e008c184403f807600dc01f8001004e00242df80231f2a02bc0f6403f807600dc0018193037a050c14e93eb0b72012c3a98879007d012e01d80370006064c9f585b9069a4acc0a1829d04ee012c16b92c48097000c0de8247007f00b420c403b806e000c04a9290806f00047ce8037004e002416790ed0076012ca5081cd08de0cd4894403b80023e74013800922ee3c8c01d846f063e4564455845d0b5a203c405889d247618543249214807700047ce8037004e002416790ed22b2048c22e91291022094c0009159089645dc2ea86770682403c92390bd0076051a01bc001006e023201cc01d0955008631f800100060b4c2df80510896177c0108037007e098426d8fa11f36) (q (ReplayFast.packedGroup 4 0x177400580030b7e0064006803100ba027c007c4df00410036002800b00750016000800d004e001480481bf006616fa002c001001a009c0029013097e0ba41a0802303d9001601380050002003427785d908c2202c91d80030012192400884770052004c0078cd9217500a6322800104fe00a412985d90cee032c2f98341201500a63248001224a17cc34981fe80230004006802b00510016002802700020034277802b0012006c0bd80110053049404283070682048c88f40118c861764006802d00020a34009898f005209fc3478132800b0004006802b001e42d47f78f73000a002416782e3068242b485b81232165003e000800d09de513c86c85f5049e176423088090896009c00486430d1e1f1a006c00129a24ac4004802f29420a34007807700c206dc0f8800d2a422024407923710b2004477b90131fde015c8088053187e379c2f0857680230034021800f00c201dc0f881b70002013c017826925620a34a5085bb0ba60d0400894e5024644b403390b280230004a6880092a42203c42c880924864ac414694a104d2174c05e80111e4e43048bd90f119f2126c2bb861d22da18b405383e309190046a90880b2476203c44e88090896000410488c50c86182434780110f8e093c856400d801e01dc0f881b7000200bc13494d100c2) (ReplayFast.packedGroup 3 0xb400780070b8e155c163400f801600b402080050002138c07c800f067a3d6a007c1c108b9002e29f800300161c1a006c00505a64f9425c400b800a002c034812d010e013428693af015205c4168400b804e00040028003030606143d2801b00125224364815a800b00140058003002e0034007818502ea05fc18382a727d63ad42dd8f5504da0054072400f800a002c00b80010012000c00780050016000400b8010801b001400080170012002c0018119001a007c0c1800e801b005c002800b00020064006800900720014005853f00050066002800b09be000a009c0010023002400e8002801b001400080170012))) (q (ReplayFast.packedGroup 2 0xb4c110838d05ea00040058003001200b40098007068200742234013829a09ca007c00308fa0014001800f088e137c002800b05a6000401c800880230014005801305a5003e00280db00020024007815f290e00441a080068023001490e82d3005a171c5a1841701d2091405a400f800a0b4c22280010012) (q (ReplayFast.packedGroup 1 0x1c4058812903be0b6c15e80f10049001e002800b0002000c06980030396000400284a509360b2a001c0050006000400880548007001490e800f0426) (ReplayFast.packedGroup 0 0x4e0014003800102de000c0028007097202b4005800d0112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39140 : (runProg 6 (evenMask 217) (s39140,get4 s39140 0) p39140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h26 h58 h86 h88 h90 h100 h102 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7080,(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4546,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z5312 u20 20),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2634 113),(R Z6354 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3800,Z7233,(R (R Z164 u20 20) u36 36)⟩,⟨Z961,(R Z4766 u72 72),Z961,Z961⟩,⟨Z1871,(R (R Z5824 u103 103) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z6552 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4034 u72 72) u112 112),(R Z7424 u98 98),(R u1 Z424 1)⟩,⟨Z1181,Z4920,Z1181,Z1181⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨Z3177,Z6749,Z3177,Z3177⟩⟩,⟨⟨Z605,(R (R Z4240 u20 20) u112 112),Z7567,Z605⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z6163,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3320,Z6934,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7107,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R Z4684 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5501,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2713 49),(R Z6393 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,Z7263,(R u1 Z206 1)⟩,⟨Z1023,(R Z4807 u72 72),Z1023,Z1023⟩,⟨(R u102 Z1960 102),(R Z5861 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3025 63),(R Z6590 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4072,(R Z7490 u88 88),(R u26 Z476 26)⟩,⟨Z1273,Z4980,Z1273,Z1273⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,⟨Z3223,(R Z6798 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z634 15),Z4346,Z7625,(R u15 Z634 15)⟩,⟨Z1430,(R Z5180 u120 120),Z1430,Z1430⟩,⟨Z2477,(R Z6196 u98 98),Z2477,Z2477⟩,⟨Z3397,(R (R Z6956 u88 88) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R Z7192 u98 98),(R u1 Z43 1)⟩,⟨(R u15 Z768 15),(R Z4714 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1654 u88 88),(R Z5650 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2755,(R Z6456 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u22 Z259 22),Z3882,(R (R Z7317 u88 88) u116 116),(R u22 Z259 22)⟩,⟨(R u22 Z1079 22),(R (R Z4851 u72 72) u103 103),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2104 u42 42),(R Z5898 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3079,(R Z6664 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z539 79),Z4130,(R Z7510 u88 88),(R u79 Z539 79)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z5042,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u106 Z2284 106),Z6080,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u127 Z3249 127),(R Z6881 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4446,(R Z7679 u116 116),Z688⟩,⟨Z1471,(R Z5220 u20 20),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z6238 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z6986,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7211 u88 88),(R u1 Z103 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4743 u72 72) u103 103),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5727 u103 103),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6504,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z354,(R Z3990 u72 72),(R Z7395 u116 116),Z354⟩,⟨(R u22 Z1095 22),(R (R Z4895 u72 72) u120 120),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u122 122),Z5970,(R (R u106 (R Z2183 u98 98) 106) u122 122),(R (R u106 (R Z2183 u98 98) 106) u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6713,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z580,Z4182,(R Z7531 u88 88),Z580⟩,⟨Z1361,(R Z5067 u20 20),Z1361,Z1361⟩,⟨Z2344,(R Z6114 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3266 63),Z6906,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,(R Z4500 u112 112),Z7723,Z709⟩,⟨Z1500,(R (R (R Z5289 u20 20) u103 103) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2548 49),(R Z6294 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,Z7041,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z7085 u88 88) u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z736 15),(R Z4628 u103 103),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1529,(R Z5451 u120 120),Z1529,Z1529⟩,⟨Z2652,(R (R Z6362 u88 88) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z175,Z3816,(R Z7238 u98 98),Z175⟩,⟨Z967,(R (R Z4772 u20 20) u72 72),Z967,Z967⟩,⟨(R Z1892 u38 38),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z6558 u98 98) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4041 u72 72),(R Z7431 u116 116),(R u65 Z440 65)⟩,⟨Z1190,(R Z4931 u20 20),Z1190,Z1190⟩,⟨Z2218,(R Z6020 u116 116),Z2218,Z2218⟩,⟨(R u58 Z3189 58),Z6753,(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩,⟨⟨Z610,(R (R Z4244 u20 20) u120 120),Z7573,Z610⟩,⟨Z1400,(R Z5140 u103 103),Z1400,Z1400⟩,⟨(R u106 Z2393 106),Z6176,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3326,Z6940,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7135 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),Z4692,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2724,Z6408,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7288,(R u65 Z221 65)⟩,⟨Z1039,(R Z4812 u72 72),Z1039,Z1039⟩,⟨(R u102 Z1970 102),(R Z5865 u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4092 u103 103),(R Z7496 u88 88),(R u106 Z492 106)⟩,⟨(R Z1283 u90 90),Z4991,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2261,Z6054,Z2261,Z2261⟩,⟨Z3227,(R Z6804 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z648 79),(R Z4356 u112 112),Z7639,(R u79 Z648 79)⟩,⟨Z1440,(R Z5184 u120 120),Z1440,Z1440⟩,⟨(R u49 Z2510 49),Z6212,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R Z6968 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,Z7197,(R u65 Z63 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4722 u120 120),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z1659,(R Z5660 u120 120),Z1659,Z1659⟩,⟨(R u22 Z2768 22),Z6472,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u102 Z291 102),Z3886,Z7332,(R u102 Z291 102)⟩,⟨(R u22 Z1083 22),(R (R Z4856 u72 72) u120 120),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2112 106),Z5930,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u58 Z3086 58),(R Z6678 u116 116),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z550 79),Z4142,(R Z7516 u88 88),(R u79 Z550 79)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z5046,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2302,Z6088,Z2302,Z2302⟩,⟨(R u127 Z3253 127),(R Z6887 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4456 u112 112),(R Z7688 u98 98),Z692⟩,⟨Z1481,(R (R Z5244 u20 20) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z6990,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7216,(R u65 Z117 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4748 u72 72) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1786 u36 36),(R Z5739 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2877,Z6520,Z2877,Z2877⟩⟩,⟨⟨Z365,(R Z4002 u72 72),(R (R Z7401 u88 88) u98 98),Z365⟩,⟨Z1141,(R (R Z4900 u72 72) u112 112),Z1141,Z1141⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z5978,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R u63 Z3128 63),Z6719,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4188,(R (R Z7536 u88 88) u116 116),Z586⟩,⟨Z1370,(R Z5071 u20 20),Z1370,Z1370⟩,⟨Z2351,Z6128,Z2351,Z2351⟩,⟨(R u63 Z3270 63),Z6912,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z713,Z4508,Z7728,Z713⟩,⟨(R u26 (R u22 Z1505 22) 26),(R (R Z5299 u20 20) u112 112),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u113 Z2574 113),Z6304,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3578,Z7048,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7091 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R (R Z4640 u103 103) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5460 u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6368 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z182 100),Z3828,Z7244,(R u100 Z182 100)⟩,⟨Z1004,(R (R Z4779 u20 20) u72 72),Z1004,Z1004⟩,⟨(R u102 Z1905 102),(R Z5853 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u58 (R u26 Z2972 26) 58),(R Z6563 u98 98),(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),Z7440,(R u65 Z449 65)⟩,⟨(R u22 Z1197 22),(R Z4935 u20 20),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨(R u58 Z3196 58),(R Z6779 u88 88),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z614,(R Z4250 u20 20),Z7586,Z614⟩,⟨(R u26 Z1407 26),Z5146,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6184,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z6946 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7174 u88 88),Z35⟩,⟨(R u15 Z760 15),Z4701,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1628,Z5602,Z1628,Z1628⟩,⟨(R u113 Z2733 113),Z6428,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7305,(R u65 Z232 65)⟩,⟨Z1069,(R (R Z4834 u72 72) u112 112),Z1069,Z1069⟩,⟨Z1993,(R (R Z5869 u112 112) u120 120),Z1993,Z1993⟩,⟨(R u127 Z3056 127),Z6611,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4108 u112 112),(R Z7501 u88 88),(R u106 Z503 106)⟩,⟨(R u26 Z1290 26),(R Z5008 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z6062 u98 98),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R u63 Z3237 63),(R Z6829 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R Z7650 u98 98),(R u79 Z659 79)⟩,⟨(R Z1444 u90 90),(R Z5189 u112 112),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2517 49),Z6219,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3439,Z6976,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z7202 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4730,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5696,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6484 u116 116),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3974 u72 72),Z7345,(R u15 Z308 15)⟩,⟨(R u22 Z1087 22),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u106 Z2119 106),Z5956,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3096,Z6684,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),(R Z4158 u103 103),(R Z7520 u88 88),(R u79 Z557 79)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z5050,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2312,Z6095,Z2312,Z2312⟩,⟨(R u127 Z3257 127),Z6896,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,Z4464,(R (R Z7694 u98 98) u116 116),Z697⟩,⟨Z1491,(R (R Z5255 u20 20) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2540 113),Z6260,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,Z7007,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z7222,(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R Z4753 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1799 100),(R Z5744 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2912,Z6528,Z2912,Z2912⟩⟩,⟨⟨(R Z377 u40 40),(R Z4007 u72 72),(R (R Z7408 u88 88) u116 116),(R Z377 u40 40)⟩,⟨Z1167,(R Z4904 u20 20),Z1167,Z1167⟩,⟨Z2192,Z5988,Z2192,Z2192⟩,⟨(R u127 Z3152 127),(R Z6728 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z593,(R Z4208 u20 20),(R (R Z7554 u88 88) u116 116),Z593⟩,⟨Z1381,(R Z5099 u120 120),Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),Z6148,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3274 63),Z6917,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z717,(R Z4524 u103 103),(R (R Z7766 u98 98) u116 116),Z717⟩,⟨(R u22 Z1509 22),(R (R Z5304 u20 20) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2596 49),Z6314,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3593,Z7057,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7096,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4648 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5486 u103 103),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2700,(R Z6386 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z194,Z3832,(R Z7251 u98 98),Z194⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4783 u20 20) u72 72),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5857 u112 112) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u58 (R Z2986 u42 42) 58),Z6580,(R u58 (R Z2986 u42 42) 58),(R u58 (R Z2986 u42 42) 58)⟩⟩,⟨⟨Z459,(R Z4056 u20 20),(R Z7451 u98 98),Z459⟩,⟨Z1235,(R Z4962 u112 112),Z1235,Z1235⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨Z3213,(R Z6793 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z618,Z4326,Z7607,Z618⟩,⟨Z1426,(R Z5170 u103 103),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6190,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R Z6950 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R Z7188 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4706,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1644,(R Z5640 u120 120),Z1644,Z1644⟩,⟨(R u113 Z2744 113),(R Z6440 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R (R Z7310 u88 88) u98 98),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R (R Z4845 u72 72) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2002 u40 40),Z5874,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3063 127),(R Z6620 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4116,(R Z7506 u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1294 26),(R Z5030 u103 103),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u100 Z2277 100),Z6068,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3241 63),(R Z6836 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z678,Z4368,Z7665,Z678⟩,⟨Z1452,(R Z5211 u20 20),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6226,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z6980,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R Z7206 u88 88),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4736 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5704 u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2820 63),(R Z6494 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3981 u20 20) u72 72),(R Z7360 u98 98),(R u15 Z320 15)⟩,⟨(R u22 Z1091 22),(R (R Z4891 u72 72) u120 120),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u106 Z2163 106),Z5962,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6696,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z569,(R Z4174 u112 112),(R (R Z7526 u88 88) u98 98),Z569⟩,⟨Z1343,(R Z5054 u120 120),Z1343,Z1343⟩,⟨Z2319,Z6106,Z2319,Z2319⟩,⟨(R u127 Z3261 127),Z6902,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z705,Z4472,Z7703,Z705⟩,⟨Z1495,(R Z5266 u20 20),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,(R Z7034 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7227,Z141⟩,⟨Z950,(R Z4762 u72 72),Z950,Z950⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5749 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2926 49),(R Z6538 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4026 u72 72),Z7415,(R u1 Z414 1)⟩,⟨(R Z1176 u88 88),Z4916,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2199,Z5994,Z2199,Z2199⟩,⟨(R u127 Z3163 127),Z6735,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z601,(R (R Z4224 u20 20) u103 103),(R Z7559 u88 88),Z601⟩,⟨Z1389,(R Z5123 u112 112),Z1389,Z1389⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6155,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6923,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z721,(R Z4538 u112 112),Z721,Z721⟩,⟨(R u26 Z1513 26),(R (R Z5308 u20 20) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2609 49),(R Z6340 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3613,Z7070,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7082 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4548,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5432,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2635 113),(R Z6356 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3808,Z7234,(R (R Z165 u20 20) u36 36)⟩,⟨Z964,(R Z4767 u72 72),Z964,Z964⟩,⟨Z1885,(R Z5826 u103 103),Z1885,Z1885⟩,⟨(R u113 Z2953 113),(R Z6554 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4036 u72 72) u112 112),Z7425,(R u1 Z426 1)⟩,⟨(R u22 Z1184 22),(R Z4924 u20 20),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2210,Z6016,Z2210,Z2210⟩,⟨(R u58 Z3183 58),(R Z6750 u88 88),(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨Z606,(R (R Z4241 u20 20) u120 120),(R Z7568 u98 98),Z606⟩,⟨(R u26 Z1395 26),(R Z5134 u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2384,Z6164,Z2384,Z2384⟩,⟨Z3322,Z6935,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7113,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),Z4685,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5502,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2717 49),(R Z6394 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3855,Z7266,(R u1 Z207 1)⟩,⟨(R u22 Z1025 22),(R (R Z4809 u72 72) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5862,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3036 63),(R Z6591 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4074,(R (R Z7491 u88 88) u98 98),(R Z481 u42 42)⟩,⟨Z1274,(R Z4987 u112 112),Z1274,Z1274⟩,⟨Z2248,(R Z6046 u88 88),Z2248,Z2248⟩,⟨(R Z3224 u122 122),(R Z6801 u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R Z7633 u98 98),(R u79 Z645 79)⟩,⟨Z1437,Z5181,Z1437,Z1437⟩,⟨(R Z2478 u40 40),Z6198,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,(R Z6957 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,Z7193,(R u1 Z44 1)⟩,⟨(R u79 Z785 79),(R Z4716 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1655,(R Z5651 u120 120),Z1655,Z1655⟩,⟨(R u22 Z2757 22),Z6458,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3883,(R Z7318 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1080 22),(R Z4853 u72 72),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2107 u42 42),(R Z5914 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u58 Z3082 58),Z6668,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u79 Z543 79),Z4132,(R (R Z7512 u88 88) u98 98),(R u79 Z543 79)⟩,⟨(R u26 Z1300 26),(R Z5043 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u100 Z2288 100),Z6082,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3250 127),Z6884,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4448,Z7680,Z689⟩,⟨Z1478,(R Z5236 u20 20),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6240 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,Z6987,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R (R Z7212 u88 88) u116 116),(R u1 Z104 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4745 u72 72),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1765,(R (R Z5729 u103 103) u120 120),Z1765,Z1765⟩,⟨Z2866,Z6512,Z2866,Z2866⟩⟩,⟨⟨Z356,(R Z3992 u72 72),(R Z7398 u88 88),Z356⟩,⟨(R u22 Z1096 22),(R Z4896 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5972,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3124,Z6714,Z3124,Z3124⟩⟩,⟨⟨Z581,Z4184,(R Z7533 u88 88),Z581⟩,⟨Z1364,(R Z5068 u20 20),Z1364,Z1364⟩,⟨Z2345,(R Z6116 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3267 63),(R Z6907 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R Z4502 u120 120),(R Z7724 u116 116),Z710⟩,⟨(R u26 Z1501 26),(R (R Z5290 u20 20) u103 103),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6296 u88 88),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3572,Z7042,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7086 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z739 15),(R (R Z4634 u103 103) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1530,Z5452,Z1530,Z1530⟩,⟨Z2658,(R (R Z6363 u88 88) u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u100 Z176 100),Z3823,Z7239,(R u100 Z176 100)⟩,⟨Z969,(R (R Z4773 u20 20) u72 72),Z969,Z969⟩,⟨(R Z1893 u38 38),(R (R Z5833 u103 103) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2961 u122 122),(R (R Z6559 u98 98) u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u72 72),Z7432,(R u65 Z441 65)⟩,⟨Z1191,(R Z4932 u20 20),Z1191,Z1191⟩,⟨Z2219,Z6022,Z2219,Z2219⟩,⟨Z3191,Z6762,Z3191,Z3191⟩⟩,⟨⟨Z611,(R Z4246 u20 20),Z7574,Z611⟩,⟨Z1401,Z5142,Z1401,Z1401⟩,⟨(R u102 Z2394 102),(R Z6178 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3327,Z6941,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R Z7164 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4696 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1606,(R Z5506 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R Z6410 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R Z7290 u116 116),(R u65 Z225 65)⟩,⟨Z1049,(R Z4827 u72 72),Z1049,Z1049⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5866 u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z496,Z4098,(R Z7497 u88 88),Z496⟩,⟨(R Z1285 u90 90),Z5000,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6056,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3228 u122 122),Z6818,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4358 u120 120),(R Z7640 u116 116),(R u79 Z656 79)⟩,⟨(R Z1441 u90 90),Z5185,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2514 49),Z6214,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,Z6971,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7198,(R u65 Z64 65)⟩,⟨Z811,(R Z4724 u120 120),Z811,Z811⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5661,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),Z6476,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z3907 u20 20),Z7338,(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1084 22),(R Z4857 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u106 Z2113 106),(R Z5942 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u58 Z3087 58),(R Z6680 u116 116),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4144,(R Z7517 u88 88),(R u79 Z551 79)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5047 u112 112),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2303,(R Z6090 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3254 127),Z6889,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4458 u120 120),(R Z7689 u98 98),Z694⟩,⟨Z1482,(R Z5245 u20 20),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6250,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z6996 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7217 u98 98),(R u65 Z118 65)⟩,⟨Z917,(R Z4749 u72 72),Z917,Z917⟩,⟨(R Z1787 u36 36),(R Z5740 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2880 u40 40),(R Z6524 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z370,(R Z4004 u72 72),(R Z7402 u88 88),Z370⟩,⟨Z1142,(R (R Z4901 u72 72) u120 120),Z1142,Z1142⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u122 122),Z5980,(R (R u106 (R Z2188 u98 98) 106) u122 122),(R (R u106 (R Z2188 u98 98) 106) u122 122)⟩,⟨(R u63 Z3138 63),Z6720,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z588,(R Z4194 u20 20),(R Z7537 u88 88),Z588⟩,⟨Z1371,(R Z5094 u103 103),Z1371,Z1371⟩,⟨Z2352,(R Z6132 u98 98),Z2352,Z2352⟩,⟨(R u63 Z3271 63),Z6913,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,Z4510,(R Z7730 u116 116),Z714⟩,⟨(R u26 Z1506 26),(R (R Z5300 u20 20) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),Z6308,(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3579,(R Z7050 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7092 u88 88) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4644 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5461 u120 120),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6372 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3829,(R Z7245 u116 116),(R u100 Z183 100)⟩,⟨Z1010,(R (R (R Z4780 u20 20) u72 72) u112 112),Z1010,Z1010⟩,⟨(R u102 Z1906 102),(R Z5854 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z6564 u98 98),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u72 72),(R Z7441 u116 116),(R u65 Z450 65)⟩,⟨(R u22 Z1198 22),(R Z4936 u20 20),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2230,Z6031,Z2230,Z2230⟩,⟨Z3197,Z6781,Z3197,Z3197⟩⟩,⟨⟨Z615,(R Z4252 u20 20),(R Z7592 u98 98),Z615⟩,⟨(R u26 Z1410 26),Z5147,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6186,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,(R Z6947 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,Z7176,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),Z4702,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,(R Z5605 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2738 113),Z6430,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7307 u88 88),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R (R Z4835 u72 72) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1998 u40 40),(R (R Z5870 u112 112) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3057 127),Z6615,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4110 u120 120),(R (R Z7502 u88 88) u98 98),(R Z506 u90 90)⟩,⟨(R u26 Z1291 26),(R Z5009 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2271 106),(R Z6063 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3238 63),Z6831,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4363,Z7655,(R u79 Z660 79)⟩,⟨Z1445,(R Z5190 u120 120),Z1445,Z1445⟩,⟨(R u49 Z2518 49),Z6220,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z6977,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3741,(R Z7203 u88 88),(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z6486,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),(R Z3976 u72 72),Z7349,(R u15 Z309 15)⟩,⟨(R u22 Z1088 22),(R (R Z4881 u72 72) u103 103),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2121,Z5958,Z2121,Z2121⟩,⟨Z3107,(R Z6691 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z562,(R Z4160 u103 103),(R (R Z7522 u88 88) u98 98),Z562⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z5051 u112 112) u120 120),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2313,Z6096,Z2313,Z2313⟩,⟨(R u127 Z3258 127),(R Z6898 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,Z4466,(R Z7695 u98 98),Z702⟩,⟨Z1492,(R Z5256 u20 20),Z1492,Z1492⟩,⟨Z2541,Z6264,Z2541,Z2541⟩,⟨Z3536,(R Z7024 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7223,(R u65 Z129 65)⟩,⟨Z943,(R Z4755 u72 72),Z943,Z943⟩,⟨(R u100 Z1800 100),Z5745,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u58 (R u49 Z2917 49) 58),(R Z6534 u98 98),(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4008 u72 72),(R Z7409 u88 88),(R Z378 u40 40)⟩,⟨Z1168,Z4909,Z1168,Z1168⟩,⟨Z2193,(R Z5990 u98 98),Z2193,Z2193⟩,⟨(R u127 Z3153 127),Z6729,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z594,(R Z4210 u20 20),(R Z7555 u88 88),Z594⟩,⟨Z1382,Z5100,Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u42 42),Z6150,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3291 127),(R Z6918 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z718,Z4530,(R Z7846 u116 116),Z718⟩,⟨Z1510,(R Z5305 u20 20),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6316,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3594,Z7066,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7097 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5495 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6388 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3843,(R (R Z7254 u98 98) u116 116),(R u1 Z199 1)⟩,⟨(R Z1020 u116 116),(R Z4800 u72 72),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5858 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z462 26),Z4062,Z7481,(R u26 Z462 26)⟩,⟨(R u26 Z1236 26),(R Z4963 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2238,Z6038,Z2238,Z2238⟩,⟨Z3217,(R Z6794 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4328,Z7618,(R u15 Z621 15)⟩,⟨Z1427,(R Z5171 u103 103),Z1427,Z1427⟩,⟨Z2466,Z6191,Z2466,Z2466⟩,⟨Z3392,(R Z6953 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7189,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z4708,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1645,Z5645,Z1645,Z1645⟩,⟨(R u113 Z2745 113),Z6444,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3879,(R Z7311 u88 88),Z244⟩,⟨Z1075,(R (R Z4846 u72 72) u120 120),Z1075,Z1075⟩,⟨Z2083,Z5882,Z2083,Z2083⟩,⟨Z3068,Z6624,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),Z4118,(R Z7507 u88 88),(R u15 Z524 15)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R (R Z5032 u103 103) u112 112),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2278,Z6071,Z2278,Z2278⟩,⟨(R u63 Z3244 63),Z6837,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z680,Z4422,Z7673,Z680⟩,⟨Z1468,(R (R Z5214 u20 20) u103 103),Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z6227,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z6982 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R Z7207 u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5705 u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2826 63),(R Z6496 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3982 u20 20) u72 72),Z7368,(R u79 Z340 79)⟩,⟨(R u22 Z1092 22),(R Z4892 u72 72),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u106 Z2166 106),Z5963,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3120 u122 122),(R Z6702 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z574,(R Z4176 u112 112),(R (R Z7527 u88 88) u98 98),Z574⟩,⟨Z1355,(R Z5055 u120 120),Z1355,Z1355⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨(R u127 Z3263 127),(R Z6903 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z4482 u103 103),Z7706,Z706⟩,⟨Z1496,(R Z5267 u20 20),Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R Z6284 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3543,Z7038,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z146,Z3795,(R Z7228 u98 98),Z146⟩,⟨Z951,(R Z4763 u72 72),Z951,Z951⟩,⟨(R u100 Z1853 100),(R Z5750 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2927 49),(R Z6539 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4028 u72 72),Z7417,(R u1 Z415 1)⟩,⟨(R Z1177 u88 88),(R Z4917 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨(R u127 Z3164 127),Z6737,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z602,(R Z4232 u20 20),(R (R Z7561 u88 88) u116 116),Z602⟩,⟨Z1390,(R Z5124 u120 120),Z1390,Z1390⟩,⟨(R u106 Z2380 106),Z6156,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3317,Z6927,Z3317,Z3317⟩⟩,⟨⟨Z722,(R Z4540 u112 112),Z722,Z722⟩,⟨(R u22 Z1514 22),(R (R Z5309 u20 20) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2610 49),Z6344,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,Z7071,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7083 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4550,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1519 26),(R Z5440 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2636 113),(R Z6358 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3810,(R Z7235 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨Z965,(R (R Z4769 u20 20) u72 72),Z965,Z965⟩,⟨Z1886,(R (R Z5828 u103 103) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2955 113),(R Z6555 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4038 u72 72) u120 120),Z7428,(R u65 Z434 65)⟩,⟨(R u22 Z1185 22),(R Z4926 u20 20),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2212,(R Z6018 u116 116),Z2212,Z2212⟩,⟨Z3185,Z6751,Z3185,Z3185⟩⟩,⟨⟨Z607,(R (R Z4242 u20 20) u120 120),Z7569,Z607⟩,⟨(R u26 Z1397 26),Z5136,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6170,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3324,(R Z6936 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,Z7116,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4686,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5503 u112 112) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2718 49),(R Z6396 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3856,Z7281,(R u1 Z211 1)⟩,⟨(R u22 Z1026 22),(R (R Z4810 u72 72) u120 120),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5863 u112 112) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6592 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z486,Z4078,(R Z7492 u88 88),Z486⟩,⟨Z1280,(R Z4988 u120 120),Z1280,Z1280⟩,⟨Z2249,(R Z6048 u88 88),Z2249,Z2249⟩,⟨(R Z3225 u122 122),(R Z6802 u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4350,Z7634,(R u79 Z646 79)⟩,⟨Z1438,Z5182,Z1438,Z1438⟩,⟨(R Z2479 u40 40),Z6200,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3417,Z6959,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,Z7194,(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R Z4718 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),Z5652,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u22 Z2762 22),Z6460,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z269 u38 38),Z3884,Z7320,(R Z269 u38 38)⟩,⟨(R u22 Z1081 22),(R Z4854 u72 72),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2108 u42 42),Z5918,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u58 Z3083 58),Z6675,(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨(R u79 Z544 79),Z4138,(R Z7513 u88 88),(R u79 Z544 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5044 u120 120),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨(R u127 Z3251 127),Z6885,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4452,Z7683,Z690⟩,⟨Z1479,(R Z5241 u20 20),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6242,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z6988,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7213 u88 88),(R u65 Z115 65)⟩,⟨(R Z913 u86 86),(R Z4746 u72 72),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1782,(R Z5730 u103 103),Z1782,Z1782⟩,⟨Z2870,Z6514,Z2870,Z2870⟩⟩,⟨⟨Z359,(R Z3998 u72 72),(R Z7399 u88 88),Z359⟩,⟨Z1129,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1129,Z1129⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5974 u88 88),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u63 Z3126 63),Z6716,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z583,Z4185,(R Z7534 u88 88),Z583⟩,⟨Z1366,(R (R Z5069 u20 20) u112 112),Z1366,Z1366⟩,⟨Z2347,Z6118,Z2347,Z2347⟩,⟨(R u63 Z3268 63),Z6908,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,(R Z4504 u120 120),Z7725,Z711⟩,⟨(R u22 Z1502 22),(R (R Z5291 u20 20) u103 103),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6298,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3574,(R Z7043 u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7089 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R (R Z4636 u103 103) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1536,Z5453,Z1536,Z1536⟩,⟨(R Z2668 u36 36),(R (R Z6364 u88 88) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z177 100),Z3826,Z7240,(R u100 Z177 100)⟩,⟨Z998,(R (R (R Z4776 u20 20) u72 72) u103 103),Z998,Z998⟩,⟨(R Z1894 u38 38),(R (R Z5835 u103 103) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u58 Z2966 58),(R (R Z6560 u98 98) u116 116),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4043 u72 72),(R Z7434 u98 98),(R u65 Z446 65)⟩,⟨Z1192,(R (R Z4933 u20 20) u112 112),Z1192,Z1192⟩,⟨Z2224,Z6023,Z2224,Z2224⟩,⟨(R u58 Z3194 58),Z6768,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z612,(R Z4248 u20 20),Z7576,Z612⟩,⟨Z1404,(R Z5144 u112 112),Z1404,Z1404⟩,⟨Z2401,(R Z6180 u88 88),Z2401,Z2401⟩,⟨Z3328,(R Z6943 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7170 u116 116),(R u65 Z32 65)⟩,⟨Z758,(R Z4698 u120 120),Z758,Z758⟩,⟨Z1617,(R Z5507 u120 120),Z1617,Z1617⟩,⟨(R u113 Z2731 113),(R Z6412 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7293 u88 88),(R u65 Z226 65)⟩,⟨Z1063,(R (R Z4830 u72 72) u103 103),Z1063,Z1063⟩,⟨Z1989,(R Z5867 u120 120),Z1989,Z1989⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4100,(R (R Z7498 u88 88) u116 116),(R u106 Z498 106)⟩,⟨(R Z1286 u90 90),Z5006,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6057,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3229 u122 122),Z6824,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4360 u120 120),Z7641,(R u79 Z657 79)⟩,⟨(R Z1442 u90 90),(R (R Z5187 u112 112) u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2515 49),Z6215,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3436,(R Z6972 u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R Z7199 u116 116),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4726 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5662,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2787 102),Z6480,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3930,Z7341,Z300⟩,⟨(R u22 Z1085 22),(R Z4858 u72 72),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2115 106),Z5946,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3088,Z6682,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z555 79),Z4146,(R Z7518 u88 88),(R u79 Z555 79)⟩,⟨(R u26 Z1305 26),(R Z5048 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2304,(R Z6092 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3255 127),Z6890,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R Z4460 u120 120),(R Z7691 u98 98),Z695⟩,⟨Z1483,(R Z5247 u20 20),Z1483,Z1483⟩,⟨(R u113 Z2536 113),Z6252,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R (R Z6998 u98 98) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7218,(R u65 Z126 65)⟩,⟨(R Z939 u20 20),(R Z4750 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1788 u36 36),Z5741,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2883 u40 40),Z6526,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4005 u72 72),(R Z7406 u88 88),(R Z375 u40 40)⟩,⟨Z1153,(R (R Z4902 u72 72) u120 120),Z1153,Z1153⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6726,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z590,(R Z4204 u20 20),(R (R Z7543 u88 88) u116 116),Z590⟩,⟨Z1375,Z5096,Z1375,Z1375⟩,⟨Z2358,Z6136,Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z6914 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,Z4512,(R Z7761 u98 98),Z715⟩,⟨(R u26 Z1507 26),(R Z5301 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2594,(R Z6310 u98 98),Z2594,Z2594⟩,⟨Z3589,Z7051,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7093 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4646 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),Z5462,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6380 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3830,Z7246,(R u100 Z187 100)⟩,⟨(R Z1017 u88 88),(R (R (R Z4781 u20 20) u72 72) u120 120),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z1923 u103 103),Z5855,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u58 (R u26 Z2980 26) 58),Z6571,(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R u65 Z452 65),Z4050,Z7442,(R u65 Z452 65)⟩,⟨Z1202,Z4955,Z1202,Z1202⟩,⟨Z2235,Z6032,Z2235,Z2235⟩,⟨Z3201,Z6782,Z3201,Z3201⟩⟩,⟨⟨Z616,Z4318,(R Z7595 u98 98),Z616⟩,⟨Z1413,(R Z5166 u103 103),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6188,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,(R Z6948 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,Z7177,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4703,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1630,Z5606,Z1630,Z1630⟩,⟨(R u113 Z2739 113),Z6432,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R Z7308 u88 88),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R Z4836 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1999 u40 40),(R Z5871 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3061 127),Z6616,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R Z4112 u120 120),(R Z7503 u88 88),Z512⟩,⟨(R u58 (R u26 Z1292 26) 58),Z5010,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u106 Z2272 106),(R Z6064 u98 98),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u63 Z3239 63),Z6834,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4364,Z7658,Z669⟩,⟨(R Z1446 u90 90),(R Z5191 u120 120),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2520 49),(R Z6222 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3452,Z6978,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3742,(R Z7204 u88 88),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4733 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5702 u112 112) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z6487,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3978 u72 72),(R Z7350 u116 116),(R u15 Z315 15)⟩,⟨(R u22 Z1089 22),(R (R Z4882 u72 72) u103 103),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2122,Z5959,Z2122,Z2122⟩,⟨Z3116,(R Z6692 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z565,Z4168,(R (R Z7523 u88 88) u98 98),Z565⟩,⟨(R u26 Z1309 26),(R Z5052 u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2314,Z6102,Z2314,Z2314⟩,⟨(R u127 Z3259 127),Z6899,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z703,Z4468,Z7697,Z703⟩,⟨Z1493,(R Z5263 u20 20),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3538,(R Z7028 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7224 u116 116),(R u65 Z130 65)⟩,⟨Z948,(R Z4757 u72 72),Z948,Z948⟩,⟨(R Z1817 u103 103),(R (R Z5747 u112 112) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6535 u98 98),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4018 u72 72) u103 103),Z7411,(R Z379 u40 40)⟩,⟨Z1171,Z4910,Z1171,Z1171⟩,⟨Z2197,(R Z5991 u98 98),Z2197,Z2197⟩,⟨(R u127 Z3154 127),Z6731,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z595,(R Z4212 u20 20),(R Z7557 u88 88),Z595⟩,⟨Z1387,Z5115,Z1387,Z1387⟩,⟨(R (R Z2373 u38 38) u42 42),Z6151,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3294 127),Z6920,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,Z4532,Z719,Z719⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5306 u20 20),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u49 Z2598 49),Z6330,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R Z7068 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7098,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R Z4680 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5496 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7255 u98 98),(R u1 Z200 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4801 u72 72),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1958 102),(R Z5859 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3023 63),Z6587,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4064,(R Z7486 u116 116),(R u26 Z471 26)⟩,⟨(R u26 Z1238 26),Z4964,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2240,Z6040,Z2240,Z2240⟩,⟨Z3218,(R Z6795 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),(R Z4338 u103 103),Z7623,(R u15 Z622 15)⟩,⟨Z1428,Z5178,Z1428,Z1428⟩,⟨Z2470,Z6192,Z2470,Z2470⟩,⟨Z3393,(R Z6954 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7190,(R u1 Z41 1)⟩,⟨(R u15 Z766 15),(R (R Z4710 u112 112) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1648,(R (R Z5647 u112 112) u120 120),Z1648,Z1648⟩,⟨Z2750,Z6452,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3880,(R Z7315 u88 88),Z247⟩,⟨(R u22 Z1077 22),(R Z4847 u72 72),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2095,Z5886,Z2095,Z2095⟩,⟨Z3071,Z6654,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),Z4120,(R Z7508 u88 88),(R u15 Z525 15)⟩,⟨(R u26 Z1296 26),(R (R Z5033 u103 103) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6072,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R u63 Z3247 63),Z6854,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,Z4426,Z7676,Z682⟩,⟨Z1469,(R Z5217 u20 20),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z6228,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6983,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7209 u88 88),(R u1 Z92 1)⟩,⟨Z864,(R Z4739 u72 72),Z864,Z864⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5706 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),Z6497,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3983 u20 20) u72 72),Z7390,(R u79 Z343 79)⟩,⟨(R u22 Z1093 22),(R Z4893 u72 72),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2169 106),Z5964,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6703 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z576,(R Z4178 u120 120),(R (R (R Z7528 u88 88) u98 98) u116 116),Z576⟩,⟨Z1356,Z5056,Z1356,Z1356⟩,⟨Z2342,Z6110,Z2342,Z2342⟩,⟨Z3264,Z6904,Z3264,Z3264⟩⟩,⟨⟨Z707,Z4492,Z7710,Z707⟩,⟨Z1497,(R (R Z5287 u20 20) u103 103),Z1497,Z1497⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6286,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3551,(R Z7039 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z152,Z3797,Z7229,Z152⟩,⟨Z952,(R (R Z4764 u72 72) u112 112),Z952,Z952⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5751 u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2930 49),(R Z6540 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4030 u72 72),Z7419,(R u1 Z421 1)⟩,⟨(R Z1179 u88 88),(R Z4918 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2204,Z6000,Z2204,Z2204⟩,⟨(R u127 Z3166 127),Z6744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,(R Z4234 u20 20),(R Z7562 u88 88),Z603⟩,⟨Z1392,Z5125,Z1392,Z1392⟩,⟨(R u106 Z2381 106),(R Z6160 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3318,Z6930,Z3318,Z3318⟩⟩,⟨⟨Z723,(R Z4542 u120 120),Z723,Z723⟩,⟨(R u22 Z1515 22),(R (R Z5310 u20 20) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2632 113),(R Z6350 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,(R Z7072 u98 98),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7084 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4552,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1520 22),Z5441,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2645 u116 116),(R Z6360 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3813,Z7236,(R (R Z167 u20 20) u36 36)⟩,⟨Z966,(R (R Z4771 u20 20) u72 72),Z966,Z966⟩,⟨Z1891,(R Z5830 u103 103),Z1891,Z1891⟩,⟨(R u113 Z2956 113),(R Z6556 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4040 u72 72) u120 120),Z7429,(R u65 Z437 65)⟩,⟨(R u22 Z1186 22),(R (R Z4929 u20 20) u103 103),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2214,(R Z6019 u116 116),Z2214,Z2214⟩,⟨(R u58 Z3188 58),Z6752,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z608,(R (R Z4243 u20 20) u120 120),Z7572,Z608⟩,⟨(R u26 Z1398 26),Z5137,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6172,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3325,Z6937,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z7126,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5504 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z6404,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,Z7285,(R u1 Z213 1)⟩,⟨(R u22 Z1027 22),(R Z4811 u72 72),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5864 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3042,Z6594,Z3042,Z3042⟩⟩,⟨⟨(R u106 Z489 106),Z4080,(R Z7493 u88 88),(R u106 Z489 106)⟩,⟨(R Z1282 u90 90),Z4989,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2252,Z6052,Z2252,Z2252⟩,⟨(R Z3226 u122 122),(R (R Z6803 u88 88) u116 116),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4354 u112 112),Z7638,(R u79 Z647 79)⟩,⟨Z1439,(R Z5183 u112 112),Z1439,Z1439⟩,⟨(R u49 Z2509 49),Z6204,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R Z6961 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,Z7196,(R u65 Z62 65)⟩,⟨(R u79 Z790 79),(R Z4720 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1657 u88 88),Z5657,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u22 Z2766 22),Z6464,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u102 Z282 102),Z3885,Z7327,(R u102 Z282 102)⟩,⟨(R u22 Z1082 22),(R (R Z4855 u72 72) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2110 106),Z5922,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u58 Z3085 58),Z6676,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z545 79),Z4140,(R Z7514 u88 88),(R u79 Z545 79)⟩,⟨(R u26 Z1302 26),Z5045,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,Z6087,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z6886,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R Z4454 u112 112),(R Z7685 u116 116),Z691⟩,⟨Z1480,(R (R Z5243 u20 20) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R Z6989 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7215,(R u65 Z116 65)⟩,⟨(R Z914 u90 90),(R (R Z4747 u72 72) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1783,Z5738,Z1783,Z1783⟩,⟨Z2872,Z6516,Z2872,Z2872⟩⟩,⟨⟨Z364,(R Z4000 u72 72),(R Z7400 u88 88),Z364⟩,⟨Z1130,(R (R Z4899 u72 72) u112 112),Z1130,Z1130⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5976 u88 88),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u63 Z3127 63),(R Z6717 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z585,Z4186,(R Z7535 u88 88),Z585⟩,⟨Z1369,(R (R Z5070 u20 20) u120 120),Z1369,Z1369⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z6911,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4506,(R Z7727 u116 116),Z712⟩,⟨Z1503,(R Z5298 u20 20),Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6302,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7044,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R Z7090 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z742 79),(R (R Z4638 u103 103) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1542,Z5458,Z1542,Z1542⟩,⟨(R Z2669 u20 20),(R Z6366 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z181,Z3827,Z7243,Z181⟩,⟨Z999,(R (R Z4778 u20 20) u72 72),Z999,Z999⟩,⟨(R Z1896 u38 38),(R Z5837 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u58 (R u26 Z2969 26) 58),(R Z6562 u98 98),(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),Z7439,(R u65 Z447 65)⟩,⟨(R u22 Z1196 22),(R (R Z4934 u20 20) u120 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2225,Z6024,Z2225,Z2225⟩,⟨(R u58 Z3195 58),Z6777,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z613,(R Z4249 u20 20),Z7584,Z613⟩,⟨(R u26 Z1406 26),(R Z5145 u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6182,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,Z6944,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7173,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R Z4700 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1627,Z5508,Z1627,Z1627⟩,⟨(R u113 Z2732 113),Z6416,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7296,(R u65 Z227 65)⟩,⟨Z1064,(R Z4832 u72 72),Z1064,Z1064⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u127 Z3051 127),Z6610,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4104,(R Z7499 u88 88),(R u106 Z500 106)⟩,⟨Z1287,Z5007,Z1287,Z1287⟩,⟨(R (R Z2266 u36 36) u42 42),Z6060,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3235 63),Z6827,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4361,(R Z7647 u98 98),(R u79 Z658 79)⟩,⟨(R Z1443 u90 90),(R Z5188 u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2516 49),Z6216,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,Z6973,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7200,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2796 102),(R Z6482 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3958 u112 112),(R Z7343 u98 98),(R u15 Z302 15)⟩,⟨(R u22 Z1086 22),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2116 106),Z5954,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3091,Z6683,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),Z4148,(R (R Z7519 u88 88) u116 116),(R u79 Z556 79)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z5049,(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2305,Z6094,Z2305,Z2305⟩,⟨(R u127 Z3256 127),(R Z6891 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,Z4462,(R Z7693 u98 98),Z696⟩,⟨Z1490,(R (R Z5254 u20 20) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6256 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R Z6999 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7221,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R (R Z4751 u20 20) u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2884 u40 40),Z6527,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4006 u72 72),(R Z7407 u88 88),(R Z376 u40 40)⟩,⟨Z1154,(R Z4903 u72 72),Z1154,Z1154⟩,⟨Z2191,Z5984,Z2191,Z2191⟩,⟨(R u127 Z3151 127),Z6727,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z591,(R Z4206 u20 20),(R Z7544 u88 88),Z591⟩,⟨Z1376,(R Z5098 u112 112),Z1376,Z1376⟩,⟨Z2364,Z6140,Z2364,Z2364⟩,⟨(R u63 Z3273 63),Z6915,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,(R Z4522 u103 103),(R Z7764 u98 98),Z716⟩,⟨(R u22 Z1508 22),(R Z5302 u20 20),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2595 49),(R Z6312 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,(R Z7054 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7095,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4647 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5463,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6384 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R Z188 u72 72),Z3831,(R Z7248 u98 98),(R Z188 u72 72)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4782 u20 20) u72 72),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5856,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6572,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨Z455,Z4052,(R Z7445 u98 98),Z455⟩,⟨(R Z1207 u20 20),Z4960,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨Z3212,Z6791,Z3212,Z3212⟩⟩,⟨⟨Z617,Z4322,Z7600,Z617⟩,⟨Z1425,(R (R Z5168 u103 103) u112 112),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6189,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3373,(R (R Z6949 u88 88) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,Z7186,(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z4704,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1631,Z5607,Z1631,Z1631⟩,⟨(R u113 Z2743 113),Z6436,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,(R Z7309 u88 88),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z4837 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5872 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3062 127),(R Z6619 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4114,(R Z7504 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1293 26),Z5011,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u100 Z2276 100),Z6066,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3240 63),Z6835,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z671,Z4366,Z7662,Z671⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6224 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z6979 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R (R Z7205 u88 88) u98 98),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4734 u20 20) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5703 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6488,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3980 u72 72),Z7351,(R u15 Z318 15)⟩,⟨(R u22 Z1090 22),(R (R Z4890 u72 72) u112 112),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2135,Z5960,Z2135,Z2135⟩,⟨(R (R Z3118 u116 116) u122 122),Z6695,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z567,Z4172,(R (R Z7525 u88 88) u98 98),Z567⟩,⟨Z1341,(R Z5053 u112 112),Z1341,Z1341⟩,⟨Z2318,Z6104,Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z6901,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,Z4470,Z7699,Z704⟩,⟨Z1494,(R (R Z5265 u20 20) u120 120),Z1494,Z1494⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6276,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3540,Z7029,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7225,Z139⟩,⟨Z949,(R (R Z4760 u72 72) u103 103),Z949,Z949⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5748 u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6536 u98 98),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z406,(R (R Z4020 u72 72) u103 103),Z7412,Z406⟩,⟨Z1174,Z4915,Z1174,Z1174⟩,⟨Z2198,(R Z5992 u98 98),Z2198,Z2198⟩,⟨(R u127 Z3162 127),(R Z6734 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z599,(R (R Z4222 u20 20) u103 103),(R (R Z7558 u88 88) u116 116),Z599⟩,⟨Z1388,(R Z5119 u103 103),Z1388,Z1388⟩,⟨(R (R Z2374 u38 38) u42 42),Z6152,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3297 127),Z6921,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,Z4536,Z720,Z720⟩,⟨(R u26 Z1512 26),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2608 49),(R Z6338 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3596,Z7069,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7104 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R Z4682 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5497,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),(R (R Z6392 u88 88) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,Z7257,(R u1 Z201 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4802 u72 72),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u102 Z1959 102),(R Z5860 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3024 63),Z6588,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4070,(R Z7489 u88 88),(R u26 Z473 26)⟩,⟨(R u26 Z1242 26),Z4965,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨Z3219,(R (R Z6796 u88 88) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z630 15),(R Z4340 u103 103),(R Z7624 u116 116),(R u15 Z630 15)⟩,⟨Z1429,(R Z5179 u112 112),Z1429,Z1429⟩,⟨(R Z2475 u40 40),(R Z6194 u98 98),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3395,(R Z6955 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7191,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R (R Z4712 u112 112) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1653 u88 88),(R Z5648 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2753,(R Z6454 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u22 Z250 22),Z3881,(R Z7316 u88 88),(R u22 Z250 22)⟩,⟨(R u22 Z1078 22),(R Z4848 u72 72),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2096,Z5890,Z2096,Z2096⟩,⟨(R u58 Z3073 58),Z6660,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4124 u20 20),(R (R Z7509 u88 88) u116 116),(R u15 Z531 15)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z5034 u103 103),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u106 (R u100 Z2283 100) 106),Z6079,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨(R u127 Z3248 127),Z6876,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z686,Z4428,Z7678,Z686⟩,⟨Z1470,(R (R Z5219 u20 20) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6236,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,Z6984,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7210 u88 88),(R u1 Z101 1)⟩,⟨Z906,(R Z4740 u72 72),Z906,Z906⟩,⟨(R (R Z1736 u36 36) u42 42),Z5707,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2850 127),Z6500,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3984 u20 20) u72 72),Z7393,(R (R Z349 u72 72) u103 103)⟩,⟨(R u22 Z1094 22),(R (R Z4894 u72 72) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2175 106),Z5968,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3122 u116 116),(R Z6704 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z579,(R Z4180 u120 120),(R (R Z7529 u88 88) u98 98),Z579⟩,⟨Z1357,(R (R Z5065 u20 20) u103 103),Z1357,Z1357⟩,⟨Z2343,Z6112,Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z6905,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R Z4498 u112 112),Z7721,Z708⟩,⟨Z1499,(R (R (R Z5288 u20 20) u103 103) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6288,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3564,Z7040,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,Z7232,(R Z163 u36 36)⟩,⟨Z960,(R (R Z4765 u72 72) u120 120),Z960,Z960⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),Z5752,(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u49 Z2932 49),(R Z6548 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4032 u72 72),Z7423,(R u1 Z423 1)⟩,⟨(R Z1180 u88 88),Z4919,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2205,Z6008,Z2205,Z2205⟩,⟨Z3175,Z6746,Z3175,Z3175⟩⟩,⟨⟨Z604,(R Z4236 u20 20),(R (R Z7564 u88 88) u116 116),Z604⟩,⟨Z1393,Z5126,Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z6162,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3319,(R Z6932 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),(R Z4544 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1516,(R (R Z5311 u20 20) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2633 113),(R Z6352 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,(R Z7079 u116 116),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39140 ok39140)
