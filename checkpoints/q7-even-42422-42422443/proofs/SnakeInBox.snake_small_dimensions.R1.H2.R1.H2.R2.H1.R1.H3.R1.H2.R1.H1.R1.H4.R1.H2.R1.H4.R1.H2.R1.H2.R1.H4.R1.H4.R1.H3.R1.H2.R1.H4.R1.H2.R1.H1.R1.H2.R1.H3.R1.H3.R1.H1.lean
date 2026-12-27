import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s31338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214597963792) (lf 7748524331441874059332) (lf 57349)) (node (lf 1315106069726691332) (lf 9297861658262689251352) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 14832787605) (lf 123158724706376) (lf 14832787605) (lf 14832787605)) (node (lf 2039929) (lf 6567707497755597504520) (lf 2039929) (lf 2039929))) (node (node (lf 79791760605869320014209030) (lf 102265520603176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32439284424723) (lf 1080949679992406044) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353243) (lf 129751499661320) (lf 16980353243) (lf 16980353243)) (node (lf 137455464202462) (lf 9002758782482003574796) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 3422724115) (lf 1135014320561684532) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 95662612267048) (lf 12550758555) (lf 12550758555)) (node (lf 16577781959) (lf 129753512927270) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 81369766494228) (lf 3408175) (lf 3408175))) (node (node (lf 10268885140) (lf 900803493189845008) (lf 10268885140) (lf 10268885140)) (node (lf 128106595147973) (lf 109956263641132) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657395039200723048) (lf 1004413780866187334) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391835) (lf 1062958375119667242) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 138549404860432) (lf 1099008064604766276) (lf 1335435)) (node (lf 3825541159) (lf 900803493190008856) (lf 3825541159) (lf 3825541159)) (node (lf 65426915254355) (lf 123159664312396) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 7305676339897124077576) (lf 2056315) (lf 2056315))) (node (node (lf 5033517067) (lf 95668450738220) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 783712102170083356) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101313244) (lf 909804096918732812) (lf 15101313244) (lf 15101313244)) (node (lf 3211529) (lf 129751767777292) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465157) (lf 109962102145096) (lf 29139004465157) (lf 29139004465157)) (node (lf 565315) (lf 1135007169977434152) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 1044957720505810986) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 9003001981259928535060) (lf 3391803) (lf 3391803))) (node (node (lf 14698373275) (lf 2953117712) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233316286277107722) (lf 1117005965339246636) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 1004423676739420234) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 1098976173398360114) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9463472261) (lf 123156242300952) (lf 1044956066809086040) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 8043681219631762702360) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 66526426882073) (lf 1080987070501879898) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227619420) (lf 1044909887320424456) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 42334217805837) (lf 15033983020) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 8855337961075482624028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 1004396185324437524) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 909804096448970764) (lf 3375385) (lf 3375385))) (node (node (lf 10537312389) (lf 138549404860492) (lf 10537312389) (lf 10537312389)) (node (lf 15369543813) (lf 123159127375912) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 107758515421240) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 129753512607782) (lf 3293511) (lf 3293511))) (node (node (lf 10537312397) (lf 136347495268368) (lf 10537312397) (lf 10537312397)) (node (lf 12322920488879339945998) (lf 9150422829054728552500) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681444) (lf 1099000918718709842) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3252619) (lf 1062977067354488882) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 900827138327379996) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 1008926173499703320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407790235) (lf 122604673761288) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054703836) (lf 9003001974662858768392) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222795) (lf 963865988708352046) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 1135030261869674524) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241477) (lf 1004423673115541524) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 9002758786880050085908) (lf 3490079) (lf 3490079))) (node (node (lf 14429642887) (lf 123159933640794) (lf 14429642887) (lf 14429642887)) (node (lf 8486430125394151096454) (lf 123156979630124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 7748434245155675324458) (lf 3162451) (lf 3162451))) (node (node (lf 1237135) (lf 136347495530512) (lf 1237135) (lf 1237135)) (node (lf 131956429406408) (lf 8855364995867386429492) (lf 131956429406408) (lf 131956429406408)) (node (lf 9298276040563618513076) (lf 129757942186079) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3408255) (lf 990902974870536248) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 10939367440) (lf 9002902928456405270596) (lf 155659)) (node (lf 30239724216359) (lf 837753097467265048) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443482309) (lf 8043708267617806041160) (lf 16443482309) (lf 16443482309)) (node (lf 66528306077753) (lf 7453151213295266594824) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83572078723204) (lf 13086851112) (lf 83572078723204) (lf 83572078723204)) (node (lf 11289920815357093109778) (lf 810733698323677212) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 15101304989) (lf 1099000913752653832) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 7305712370893166362636) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 123157517459510) (lf 10134659219) (lf 10134659219)) (node (lf 1532085) (lf 900818886352863272) (lf 1532085) (lf 1532085)) (node (lf 1908841) (lf 1004400584847409194) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 7305793440084505690132) (lf 3162419) (lf 3162419))) (node (node (lf 3959660571) (lf 123155503054864) (lf 3959660571) (lf 3959660571)) (node (lf 128106595147913) (lf 123158724673580) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395039200723048) (lf 122608834773062) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539291) (lf 129753781305386) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 89620398571544) (lf 1044943972181147718) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1080947480969183256) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426780905495) (lf 1117012562409111628) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 9002776794681489833992) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624254603) (lf 102265520603180) (lf 13624254603) (lf 13624254603)) (node (lf 3825639445) (lf 8043591149838238384156) (lf 3825639445) (lf 3825639445)) (node (lf 942183) (lf 122604942458892) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 7748515293456293724172) (lf 3244301) (lf 3244301))) (node (node (lf 10182836929063844724740) (lf 123158725419080) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1614019) (lf 927851479636181032) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063176) (lf 882803389875388466) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 765703199876530214) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 113254932480016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212802) (lf 123159932780588) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 129757339009098) (lf 7718199347) (lf 7718199347)) (node (lf 3375473) (lf 8560172053591711318066) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221601413) (lf 1135014318682636312) (lf 134156257230936) (lf 13221601413)) (node (lf 102816082649227) (lf 9298059816646293913624) (lf 102816082649227) (lf 102816082649227)) (node (lf 1549304248486510616) (lf 122605479125012) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1711436586065756252) (lf 1062957273326321672) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 85771370446980) (lf 136352529055788) (lf 85771370446980) (lf 85771370446980)) (node (lf 135801968418983) (lf 981870486714155036) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 122605479067668) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 990868890010189836) (lf 3522841) (lf 3522841))) (node (node (lf 1677910023) (lf 123159128334414) (lf 1677910023) (lf 1677910023)) (node (lf 47833655336967) (lf 1117010363385823272) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250187) (lf 111057050353720) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 891803991590617126) (lf 3195211) (lf 3195211))) (node (node (lf 990878240020267148) (lf 1080962874132037648) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893197967) (lf 1008916279773954100) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250566708) (lf 127558314950744) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3506553) (lf 909834881834975288) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208417415) (lf 963877533110681628) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 1117015863091724312) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056831) (lf 6567707499954620760076) (lf 1056831) (lf 1056831))) (node (node (lf 13892968591) (lf 123158389964846) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 100059182366760) (lf 66524279021593) (lf 66524279021593)) (node (lf 1099008067021611204) (lf 129757338566676) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 7748398204264028389396) (lf 3260709) (lf 3260709))) (node (node (lf 31337759301641) (lf 1135026965952036954) (lf 31337759301641) (lf 31337759301641)) (node (lf 48933166964805) (lf 927840484519739436) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 891806189405798442) (lf 3293523) (lf 3293523))) (node (node (lf 2214830105) (lf 123159664312336) (lf 2214830105) (lf 2214830105)) (node (lf 12470512453668972421186) (lf 8855419039062914973748) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 134156257230943) (lf 8121147447) (lf 8121147447)) (node (lf 15033720899) (lf 129756465610808) (lf 15033720899) (lf 15033720899))))) (node (node (node (node (lf 1204357) (lf 117660831105040) (lf 1062964973934362692) (lf 1204357)) (node (lf 10847144907794660253702) (lf 981868287690604568) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 134155184259268) (lf 8855419050058031251528) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445950812216) (lf 9002677715489687502856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 109961364447366) (lf 15033720872) (lf 109961364447366) (lf 109961364447366)) (node (lf 133603213598867) (lf 85767007600668) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 765688908842614796) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 9002812825677532119052) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 1482909) (lf 1080962874132037672) (lf 1482909) (lf 1482909)) (node (lf 66527500509225) (lf 891806191083634730) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 9002893894868871446548) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957988797898440714) (lf 85764591550480) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15638012041) (lf 113254932774956) (lf 15638012041) (lf 15638012041)) (node (lf 16175194349) (lf 129755660410950) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 882803388063350834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73733) (lf 878300893584719896) (lf 1099008064738984006) (lf 73733)) (node (lf 7046766601) (lf 7379508360984463310872) (lf 7046766601) (lf 7046766601)) (node (lf 135804116066455) (lf 8043744299713359953998) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 801715506368626696) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624369291) (lf 13086851116) (lf 13624369291) (lf 13624369291)) (node (lf 11363716797751741530132) (lf 9297969746852769595420) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1892581) (lf 1044957718492545036) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 1062957273594757132) (lf 3440913) (lf 3440913))) (node (node (lf 99516071190675) (lf 113260637044812) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 1135017065582231592) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465800) (lf 97862910935090) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227973) (lf 7748434242956652068902) (lf 3227973) (lf 3227973))) (node (node (lf 10478164982626875817996) (lf 136347495235600) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 1117024657037197356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 122609640079442) (lf 16443662515) (lf 16443662515)) (node (lf 3482023) (lf 7748524321546269409330) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 107212853051420) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 1080947480969445400) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278219) (lf 666607518017028104) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 9002902895471056437256) (lf 16980599029) (lf 16980599029))) (node (node (lf 10470137988) (lf 878300895061114926) (lf 10470137988) (lf 10470137988)) (node (lf 135252212596886) (lf 1134992876326453276) (lf 135252212596886) (lf 135252212596886)) (node (lf 7852597349) (lf 1004411578487455764) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 1062970467734487052) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 1135020368882270286) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 1135026961187029032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 14965997624) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 990883183661350950) (lf 3391821) (lf 3391821))) (node (node (lf 221207) (lf 109956263641104) (lf 221207) (lf 221207)) (node (lf 15101190345) (lf 963869282075770932) (lf 15101190345) (lf 15101190345)) (node (lf 16980549875) (lf 134148203995224) (lf 16980549875) (lf 16980549875)) (node (lf 3391869) (lf 1044942872669356088) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13745036271623) (lf 1080953531236483100) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071952929991475342) (lf 9298275989428408090648) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133398229021) (lf 1004418174752014344) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 7748299120674179547148) (lf 909407) (lf 909407))) (node (node (lf 10035172900632860393480) (lf 837768497676632116) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 113254932512808) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 122606687027238) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 7231925398996240449556) (lf 3211559) (lf 3211559))) (node (node (lf 31338296188937) (lf 138553498820732) (lf 31338296188937) (lf 31338296188937)) (node (lf 48933166964745) (lf 1116991671687872556) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 1004423676336767044) (lf 16175194287) (lf 16175194287)) (node (lf 3490135) (lf 990885382684344362) (lf 3490135) (lf 3490135))) (node (node (lf 1400995) (lf 702645107438092312) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 1135030263480287284) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 630578718380752904) (lf 16712130775) (lf 16712130775)) (node (lf 107212852920336) (lf 134148203937848) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 1204359) (lf 15033982992) (lf 129755526135876) (lf 1204359)) (node (lf 1035927981531652258) (lf 1134990677302902808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1098999269451923604) (lf 963883575726948428) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905708437736) (lf 1062940780651659272) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2885787659) (lf 131954482479144) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 123155771654172) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 882782499154460684) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 945832893065134092) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 1080966176089964602) (lf 14161436819) (lf 14161436819)) (node (lf 516155) (lf 100060658843688) (lf 516155) (lf 516155)) (node (lf 108807751456828358694338600) (lf 93464864423978) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506487) (lf 1062960572666560532) (lf 3506487) (lf 3506487))) (node (node (lf 12550627475) (lf 85767007469584) (lf 12550627475) (lf 12550627475)) (node (lf 58829174317131) (lf 136347495530540) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177961) (lf 1004418179181199434) (lf 16175177961) (lf 16175177961)) (node (lf 3260771) (lf 97862440910898) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630618117) (lf 927848735823216664) (lf 129755928789066) (lf 4630618117)) (node (lf 25841543503883) (lf 1008906382290108440) (lf 25841543503883) (lf 25841543503883)) (node (lf 1108007568553853078) (lf 1117015866715603022) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 891787497708126216) (lf 16846250171) (lf 16846250171))) (node (node (lf 24740957888523) (lf 117660831105068) (lf 24740957888523) (lf 24740957888523)) (node (lf 16443154581) (lf 7600959364060951412764) (lf 16443154581) (lf 16443154581)) (node (lf 1876131) (lf 1098955282677751820) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 8560181039900245147660) (lf 3178773) (lf 3178773))) (node (node (lf 10537345173) (lf 15033983052) (lf 10537345173) (lf 10537345173)) (node (lf 11953940559313576148996) (lf 15033008168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255266859) (lf 129757338812466) (lf 8255266859) (lf 8255266859)) (node (lf 3162439) (lf 891803990382542886) (lf 3162439) (lf 3162439))) (node (node (lf 10537361557) (lf 5100634128) (lf 10537361557) (lf 10537361557)) (node (lf 51132458639373) (lf 7379517383576880857140) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 1044957723190165586) (lf 16846315699) (lf 16846315699)) (node (lf 3195253) (lf 9002956961756329164850) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4765048839) (lf 878300893853155356) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 1008919576429838360) (lf 3020251149) (lf 3020251149)) (node (lf 121510733439179) (lf 765686709819359240) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 990866690986934280) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301723147) (lf 900827139535339566) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813337) (lf 1008923974744850460) (lf 31339772813337) (lf 31339772813337)) (node (lf 958565) (lf 1004418175557320724) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 1099008060846669836) (lf 3359007) (lf 3359007))) (node (node (lf 14429659287) (lf 1080981571400237142) (lf 14429659287) (lf 14429659287)) (node (lf 127008023109831) (lf 1117024657037197352) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957302051044) (lf 15839518776) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440975) (lf 1062977066549182502) (lf 3440975) (lf 3440975))) (node (node (lf 86441664369572614215221262) (lf 113254932774928) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131956429406408) (lf 1116991671688069172) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712114405) (lf 129757136805980) (lf 16712114405) (lf 16712114405)) (node (lf 3506557) (lf 1044943972181000248) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926082057) (lf 10939105320) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 85767007567900) (lf 32439284441139) (lf 32439284441139)) (node (lf 1567303803656044572) (lf 990866691188293640) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2056415) (lf 747674507715854348) (lf 2056415) (lf 2056415))) (node (node (lf 1224996691971784712) (lf 981891933230809140) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957843482) (lf 131948911886376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638257863) (lf 1004418176765280294) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 1062947378526830612) (lf 3309867) (lf 3309867))) (node (node (lf 84628054252200188107210760) (lf 702645106632753168) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57729259970569) (lf 1080963973643681836) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 129757338959940) (lf 16040911023) (lf 16040911023)) (node (lf 3227993) (lf 7305793452179133595690) (lf 3227993) (lf 3227993))) (node (node (lf 6778363945) (lf 7895909108658213191704) (lf 6778363945) (lf 6778363945)) (node (lf 14698569875) (lf 1116992771199696950) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 8559919828922833928200) (lf 16577781975) (lf 16577781975)) (node (lf 95668450738192) (lf 129757942186040) (lf 95668450738192) (lf 95668450738192)))))) (node (node (node (node (node (lf 155653) (lf 102265520603152) (lf 891820484265033796) (lf 155653)) (node (lf 1315106070263562244) (lf 83565836828696) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 16443400389) (lf 1080973869248512072) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393833) (lf 666607515399782408) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79791760605869320014209028) (lf 109962102112296) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 63225878470707) (lf 1116978477548240924) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832853149) (lf 129757338468360) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 765688906225369100) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570207763) (lf 900827140072210486) (lf 5570207763) (lf 5570207763)) (node (lf 16845856939) (lf 123156979630120) (lf 16845856939) (lf 16845856939)) (node (lf 16577781927) (lf 129757338714150) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 1044916484390191124) (lf 3457327) (lf 3457327))) (node (node (lf 10268885128) (lf 83567984181264) (lf 10268885128) (lf 10268885128)) (node (lf 110514274869385) (lf 927851479636181036) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200723048) (lf 945864779774967878) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440987) (lf 9002902914162754109482) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 138551552344080) (lf 8560199086184591867974) (lf 1597579)) (node (lf 2751782921) (lf 83567984345112) (lf 2751782921) (lf 2751782921)) (node (lf 48934106587159) (lf 1117010363385823308) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 765686709349597192) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 98966985670700) (lf 9597722763) (lf 9597722763)) (node (lf 3557187605) (lf 7379508363183486566428) (lf 3557187605) (lf 3557187605)) (node (lf 843877) (lf 945832893937762316) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 1098955282677432332) (lf 3260681) (lf 3260681))) (node (node (lf 83417800140907063963435012) (lf 109964249628744) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 581699) (lf 102259682132008) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 129757338746922) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 1062977065341222932) (lf 3440955) (lf 3440955))) (node (node (lf 8043618171440365453450) (lf 98959536488464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233317385788735498) (lf 123159664312364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 1044946171204460618) (lf 7852679219) (lf 7852679219)) (node (lf 3260777) (lf 7305793456577180106802) (lf 3260777) (lf 3260777)))) (node (node (node (lf 10000343173) (lf 123158389784600) (lf 129757136781400) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 1008916277894905880) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 66526426767385) (lf 1117015867520909402) (lf 66526426767385) (lf 66526426767385)) (node (lf 1711438235534573684) (lf 129751499341832) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 81000833945388945089052676) (lf 131952334995500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 9150485866255372320796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 801722103908155412) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1062960572129689612) (lf 3408153) (lf 3408153))) (node (node (lf 12147990677) (lf 138551552344140) (lf 12147990677) (lf 12147990677)) (node (lf 1026930679425286276) (lf 1117005965339246632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 122608700391480) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 1098969576328593446) (lf 3342663) (lf 3342663))) (node (node (lf 121506572181645) (lf 900818886352863248) (lf 121506572181645) (lf 121506572181645)) (node (lf 12322920488879339913230) (lf 900818886621462580) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681396) (lf 120952655151192) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3375481) (lf 9003056040948131495986) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355786375) (lf 89620667269148) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 8855419023669752184856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 882780300131205128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 1062977064535916552) (lf 1056891) (lf 1056891))) (node (node (lf 13892706443) (lf 963877534318641198) (lf 13892706443) (lf 13892706443)) (node (lf 31339638497305) (lf 9150666010240467468316) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443613413) (lf 1044916484390510612) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 6567806583544469602324) (lf 3522847) (lf 3522847))) (node (node (lf 14429905047) (lf 1080983768276009050) (lf 14429905047) (lf 14429905047)) (node (lf 8486466154191170060422) (lf 819754091852234796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 909834883244310596) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 1062947380003225642) (lf 3195219) (lf 3195219))) (node (node (lf 1826967) (lf 138546787221520) (lf 1826967) (lf 1826967)) (node (lf 16107962568) (lf 9150512901047276126260) (lf 16107962568) (lf 16107962568)) (node (lf 2023543) (lf 129757943160936) (lf 2023543) (lf 2023543)) (node (lf 3473791) (lf 129755928674360) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 9518817189505810874372) (lf 13086851088) (lf 909834882774548548) (lf 9518817189505810874372)) (node (lf 30239321546759) (lf 900803493189976088) (lf 30239321546759) (lf 30239321546759)) (node (lf 14832672917) (lf 8043744296414825070664) (lf 14832672917) (lf 14832672917)) (node (lf 66528305946681) (lf 666607517547266056) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 900803497552822404) (lf 113260637044776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816619602099) (lf 819740897712635932) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103322218653) (lf 666609717040283660) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 7453286323483111211020) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 123158390030390) (lf 10403094675) (lf 10403094675)) (node (lf 1532061) (lf 98961147199528) (lf 1532061) (lf 1532061)) (node (lf 66528037642313) (lf 122606955462698) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 7748515297854340235284) (lf 3277107) (lf 3277107))) (node (node (lf 6107144219) (lf 1080947480969019408) (lf 6107144219) (lf 6107144219)) (node (lf 15638012101) (lf 1080973869248479276) (lf 15638012101) (lf 15638012101)) (node (lf 202318730371176) (lf 1004423676470984774) (lf 202318730371176) (lf 202318730371176)) (node (lf 3178845) (lf 1062970469747753002) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1089541) (lf 107212584615960) (lf 129755660353606) (lf 1089541)) (node (lf 57727112241161) (lf 1116976278525018136) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151126) (lf 136354475212876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 801715504221143048) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476787339) (lf 109962102112300) (lf 11476787339) (lf 11476787339)) (node (lf 7852204085) (lf 1008905283046899740) (lf 7852204085) (lf 7852204085)) (node (lf 942187) (lf 990868890211549196) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 882782498684698636) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931262867980292) (lf 123158725681224) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1630403) (lf 123158724673576) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 1004410480989077554) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 8560054953404329705510) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 119852807553040) (lf 51129237020685) (lf 51129237020685)) (node (lf 981897982089117834) (lf 1080983764853276716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 1098989367538212938) (lf 16577896691) (lf 16577896691)) (node (lf 3408241) (lf 1062957276144894002) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 89620666974236) (lf 1062977070173061212) (lf 13221666949)) (node (lf 129205167055019) (lf 927825091357147160) (lf 129205167055019) (lf 129205167055019)) (node (lf 12691900403601495359512) (lf 14965997631) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711438235534524508) (lf 9002893888271801679880) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 9463480452) (lf 138549404860460) (lf 9463480452) (lf 9463480452)) (node (lf 135801968320663) (lf 123155771916316) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 882786897200971796) (lf 1990819) (lf 1990819)) (node (lf 3244315) (lf 1044912086343942156) (lf 3244315) (lf 3244315))) (node (node (lf 3691192343) (lf 1080977171206242382) (lf 3691192343) (lf 3691192343)) (node (lf 56630687883271) (lf 123159932780584) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 122609103093816) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 8560181054193896308774) (lf 3244363) (lf 3244363))) (node (node (lf 270363) (lf 1116991671687872528) (lf 270363) (lf 270363)) (node (lf 16040714439) (lf 8855337974269622157364) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028083) (lf 15838412863) (lf 139104933028083) (lf 139104933028083)) (node (lf 3187075) (lf 945863679390810168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 981891931620196380) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 1135030261601239064) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956382669815962) (lf 909801897895477256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 666609714423037964) (lf 1007727) (lf 1007727))) (node (node (lf 927837190347636870) (lf 1116988376039227438) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11511308765289750364184) (lf 102258474057768) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892455) (lf 1099000914557960212) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1062942980480253972) (lf 3309861) (lf 3309861))) (node (node (lf 31337759285257) (lf 131956429316208) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259987013) (lf 963869282075574316) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 107758515585092) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 909820588183715882) (lf 3342675) (lf 3342675))) (node (node (lf 2214830097) (lf 1117010363385823248) (lf 2214830097) (lf 2214830097)) (node (lf 12470404365078690807826) (lf 9150566944242804670516) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 134156258107508) (lf 7986667575) (lf 7986667575)) (node (lf 131952334995523) (lf 120952453791800) (lf 131952334995523) (lf 131952334995523))))) (node (node (node (node (lf 1335429) (lf 119857706909712) (lf 9002956971651933814852) (lf 1335429)) (node (lf 10847144912192706764806) (lf 123155503185944) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120960373522580) (lf 1117015866312949832) (lf 120960373522580) (lf 120960373522580)) (node (lf 113643749955258445145505848) (lf 747672308692598792) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 109961364447364) (lf 15032934440) (lf 109961364447364) (lf 109961364447364)) (node (lf 6863008549520194945170) (lf 927827290380140572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 801717705861644300) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 882782497342423052) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 927848738104918074) (lf 14161207443) (lf 14161207443)) (node (lf 2072757) (lf 1116991671687872552) (lf 2072757) (lf 2072757)) (node (lf 108807751488355205487820872) (lf 1004411579963850794) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359031) (lf 7453376399873705295892) (lf 3359031) (lf 3359031))) (node (node (lf 10537361555) (lf 85764859985936) (lf 10537361555) (lf 10537361555)) (node (lf 1044945627757707400) (lf 117653516156972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194345) (lf 129757338976326) (lf 16175194345) (lf 16175194345)) (node (lf 3514795) (lf 891810587452309554) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 878301993096364056) (lf 1062964974337015882) (lf 4630585349)) (node (lf 57728185999369) (lf 810731500911099928) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951430) (lf 1008923978100293710) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 1062947377721524232) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624500363) (lf 113260637044780) (lf 13624500363) (lf 13624500363)) (node (lf 12148170901) (lf 819740899189112860) (lf 12148170901) (lf 12148170901)) (node (lf 1925349) (lf 129751767834636) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 7453376395475658784780) (lf 3457297) (lf 3457297))) (node (node (lf 10268876947) (lf 113262784528460) (lf 10268876947) (lf 10268876947)) (node (lf 11953940561512800755778) (lf 113254932774952) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1117024664621449416) (lf 122607492595762) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260741) (lf 8560090982201348735014) (lf 3260741) (lf 3260741))) (node (node (lf 10478164980977407000588) (lf 138546786926608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132458688581) (lf 1135039055815114796) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 990907373118521426) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 9002902918560800620594) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2617368583) (lf 783715955829489692) (lf 2617368583) (lf 2617368583)) (node (lf 1053944579064422562) (lf 1116976278525280280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104575551798932480008470554) (lf 1004384089891045384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180253) (lf 8560199052099731406856) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 135252212498582) (lf 7896134290838605381660) (lf 135252212498582) (lf 135252212498582)) (node (lf 7047258181) (lf 909808494965243924) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 9003001976861882023948) (lf 3473693) (lf 3473693))) (node (node (lf 10268893331) (lf 981902379597906006) (lf 10268893331) (lf 10268893331)) (node (lf 98531217821732469624815622) (lf 131956428636200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091621) (lf 127550328922168) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490125) (lf 1044926379995103270) (lf 3490125) (lf 3490125))) (node (node (lf 221199) (lf 963880277192015888) (lf 221199) (lf 221199)) (node (lf 16174932169) (lf 981883680853688372) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028069) (lf 134155384815704) (lf 139104933028069) (lf 139104933028069)) (node (lf 3416479) (lf 129755525972024) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 1080971123422527516) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974447) (lf 85764860084252) (lf 1974447) (lf 1974447)) (node (lf 68725718605853) (lf 74772696784904) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 666609716570521612) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035172900632860393480) (lf 900827139937992756) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11584834533905444192282) (lf 117653515894824) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6912794663) (lf 882796792805621798) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 7305712375291212873748) (lf 3260711) (lf 3260711))) (node (node (lf 48932092846089) (lf 138553499082876) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729259986953) (lf 900819985864507436) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 1044942872669577284) (lf 16040943823) (lf 16040943823)) (node (lf 3539287) (lf 1044928579018096682) (lf 3539287) (lf 3539287))) (node (node (lf 1466531) (lf 702645107706527768) (lf 1466531) (lf 1466531)) (node (lf 16309215443) (lf 9150666023434607001652) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743)) (node (lf 10939072528) (lf 1044956066809086008) (lf 10939072528) (lf 10939072528))))) (node (node (node (node (lf 1335431) (lf 131952334995472) (lf 1062970471492583492) (lf 1335431)) (node (lf 1035923583015338118) (lf 810731499300421656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134155184144532) (lf 981897974504865868) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712122612) (lf 9002758780282980319240) (lf 16712122612) (lf 16712122612))) (node (node (lf 5033271307) (lf 136352529055784) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 1080949679992438812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1004410478438940684) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 76971719983116) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1080971125435793466) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 963870381587218472) (lf 516151) (lf 516151)) (node (lf 108807751488355205487591464) (lf 122606955724842) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 9002920916466635718676) (lf 3277113) (lf 3277113))) (node (node (lf 14698111123) (lf 927827290380009488) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 138546787221548) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974509) (lf 111057050468426) (lf 1974509) (lf 1974509)) (node (lf 3309923) (lf 990889780730855474) (lf 3309923) (lf 3309923)))) (node (node (node (lf 172037) (lf 963859940656201752) (lf 1062970471895236682) (lf 172037)) (node (lf 32438613270539) (lf 9150404799263056248856) (lf 32438613270539) (lf 32438613270539)) (node (lf 9076798001593970114710) (lf 1008926177660452950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 909801896486043656) (lf 16846119099) (lf 16846119099))) (node (node (lf 24740957921293) (lf 119857706909740) (lf 24740957921293) (lf 24740957921293)) (node (lf 134152566751380) (lf 7896107269240841109532) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925351) (lf 1099000914021089292) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1062958373106401292) (lf 3277077) (lf 3277077))) (node (node (lf 99516071190661) (lf 131952334995532) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940561512599404548) (lf 131948912148520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 1098976173398417458) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 91265371144230) (lf 3211591) (lf 3211591))) (node (node (lf 121506572230805) (lf 113254932512784) (lf 121506572230805) (lf 121506572230805)) (node (lf 1495245658989871116) (lf 819754093328646196) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16309182643) (lf 129756465717330) (lf 16309182643) (lf 16309182643)) (node (lf 3277173) (lf 129754318176306) (lf 3277173) (lf 3277173)))) (node (node (node (lf 79187223900077411688054791) (lf 878301993364799516) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 164929764409356) (lf 9298086838244058185752) (lf 164929764409356) (lf 164929764409356)) (node (lf 138003542139083) (lf 801715506838388744) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549869) (lf 1044909887320686600) (lf 16980549869) (lf 16980549869))) (node (node (lf 3154239495) (lf 95668450983982) (lf 3154239495) (lf 3154239495)) (node (lf 66524279136309) (lf 9150548916650155622428) (lf 66524279136309) (lf 66524279136309)) (node (lf 827461) (lf 81370236518420) (lf 827461) (lf 827461)) (node (lf 3408159) (lf 6567788569145960087572) (lf 3408159) (lf 3408159))) (node (node (lf 12282159251) (lf 1117010368419266646) (lf 12282159251) (lf 12282159251)) (node (lf 127008023044231) (lf 1135039055815114792) (lf 127008023044231) (lf 127008023044231)) (node (lf 138554573168874) (lf 134148203995192) (lf 138554573168874) (lf 138554573168874)) (node (lf 3457359) (lf 9003056034351061729318) (lf 3457359) (lf 3457359))) (node (node (lf 1269911) (lf 119852807847952) (lf 1269911) (lf 1269911)) (node (lf 15034073288) (lf 1135006070465986612) (lf 15034073288) (lf 15034073288)) (node (lf 136905641205941) (lf 129757339156572) (lf 136905641205941) (lf 136905641205941)) (node (lf 3539325) (lf 129755660206136) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 95668450738216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30240126951443) (lf 927827290380107804) (lf 30240126951443) (lf 30240126951443)) (node (lf 15101305051) (lf 1004423672310235144) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 747674509863337996) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971768328) (lf 123157383241780) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12550824107) (lf 136347495268392) (lf 12550824107) (lf 12550824107)) (node (lf 15638257831) (lf 91265841168422) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 9002812830075578630164) (lf 3326251) (lf 3326251))) (node (node (lf 84122774184073) (lf 83565568262160) (lf 84122774184073) (lf 84122774184073)) (node (lf 57730333745161) (lf 1116992771199516716) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040714415) (lf 1098986069003329604) (lf 16040714415) (lf 16040714415)) (node (lf 3277145) (lf 7748515309948968140842) (lf 3277145) (lf 3277145))) (node (node (lf 3557138437) (lf 1008892088638734360) (lf 3557138437) (lf 3557138437)) (node (lf 8929206034056095482002) (lf 9150566945342316298294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1062926487000285192) (lf 16577781943) (lf 16577781943)) (node (lf 107214061027344) (lf 1099005860212703288) (lf 107214061027344) (lf 107214061027344)))))) (node (node (node (node (node (lf 90119) (lf 109962102112272) (lf 8560181070686570725444) (lf 90119)) (node (lf 1315106070263595012) (lf 810731499300388888) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 14161584277) (lf 1117002666804346952) (lf 14161584277) (lf 14161584277)) (node (lf 66528440295481) (lf 7231790284410349322248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 110511187370119) (lf 109964249595944) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920815357227335731) (lf 1134992876326158364) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 139103053766813) (lf 1098953083654234120) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 801717703244398604) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570256915) (lf 107214598144054) (lf 5570256915) (lf 5570256915)) (node (lf 16845856923) (lf 1116988373152940072) (lf 16845856923) (lf 16845856923)) (node (lf 15503777959) (lf 1098969576328912934) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 129752304648212) (lf 3506479) (lf 3506479))) (node (node (lf 10268868744) (lf 963853888912556048) (lf 10268868744) (lf 10268868744)) (node (lf 15638012103) (lf 963880277192015916) (lf 15638012103) (lf 15638012103)) (node (lf 202317723713640) (lf 1004418178912763974) (lf 202317723713640) (lf 202317723713640)) (node (lf 3473755) (lf 1062964972189532202) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 878287699444989976) (lf 1062960576022003782) (lf 1335443)) (node (lf 7046766631) (lf 963853888912719896) (lf 7046766631) (lf 7046766631)) (node (lf 48934106488855) (lf 123159932780620) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 8560054936911655288840) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 107214463729708) (lf 10403029131) (lf 10403029131)) (node (lf 7852171315) (lf 810733699934355484) (lf 7852171315) (lf 7852171315)) (node (lf 942181) (lf 1004418175020449804) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 10182728842672787832836) (lf 927851487487967304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 614467) (lf 123157785034792) (lf 614467) (lf 614467)) (node (lf 136904835899593) (lf 1098971775352168490) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 9003056024455457079316) (lf 3506491) (lf 3506491))) (node (node (lf 1286173) (lf 109955994943504) (lf 1286173) (lf 1286173)) (node (lf 129207314800843) (lf 1080981565829988396) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332435) (lf 1044957722653294666) (lf 8255332435) (lf 8255332435)) (node (lf 3309929) (lf 7453367409167124955186) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221568645) (lf 1080971123154092056) (lf 1098999263142838360) (lf 13221568645)) (node (lf 10994736881380184383498) (lf 8855337958876459368472) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1549304248486510664) (lf 1135030266030424154) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14020102025499227619420) (lf 1098953083654176776) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 81000834017453136196747268) (lf 131954482479148) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730988573316399126) (lf 927827290380402716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925315) (lf 1004400583371014164) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 1062964970176266252) (lf 3424537) (lf 3424537))) (node (node (lf 6641530511650192507012) (lf 963883583041880142) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1630279) (lf 1135020364117164072) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 108858027065400) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 7305793449980110340134) (lf 3424585) (lf 3424585))) (node (node (lf 14832345237) (lf 98961147199504) (lf 14832345237) (lf 14832345237)) (node (lf 13893198023) (lf 7896107282434980642868) (lf 13893198023) (lf 13893198023)) (node (lf 13724918087124272316468) (lf 122610311200856) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3424633) (lf 1099008063396806706) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208351879) (lf 107212853313564) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 9150566928849641881624) (lf 11745452199) (lf 11745452199)) (node (lf 8191345281055680184474) (lf 1004410478170505224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 981891932828155950) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 95660598984744) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906676933) (lf 1044957719029415956) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 765693304271880212) (lf 3178789) (lf 3178789))) (node (node (lf 7896026202252887867526) (lf 1080983770423492698) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466157489704943750) (lf 900818886352863276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1004413780731969604) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 9002812842170206535722) (lf 3227987) (lf 3227987))) (node (node (lf 1826959) (lf 963883575726948368) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1008923976355463220) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 1099005860212703327) (lf 8121147507) (lf 8121147507)) (node (lf 3506559) (lf 115454627168312) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 113260637044752) (lf 1062960575887786052) (lf 1106053)) (node (lf 56628540153895) (lf 83567984312344) (lf 56628540153895) (lf 56628540153895)) (node (lf 16443482261) (lf 1008923977697640520) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 8559955857719852957704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 109960357789828) (lf 113262784528424) (lf 109960357789828) (lf 109960357789828)) (node (lf 133602945179827) (lf 837755296490553372) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980353181) (lf 747674510333100044) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 7748434228663000907788) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 1080971125167358006) (lf 12013707411) (lf 12013707411)) (node (lf 2072763) (lf 981883680853491752) (lf 2072763) (lf 2072763)) (node (lf 66528037642281) (lf 882798991828877354) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 8560172037099036901396) (lf 3309875) (lf 3309875))) (node (node (lf 3959644179) (lf 1116976278524854288) (lf 3959644179) (lf 3959644179)) (node (lf 13490495625) (lf 1117002666804314156) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107241) (lf 1044943972181205062) (lf 132507192107241) (lf 132507192107241)) (node (lf 3244381) (lf 1062977066817617962) (lf 3244381) (lf 3244381)))) (node (node (node (lf 872488965) (lf 783715955561054232) (lf 1062977068696666182) (lf 872488965)) (node (lf 3825541129) (lf 1134990677302935576) (lf 3825541129) (lf 3825541129)) (node (lf 103367511432038939215052822) (lf 138553498501196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 7231925392399170682888) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624270987) (lf 109964249595948) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 8855247889082935050268) (lf 64325255864341) (lf 64325255864341)) (node (lf 942147) (lf 1004423672578670604) (lf 942147) (lf 942147)) (node (lf 3375377) (lf 8117450174931155845132) (lf 3375377) (lf 3375377))) (node (node (lf 10182836931263069331460) (lf 1080973874818842696) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1663171) (lf 1080973869248479272) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 1004411580500721714) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 1062942981688213542) (lf 3178821) (lf 3178821))) (node (node (lf 10477894764999764770828) (lf 15032713232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053955576127045770) (lf 131956428636204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 1099000918181838922) (lf 16846332147) (lf 16846332147)) (node (lf 3441009) (lf 9002893911361545863218) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 107212853018652) (lf 1099008067020685416) (lf 1105927)) (node (lf 129204361715851) (lf 963853888912982040) (lf 129204361715851) (lf 129204361715851)) (node (lf 12691900403601495359512) (lf 127558314950719) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139105067245805) (lf 891787498916200456) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10470137994) (lf 138551552344108) (lf 10470137994) (lf 10470137994)) (node (lf 100617260679318) (lf 1080949679992700956) (lf 100617260679318) (lf 100617260679318)) (node (lf 8929278100447367282850) (lf 1004410478975811604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 129751768039436) (lf 3375389) (lf 3375389))) (node (node (lf 5838675991) (lf 1080977173353726030) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768226848834) (lf 1080983764853276712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 122609640030264) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 1062958374851231782) (lf 3260747) (lf 3260747))) (node (node (lf 270351) (lf 1135006070465789968) (lf 270351) (lf 270351)) (node (lf 13893165199) (lf 9150485879449511854132) (lf 13893165199) (lf 13893165199)) (node (lf 16712114419) (lf 15838470232) (lf 16712114419) (lf 16712114419)) (node (lf 3219847) (lf 107758045659192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 123156242333724) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 9150666008041444212760) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 1004413776705437704) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 7231790286609372577804) (lf 1007711) (lf 1007711))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308765289750265880) (lf 109955994976296) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7047274567) (lf 1004396186532397094) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 9002776801278559600660) (lf 3326245) (lf 3326245))) (node (node (lf 48929945329673) (lf 136354475565176) (lf 48929945329673) (lf 48929945329673)) (node (lf 40136939708425) (lf 123157382332460) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 122608700555332) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 945849385739550762) (lf 3359063) (lf 3359063))) (node (node (lf 2214797329) (lf 123159932780560) (lf 2214797329) (lf 2214797329)) (node (lf 12470512451469747699730) (lf 1080987067951743028) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 5460866824533992112136) (lf 16712130803) (lf 16712130803)) (node (lf 107212584452112) (lf 127550328864824) (lf 107212584452112) (lf 107212584452112))))) (node (node (node (node (lf 1597573) (lf 119859854393360) (lf 990899676335767620) (lf 1597573)) (node (lf 127005875364007) (lf 1080947480969150488) (lf 127005875364007) (lf 127005875364007)) (node (lf 134155184259220) (lf 1135030264822464584) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905775554793) (lf 747672310840082440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1138699) (lf 15033983016) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 963856087935975452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 76972189745164) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 891789696731381772) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 123157785894970) (lf 12013756563) (lf 12013756563)) (node (lf 2072733) (lf 1135006070465789992) (lf 2072733) (lf 2072733)) (node (lf 108807751488355205487820840) (lf 1004413778987139114) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408183) (lf 9002902902068126203924) (lf 3408183) (lf 3408183))) (node (node (lf 10537361547) (lf 810733698323546128) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 15033008172) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 1098987168514957382) (lf 1974511) (lf 1974511)) (node (lf 3162467) (lf 909824986230226994) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1409392645) (lf 89620398833688) (lf 9002956974950468698186) (lf 1409392645)) (node (lf 1400875) (lf 1008905282778464280) (lf 1400875) (lf 1400875)) (node (lf 999917328870719638) (lf 9150548944137946316878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 9002812823478508863496) (lf 16846315707) (lf 16846315707))) (node (node (lf 7453250302387237781643) (lf 113262784528428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443154611) (lf 837755297698627612) (lf 16443154611) (lf 16443154611)) (node (lf 1990885) (lf 129751768096780) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 7748524300655548481548) (lf 3490065) (lf 3490065))) (node (node (lf 10537312403) (lf 117660831105100) (lf 10537312403) (lf 10537312403)) (node (lf 11953832472922519257092) (lf 117653516156968) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925227) (lf 1004423675128807474) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002812839971183280166) (lf 3293509) (lf 3293509))) (node (node (lf 10478164982626875768844) (lf 98959536521232) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 42336231399437) (lf 1135043453861691436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 1004423677276291154) (lf 16577880243) (lf 16577880243)) (node (lf 3539313) (lf 9002920932959310135346) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4764852231) (lf 878297595318222876) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981793255562) (lf 1134990677303197720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357961242) (lf 747672311309844488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599021) (lf 1062960571861254152) (lf 16980599021) (lf 16980599021))) (node (node (lf 3154255887) (lf 878301994572759086) (lf 3154255887) (lf 3154255887)) (node (lf 1107986125593821334) (lf 1008919576698273820) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 860261) (lf 1004413777510744084) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 1062977064804352012) (lf 3490077) (lf 3490077))) (node (node (lf 10268893319) (lf 123159664943190) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821735768159698950) (lf 136354475212840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 127558314950712) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359055) (lf 129753512869926) (lf 3359055) (lf 3359055))) (node (node (lf 516111) (lf 981894675969933328) (lf 516111) (lf 516111)) (node (lf 16175079631) (lf 123157382529076) (lf 16175079631) (lf 16175079631)) (node (lf 16980582645) (lf 1044956066809110620) (lf 16980582645) (lf 16980582645)) (node (lf 3441021) (lf 909835981346619448) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40133852274697) (lf 1116999920441557020) (lf 40133852274697) (lf 40133852274697)) (node (lf 1966254) (lf 810733698323644444) (lf 1966254) (lf 1966254)) (node (lf 68725718491165) (lf 74773166751752) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 1062930885315297292) (lf 2056439) (lf 2056439))) (node (node (lf 1224988445433233416) (lf 927848737702264884) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957909034) (lf 119852807585832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 7748434233061047418900) (lf 3309863) (lf 3309863))) (node (node (lf 84626873552489231146975240) (lf 1135039058432458864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57730333745221) (lf 100060658843692) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 1044957722250641476) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 129753781043242) (lf 3178841) (lf 3178841))) (node (node (lf 3557138473) (lf 7379400274593406222360) (lf 3557138473) (lf 3557138473)) (node (lf 14430134419) (lf 9298239976024551850036) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 7305541231908302716936) (lf 16577880279) (lf 16577880279)) (node (lf 10939105296) (lf 129757136781368) (lf 10939105296) (lf 10939105296))))) (node (node (node (node (lf 1597575) (lf 131954482479120) (lf 1062977068562448452) (lf 1597575)) (node (lf 1035927981061849222) (lf 819738698689380376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761367) (lf 123159127375948) (lf 1761367) (lf 1761367)) (node (lf 16712122600) (lf 6567806576947399835656) (lf 16712122600) (lf 16712122600))) (node (node (lf 2885804043) (lf 138549404860456) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 1116978477548273692) (lf 1482805) (lf 1482805)) (node (lf 1827031) (lf 891789698409218060) (lf 1827031) (lf 1827031)) (node (lf 3424519) (lf 990868890009927692) (lf 3424519) (lf 3424519))) (node (node (lf 29139004497941) (lf 1116999922454822970) (lf 29139004497941) (lf 29139004497941)) (node (lf 516143) (lf 123157516566568) (lf 516143) (lf 516143)) (node (lf 108807751488355205353373736) (lf 1004423674591936554) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326265) (lf 129752304910356) (lf 3326265) (lf 3326265))) (node (node (lf 12550627467) (lf 123155771523088) (lf 12550627467) (lf 12550627467)) (node (lf 99739700883462732043010058) (lf 123159127375916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974505) (lf 122609103208522) (lf 1974505) (lf 1974505)) (node (lf 3342691) (lf 1044932977064607794) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630683653) (lf 963877532842246168) (lf 1062977068965101642) (lf 4630683653)) (node (lf 58827831877675) (lf 900803493458673688) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882121) (lf 9150566962934502342742) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298289549712696230074) (lf 74772696727560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 42333143965709) (lf 119859854393388) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 8043681221830785957916) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 1004393986301149204) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 9002902897670079692812) (lf 3293461) (lf 3293461))) (node (node (lf 10268876933) (lf 131954482479180) (lf 10268876933) (lf 10268876933)) (node (lf 15369576645) (lf 136347495530536) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 1098976173398679602) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 990883183661088806) (lf 3227975) (lf 3227975))) (node (node (lf 10537361549) (lf 15032746000) (lf 10537361549) (lf 10537361549)) (node (lf 1495245658989821964) (lf 7896026217641687826484) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 2007157) (lf 129757339074642) (lf 2007157) (lf 2007157)) (node (lf 3309941) (lf 1098976173398622258) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9597689991) (lf 878304192388087836) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 8043744270026546003992) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 1004400582565707784) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549853) (lf 129751499603976) (lf 16980549853) (lf 16980549853))) (node (node (lf 5301723143) (lf 107214061273134) (lf 5301723143) (lf 5301723143)) (node (lf 31339772715033) (lf 1008926173768138780) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906709733) (lf 122605479329812) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 747678905762365460) (lf 3440927) (lf 3440927))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489772093634) (lf 1135043453861691432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554371817700) (lf 134155384815672) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490127) (lf 1099008062591500326) (lf 3490127) (lf 3490127))) (node (node (lf 1269903) (lf 15033008144) (lf 1269903) (lf 1269903)) (node (lf 16107815112) (lf 8043708256622689763380) (lf 16107815112) (lf 16107815112)) (node (lf 16712114357) (lf 1098999263142862940) (lf 16712114357) (lf 16712114357)) (node (lf 3359103) (lf 945866977925742648) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 98966985670696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 63225610018867) (lf 981870486713860124) (lf 63225610018867) (lf 63225610018867)) (node (lf 139103322218715) (lf 1044909887320743944) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 8560036924712169029644) (lf 2023647) (lf 2023647))) (node (node (lf 1204243) (lf 123158390014004) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 138546786959400) (lf 12550824091) (lf 12550824091)) (node (lf 16040911047) (lf 122606687289382) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 882786895388934164) (lf 3391789) (lf 3391789))) (node (node (lf 84122707067016) (lf 83565836697616) (lf 84122707067016) (lf 84122707067016)) (node (lf 12101532535098123534344) (lf 1080966172666970156) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8855513644349823500462) (lf 1099000917779185732) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342681) (lf 8560172049193664806954) (lf 3342681) (lf 3342681))) (node (node (lf 1315079681447624708) (lf 8855139800492854706200) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 14832787653) (lf 963880277192048712) (lf 14832787653) (lf 14832787653)) (node (lf 16577650871) (lf 6124985639985762959368) (lf 16577650871) (lf 16577650871)) (node (lf 98966985670672) (lf 134156257230904) (lf 98966985670672) (lf 98966985670672)))))) (node (node (node (node (node (lf 155655) (lf 109964249595920) (lf 1062958376864497732) (lf 155655)) (node (lf 1368103) (lf 819738698689347608) (lf 1368103) (lf 1368103)) (node (lf 16443400341) (lf 7896134315027861192776) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077785) (lf 7305577260705321746440) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 110511187370117) (lf 10939367464) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920813158069854226) (lf 783712100156801052) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16980386013) (lf 1098953083654496264) (lf 16980386013) (lf 16980386013)) (node (lf 8658034801) (lf 7231925394598193938444) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 963877534855512118) (lf 5570453523) (lf 5570453523)) (node (lf 1126002723126591642) (lf 819754091852234792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 1098959680723943444) (lf 3522863) (lf 3522863))) (node (node (lf 1269787) (lf 981868287690473488) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 981894675969933356) (lf 13490512009) (lf 13490512009)) (node (lf 202318730371182) (lf 108858027212870) (lf 202318730371182) (lf 202318730371182)) (node (lf 3490139) (lf 9002956957358282653738) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 107212584583192) (lf 9002920943954426413126) (lf 1597587)) (node (lf 31338833174537) (lf 123155503218712) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426915254295) (lf 1080983764853276748) (lf 65426915254295) (lf 65426915254295)) (node (lf 8255332443) (lf 1062942979674947592) (lf 8255332443) (lf 8255332443))) (node (node (lf 11476770955) (lf 100066497314860) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 7600869292068403839004) (lf 64324987412501) (lf 64324987412501)) (node (lf 876647) (lf 76972190007308) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931263069331474) (lf 981894683016511560) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 680003) (lf 109956263641128) (lf 680003) (lf 680003)) (node (lf 136905372803273) (lf 122607492333618) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 1099008061383540756) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 5100601360) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314768011) (lf 1117010363385823276) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332403) (lf 129755928846410) (lf 8255332403) (lf 8255332403)) (node (lf 3285391) (lf 7748515314347014651954) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 1116999920173121560) (lf 129757942186072) (lf 10000375941)) (node (lf 10994736881380318601226) (lf 9150485864056349065240) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1549287205854838808) (lf 122604673818632) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1711438235534573660) (lf 882780299661443080) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 85771370446980) (lf 136350381572140) (lf 85771370446980) (lf 85771370446980)) (node (lf 100617327796375) (lf 963856087936237596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 81370236256276) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 9002956940865608237068) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 123159128072270) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 123159664312360) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 122608834625592) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 8560172046994641551398) (lf 3162443) (lf 3162443))) (node (node (lf 14832345229) (lf 123157382332432) (lf 14832345229) (lf 14832345229)) (node (lf 16040714443) (lf 8043681235024925491252) (lf 16040714443) (lf 16040714443)) (node (lf 13724936101522781798452) (lf 127550328922200) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3449251) (lf 891820483057057848) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 1080987066072694808) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029675162) (lf 891787499385962504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 1099008060578234376) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 123156980588590) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119897) (lf 98959536521256) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443547845) (lf 129752304967700) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 7305676346494193844244) (lf 3195173) (lf 3195173))) (node (node (lf 1253401) (lf 1117012567442522202) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 98961147199532) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 945863680263340100) (lf 7449960527) (lf 7449960527)) (node (lf 3277139) (lf 882798990016839722) (lf 3277139) (lf 3277139))) (node (node (lf 122056126677134) (lf 123159127375888) (lf 122056126677134) (lf 122056126677134)) (node (lf 50033618214931) (lf 1008926175378751540) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 1099005867393450088) (lf 8121147479) (lf 8121147479)) (node (lf 95668450910254) (lf 1044950569250865208) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 1138821) (lf 113262784528400) (lf 8560235113882099269700) (lf 1138821)) (node (lf 56628003266567) (lf 963853888912687128) (lf 56628003266567) (lf 56628003266567)) (node (lf 16443285653) (lf 1008926176720928840) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943288) (lf 1062930885046861832) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 900803497552822404) (lf 117660831105064) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816619585683) (lf 900805692213264412) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520860) (lf 1004393985764278284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227907) (lf 1062947377989959692) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 1116999922186387510) (lf 14161191059) (lf 14161191059)) (node (lf 16980074677) (lf 123157382332456) (lf 16980074677) (lf 16980074677)) (node (lf 62129453998121) (lf 1004410480452206634) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 1062957274131628052) (lf 3326259) (lf 3326259))) (node (node (lf 6107389979) (lf 1134990677302771728) (lf 6107389979) (lf 6107389979)) (node (lf 128106595131529) (lf 1135017065582231596) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194349) (lf 1044957722384859206) (lf 16175194349) (lf 16175194349)) (node (lf 3277149) (lf 1099008062859935786) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1409359877) (lf 878297595049787416) (lf 9003056051943247773766) (lf 1409359877)) (node (lf 7046897705) (lf 6715425574329711493144) (lf 7046897705) (lf 7046897705)) (node (lf 135804116164807) (lf 1117024657037197388) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 7305712368694143107080) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476885643) (lf 10939367468) (lf 11476885643) (lf 11476885643)) (node (lf 7852171285) (lf 9150395794262824747036) (lf 7852171285) (lf 7852171285)) (node (lf 13060808272824844976194) (lf 1044912086343999500) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408145) (lf 8560172032700990390284) (lf 3408145) (lf 3408145))) (node (node (lf 86321931657363) (lf 1135017070347386952) (lf 86321931657363) (lf 86321931657363)) (node (lf 1728707) (lf 1117002666804314152) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 1004413779524010034) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195205) (lf 801731996895559718) (lf 3195205) (lf 3195205))) (node (node (lf 10478164982626875818004) (lf 131948911853584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173196812426) (lf 136354475212844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 115455096979538) (lf 16443662547) (lf 16443662547)) (node (lf 3457393) (lf 7453376416366379712562) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617319431) (lf 89620667007004) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 123155503480856) (lf 129205167022219) (lf 129205167022219)) (node (lf 1794139) (lf 630578720997998600) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1062958372837965832) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85771370446980) (lf 810743601377476654) (lf 85771370446980) (lf 85771370446980)) (node (lf 135252212596902) (lf 1116978477548535836) (lf 135252212596902) (lf 135252212596902)) (node (lf 1876069) (lf 891794096455729172) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1098955282677694476) (lf 3391773) (lf 3391773))) (node (node (lf 5838659591) (lf 1117005970372755534) (lf 5838659591) (lf 5838659591)) (node (lf 98530627489893313900199942) (lf 1117012562409111592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 6376063032) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342667) (lf 8560235097389424853030) (lf 3342667) (lf 3342667))) (node (node (lf 778273) (lf 100060658843664) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 9298059832039456702516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 15839518808) (lf 136905641320629) (lf 136905641320629)) (node (lf 3375485) (lf 990899676335603768) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 123158389817372) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 9298239960631389061144) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605901) (lf 945830694914506760) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007679) (lf 7305577262904345001996) (lf 1007679) (lf 1007679))) (node (node (lf 18143082815497) (lf 819754099167117364) (lf 18143082815497) (lf 18143082815497)) (node (lf 11511308765289616048152) (lf 5100634152) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7047274535) (lf 1004400584578973734) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 801722101290909716) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846101) (lf 136354475827320) (lf 48932092846101) (lf 48932092846101)) (node (lf 57730333745223) (lf 1080962874132037676) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194319) (lf 990899676537126980) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 93464394399786) (lf 3424599) (lf 3424599))) (node (node (lf 1368227) (lf 136354475212816) (lf 1368227) (lf 1368227)) (node (lf 12470512453668770955282) (lf 1117015864970772532) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 6124949611188743929864) (lf 16712130791) (lf 16712130791)) (node (lf 89620666875920) (lf 15838412856) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1138823) (lf 15033720848) (lf 1044942872669519940) (lf 1138823)) (node (lf 819750800901554310) (lf 1116976278524985368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 134154513055892) (lf 9298239987019668127816) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905708437736) (lf 8560036922513145774088) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1812045835) (lf 131952334995496) (lf 1812045835) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 981870486713892892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 122604942196748) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 909804095509299212) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 123158390063162) (lf 14161240211) (lf 14161240211)) (node (lf 138550948823196) (lf 900819985864507432) (lf 138550948823196) (lf 138550948823196)) (node (lf 108807456308923179341512744) (lf 1004418177033715754) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 7748542319452104507412) (lf 3424567) (lf 3424567))) (node (node (lf 14698127515) (lf 900805692213133328) (lf 14698127515) (lf 14698127515)) (node (lf 50033081294923) (lf 131948912148524) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177961) (lf 1099000917913403462) (lf 16175177961) (lf 16175177961)) (node (lf 3195235) (lf 945853783786061874) (lf 3195235) (lf 3195235)))) (node (node (node (lf 106501) (lf 107212584878104) (lf 990902974870650954) (lf 106501)) (node (lf 32438747504683) (lf 819738700165857304) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108007568553951382) (lf 1008926177123582030) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 882780298319167496) (lf 16846250203) (lf 16846250203))) (node (node (lf 1155085) (lf 117658683621420) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 900805692481929244) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 129757338501132) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 891789697939456012) (lf 3522833) (lf 3522833))) (node (node (lf 86321931657349) (lf 119859854393420) (lf 86321931657349) (lf 86321931657349)) (node (lf 97926681079912863791333380) (lf 119852807847976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 1044957721042681906) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 882796790993584166) (lf 3342661) (lf 3342661))) (node (node (lf 86322065875085) (lf 109955994976272) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132458688525) (lf 9150395804158429397038) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 1044950569250971730) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 1062964972726403122) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617434119) (lf 810737553593761820) (lf 2617434119) (lf 2617434119)) (node (lf 1053944578863022218) (lf 7896134288639582126104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357895706) (lf 1004393985495842824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 9002920909869565952008) (lf 16980599005) (lf 16980599005))) (node (node (lf 5301739535) (lf 837765199141748782) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813353) (lf 9150512887853136592924) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564549) (lf 945837291984273428) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 9003056020057410568204) (lf 3522845) (lf 3522845))) (node (node (lf 12282175639) (lf 123159665205334) (lf 12282175639) (lf 12282175639)) (node (lf 118211393167559) (lf 138553498501160) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 15838470200) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408207) (lf 8560280133385698639910) (lf 3408207) (lf 3408207))) (node (node (lf 778255) (lf 1080973869248479248) (lf 778255) (lf 778255)) (node (lf 16175079625) (lf 1080962874132234292) (lf 16175079625) (lf 16175079625)) (node (lf 139104933028021) (lf 1044957723861254236) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473789) (lf 108857557303352) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40134926016521) (lf 1135014318951071772) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 900805692213231644) (lf 1466419) (lf 1466419)) (node (lf 1567320846287716428) (lf 122604674023432) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2056431) (lf 9002677717688710758412) (lf 2056431) (lf 2056431))) (node (node (lf 1224996691971784716) (lf 963877534721294388) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957909018) (lf 15032746024) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577798375) (lf 1004413778718703654) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 8560090972305744085012) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252200188107210772) (lf 1135043458626453624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 48933166948361) (lf 123157516566572) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 129755526193220) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 1098971775351849002) (lf 3211609) (lf 3211609))) (node (node (lf 3020234757) (lf 702645109854011416) (lf 3020234757) (lf 3020234757)) (node (lf 16309248211) (lf 9298276004821570879540) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 630578720528236552) (lf 16577880247) (lf 16577880247)) (node (lf 13086588944) (lf 1098999263142838328) (lf 13086588944) (lf 13086588944))))) (node (node (node (node (lf 1204363) (lf 136352529055760) (lf 9003056050843736145988) (lf 1204363)) (node (lf 8486322024707295297670) (lf 837753097467297816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106587207) (lf 1117005965339246668) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712106216) (lf 765686707202113544) (lf 16712106216) (lf 16712106216))) (node (node (lf 5033385995) (lf 138551552344104) (lf 5033385995) (lf 5033385995)) (node (lf 3825639475) (lf 1134992876326191132) (lf 3825639475) (lf 3825639475)) (node (lf 1827023) (lf 1004411577950584844) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 1044912086343680012) (lf 3178761) (lf 3178761))) (node (node (lf 29138736029701) (lf 1135014320964337722) (lf 29138736029701) (lf 29138736029701)) (node (lf 1597507) (lf 1116992771199516712) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1044928579018416170) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 1098959680724205588) (lf 3359035) (lf 3359035))) (node (node (lf 14698111115) (lf 1116978477548142608) (lf 14698111115) (lf 14698111115)) (node (lf 99740291179273090748661770) (lf 1080977167783411756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 990902975072010314) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 129754317914162) (lf 3178857) (lf 3178857)))) (node (node (node (lf 565253) (lf 981891931351760920) (lf 1099008065007419466) (lf 565253)) (node (lf 32438747488267) (lf 7896107267041817853976) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106505241) (lf 1117015867252473942) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 990866690986672136) (lf 2072701) (lf 2072701))) (node (node (lf 42334217707533) (lf 15033720876) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 1008916278163341340) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 765693306889125908) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 7748542315054057996300) (lf 3326229) (lf 3326229))) (node (node (lf 12147957909) (lf 136352529055820) (lf 12147957909) (lf 12147957909)) (node (lf 13490495621) (lf 138546787221544) (lf 13490495621) (lf 13490495621)) (node (lf 16846266603) (lf 1099000916571226162) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 1044926379994841126) (lf 3260743) (lf 3260743))) (node (node (lf 14832345243) (lf 131948911886352) (lf 14832345243) (lf 14832345243)) (node (lf 1695823) (lf 1008906384169156660) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 1098993765584724050) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342709) (lf 9003001997752602951730) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10134560903) (lf 900809546141335580) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 1008923974476415000) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410684874907) (lf 74773166489608) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484317) (lf 1098953083654438920) (lf 16980484317) (lf 16980484317))) (node (node (lf 5301985295) (lf 927848737299611694) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 1117015863360159772) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 990873288258060308) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8560036929110215540756) (lf 3473695) (lf 3473695))) (node (node (lf 12282159239) (lf 123159933378650) (lf 12282159239) (lf 12282159239)) (node (lf 7896134315035445444742) (lf 95662612267052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554573168868) (lf 891820484734795844) (lf 138554573168868) (lf 138554573168868)) (node (lf 3539279) (lf 801734195918815274) (lf 3539279) (lf 3539279))) (node (node (lf 1826971) (lf 131948912148496) (lf 1826971) (lf 1826971)) (node (lf 16107962574) (lf 1008919578308886580) (lf 16107962574) (lf 16107962574)) (node (lf 16980549861) (lf 1099000919389798492) (lf 16980549861) (lf 16980549861)) (node (lf 3383707) (lf 111056580591672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869319544422404) (lf 107214463729704) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32439150206995) (lf 123155771621404) (lf 32439150206995) (lf 32439150206995)) (node (lf 123709890977949) (lf 1044957718224109576) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 1062940780920094732) (lf 1958111) (lf 1958111))) (node (node (lf 1812111379) (lf 1080962877555081268) (lf 1812111379) (lf 1812111379)) (node (lf 16845856947) (lf 900815587817930792) (lf 16845856947) (lf 16845856947)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 909808493555810324) (lf 3359023) (lf 3359023))) (node (node (lf 84122707067016) (lf 810731499300257808) (lf 84122707067016) (lf 84122707067016)) (node (lf 13490512069) (lf 1116994970222805036) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 909835982755938374) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 1062957275608023082) (lf 3359067) (lf 3359067))) (node (node (lf 1315106070263595048) (lf 9150287705672744402968) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 16443482323) (lf 981894675969966152) (lf 16443482323) (lf 16443482323)) (node (lf 9150697582724241866934) (lf 6272559592575707807752) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 107214463729680) (lf 7453376426261984362564) (lf 107214463729680) (lf 107214463729680)))))))
set_option maxRecDepth 524288 in
private def p31338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133c25c84b5217a3fc41998e3d00621a447ef83250462156c79d84ef009e42947e683790e8e1a2c3778213057a1a34101829d055e0a947808fe11f311a361bc86e70d1a1e8435d455ba14a0ccc71e8231006242f47f884cf097212d47e6855b0d2e080c14e82af054a3c047cc810d05320a5c17d81631ede428c74d80470382060c0a24697866638f47e6837900621a447ef8325099e1a5a2adc3331c7a3f341bc8509217a13a401886911fbe0c9426784b709621ce4036836306ca0f2c1e9855b0d2f1bac34b87350671156e1998e3d046200c485e8ff1099e12e425a84b31aa2080c14e82af054a156c7808f990caa043414b82c90d011ce61998e3d1f9a0de401886911fbe0c9426787470d161ce23a3c72d06711ce61998e3d1fae014428483931f9a0de485e84e900621a447ef83250e7241ac1df859b07b91aee277822b009e084486385168d27097413a46918d2212dc259869306463f5c1e283ac8d271a4c86046a98eda1f7c36046938d220ccc71e83790d261cb43458739096e12cc85a83ac8d27133c19c4691866638f426780a91d3600b48528fcd06420de419c83331c7a02a474d802d01663dbc12c84cf0e6a1a5c37584ad84620802199d0c1217a3fc435485a31f3216847f284ad09561a4c04a801f001e133c25b84b51aa20cc48588feb0d76429c199872d0d161d1c3488e9b015202940518fdf0742113c1fd841b03820acc38e810a8d2342c47f586930d760cc434890b6a16342f47f886a90b423f94349801f096e12d48588fdf0152116474d83fb0072107485e8ff10b423f9422c84ad0952133c25b84b307520efc1e28fd706d60ce41a690bfa0ea1cb2858c69321623a6c00781c701a142de85e850909d142c619890bd0a120ed434884e88d770ee41d990b68d531aa47f784e51f9a1a4c35d8e9b07723fac854c59b0def197c2af46bb801e02a47ef80d10766071c7f546a99fde13947e683210d26025400b800f099e12dc2588d51214e42e4396868b0e8e1e543488e9b0152029405180a71fbe3dbc29d84af073e0efc2768fd706ca1c740444691899e42f47f8869309ca3f3485390b90e6a1a5c37587310d221aa4864801f002e12e425a90bf1fbe1aec7b790a904060a7415290b11f311aee39a86970dd61cb434586f709ca3f3404a8017097212c485182590a76089412186bb1e7542fe04a801f001e354405980b1015a3dbc12c80c5212e08140d28f01053a42740a250b986420cca849c4b709620e1c1b046bb84ba086a349d0bd1fe242fc35d869321811aee25c84b7055e0a947808f99008604340144693a17242f47f884b709664334372868b0ec21a4c02080431d363c041da83b91fbe3fac84983ae8d27433437586970e6a1ba434986bb007e0c8485f84cf097212dc01480fd218a3c0419c812906ce059c04550c581fa1bac34b87350dca1a2c3b08321217a3fc4267810d021e3e647f285a307da0ce420e90c4a19b00fc85f84cf040608148548f6f04b23a6c865c041019542e601f8321217e42f47f884cf217201040218e9b1e020abc84d87350d2e1bac84b820304b242a47b750b9807e42fc85e8ff1099e12e425b802906761ccc39a86930d2e1aec37590b91ede42a410182af219542e601f90cd01fa096474d90b91e02031c15781a502554336102909721970a94780810d1f310cee190833aa18b12dc258836706d60d8c7eb50bfa17e00dc8628e9aa193139401f8fcca187031c0db81e6a17f42fc86150c784ba15fc13a50c580be01740068d51018e06f40f350c380c23cec02f805d003242f47f884cf097212d46a8822504060a741528f9905320bf40f350bf80c63f5c85f90c1a14a3f3285fc6eb0d2e1cd419184cf06d60ce285ec4e31fdd42ae85586f6a177011c85cc1c1018d42a625c84b1044a42a2853c367214d42de7ef80a91d3542d61df83c51fae13b40288350a16717f40b182d0a1630bec14c50a7a14e42be7f684dd1fdd429e00b800f06f2429a84fc0a5213d42b63a390ab8f961cb2854cf3b04ca086a853c08d1c7942962728feea14700e412c90a189b6080284fc017001e028c045909d82f6079a84dc4d7007a0cea84cc1030255425e26c82af040942562fe8163086d424e22784591fca424619385a102060fba847c0f90fa21f4c357508d8dd2422e3d386baa11307643c087d30db5421e30a8680a10b01241a14613829a179c0bc861321071b1c3c987c8812718bc2334091812600340485081865a153405983ac82170514084c10b0212079a839d0730ddd41fe24f857b079d3f3e0f982b71f9d41f62d18286a0f71bd43a0c7910e8141e633985890fba1f7c3d450778f961d1a83ac68b0e7141ce3e5879ea0e31f2c37b506f8e761d2238ec15903cd1a6e34d871ca0db1a4c3b3506b89da0d42834c68d0f41419627090648e171a4c385473b8d1a1cea833c74b0f821d92378c7cd0de14196194838b0685418e2ce852ca0c31f2c37746b38f621aca82fc15d02c200a22afc55f0966156a0adc15f02b600a282ec15502a600a282dc0bf07754166036821ca0af1c7c3ef87ce9fc3043414b426f83de09bc1284fcf821a16c414b4fc99f923f3c1da8fe09f930edc1dc8fc8a0ab3f8c1da8fd2a0a70dac1bc83751c994146306817314a50cd61908334a09f00c401d80371bd9410e76683b92085) (ReplayFast.packedGroup 6 0x1e1e020868a84c30c7413043a3864a0e8a1a6c32306990d4e191835285870c6c1614263863a098a1cfc325073d0b1618d82c485eb0c6417a433786420cda395c03d06690fb619383ec869f0c8c1a7435186460d421aac32306a90fa619383e887d70c9c1f544538926114a22bc49308ad0f0624b83c08d971cac36547278e561c9a383c72b0e0d1b2639586c88d6f1cac35b41d98f26076236ac7930da91d4e3c987528ebb1e4c3ae47298f261e1a35ac7930d691b1e3c986c680171ca400546ed8e521bb2355c7290d551a9e39486a68e1f1ca438746958f221a523b4c7910ed11e9e3d887ae8eb71ec43ad47038f621c0a02dc7c700b51c463e387108edf1f1c3b747458f8e1d123cec7d30fa11e063e987808ea31f4c3a847218fa61c8237ec7d30df91e563ef87948d331f7c34c477f8fbe1dfa3b6c7df0ed91d563ef87548e3f1f7c38f47138fbe1c4a3cdc7a70f751e3e3d3878e8ef71e9c3bd471b8f4e1c6a0c8c7c103211e363e0878c8e971f043a547778f9a1dda370c7cb0dc11a263e586888ec31f2c3b046738fc619ca3ccc7e10ce51e5e3f286728f2b1f7433944af8f3212ba371c797095d1b863ca84ae8dbf1e7425746dd8f3612ba0ecc6e103b11b6636f81d88d971b8c0ec469d8dba076234cc6d903b10646365819080b71a7402d400b8d32002a34ac69500151a3e347800a8d131a2400542f386320bca17bc31905ed0be618c82f888ab124c22a442b892a10aa216c49508590f0e24b83c2873b0c941ce43a1864a0e821f7c32707dd451e0f89146a27f126c89f40938936024a88ac1ef2229447e0f8911ea1eb14ec87a46ff865a1bfa862c32d2189433e2dd90cea1370c8484d509380c6424a835c31920d5430619690c08d2f0c8c34b473986521ce2842c329210942be24d90ae879f127c1e7425183e2094212ac1f104a9094e0f8825286870ca41a144638936118a1d8c32d07610eae19683aa87530cb41d4421d83de087210cc1ef0431087e0f7821e84af07c412b426f815609ba149c1f305250a5e0f9829687f70cbc1fd421783de085a1b1c32b06c510ee24e843a8873127421c4437893a10da14dc1f305350a560f98294853307cc14c436586560d921b0c32b06c10d76195835c86bf0cac1af43ad865a0eb21d7c32d075d10ce24e8432886b127421a446b893611aa233c49b08cd119624d846488d3126c234513b865644ea885c1f12215425624e90948ddf07cc3775165809241928b1c043222e05128b0c4df0bc11b163e386c4a2bf416410e84fb07251b6e36d81d8a2bb00f419c515ba1ca0ce28acc1032245455e26f852b22ab12f42f047718f261dc238bc7c70e2d454e03281e6a2a3452c2e2514f8b8a453619c914b8e6a1ef28a4c1012245451e13380ab04a9451635e87bca287140c27d8618a28315442a984cca27f067c049513d80c201b41c9513b80da14141b240e581ca0384014433986420ce289cc4bf003a086a89bc5f3226b055c16844a1890e1282899c189035d44c626e852e8daf1cac36b512f89f614ba2b5c56d0ad61332896c15705991f163e387c4a25713ec295512980c2449e0218088a24b19d43305123864200f409490e5067144861978329082d447e196854d0999447624c84a08df71ca437d511b802a00740445119a226445288bc01901114456030821ca227140c27f8680a22313b4028851900fe1e94352c7910d49443e0f784fb0431443606a8262a21715340598256a2131a0c2df8644a20b134c28c42418132090280bc5790aea1332801c41f08952e0604c824495870e4c1e5836493a3274455b80bb170127ae884901706e6400a4c2c985158627ac2218bfd13a602fc5c24ac3888210fc5618b8d018230124c2d105130a10f451e8981017e2882884c37906da40a256dc443181927ae56d8ba7017627aa883c441087e304a4c2c9f9130a02ec512510593fe263405d8a2a9ce739cc0b9816d1cd539ce74d816b1ce5440e5f98beb21ba2fda880c2db14a543fe7688ec307663ac287ec37909a60ce287dce1f1dca05b47b750f98cea187280dc3b7076a406a87bc1db02fd43d605082448e6b1e4439a50f383b6060a878c10300760abc84b908d02511af63c886bca1df164c34050ed83e60554088821d097a0a5a3b3c4d90ece1d843d387cb0dd21edc10190eb85d21712874c4e30cb61782873c321077206ac84d86bb21cb1cdc35fc7290d7d438e25d84bd0c79438625984b50c7941662829058a1bf137427d80d0a1bb1a14311846f0c8e161c86dc7d10fa61eaa86cc0d10d01435e195849f093a0d9286ac271015a03a41d650d38142090a384c7cb0e113cde11682231e6d434626c9020a19f04641fd42c186360b02866c033066d4326195806701d20d92862c0a907551bfe0cb819507551b3e3ef86fe8c5b1f4c367462b82b2060a068c62d0c561332066c0cd001e034210dc1ef0435430605483aca0b307bc82c50bd8a920eb41d480210c66133285bc4df0baa14aa85ac1d301ed42c60c58456a15f18cc1fb8466a14f13742a08558a14b055c0c1506b8c52063c17b4fe18c7215ac34047a1893212242504747893618ec340473980960d0a377c5bb02320a5a35dc2a7020204aa350c4d504051a5e279805906a51a4603e868d8dce1f34350468b87220232199c333215d156e02080c88667)) (q (ReplayFast.packedGroup 6 0x41a403f82e122094a468388244a51f12ec2ae526184a64984128528d89761552945c4b1097615628fac14d23ea4a268418176a50f166c1ef528580a201fa941c03b02d608b490752818986178293fd1930a2949f601f927ba356080a93cd1ab040149de8c98516a4e349c46105275801a0d0a939c53b073d49c66158441149d49be25d83aca4cb13441539264a4db0d4c1f6926ba0da1cfa8cac4d5232a1a82934c68d0401499e17b90f4a4cb168c92352638a0a01b410f523d80760aa40b5923ca4c312ec00b821ea4bf13841c58738a4bb022c92dc017019149660b9807ea4af16741ec5255878a4202929c4ed069949460318362a49f028429d83a0a49b16642af524b89ce4926022838d0685491e30385c4a48b04642dd829aa48715042aa5145808a0d0a875c5a302024514143870d0e121af43db90eb0251451616e82df025245142e240c581320312920c377067148fe0538250a47b04a484686a0a4770dcc276805106a548e601d923782524234101523586d613b48825233807e4802918c4f906c548be2d4810707d948b60b78128a4570814914c5c5244f1e6c3745065808a4192912c5a30b89488e206911ca44304fc0c0521f80c2085a902c4412409487618c86250f29486e01f90b9232f440c10045b98b72465a90cc6250c8d485e05e81eb036148562739084a333037c8cc521386ea4412908c031045a1364155920f80fe1a34101520d834218ec233520b8baa186a904c1890c4a0bda903c5fb05a90b0e2f58151058548160a685e70855480e38b8722a403136c19c51ff8ac6161a8fece4302da3c128fdc2e1029617a416151f987fe11aa883d1071ff2182c82651078c0e18347fe4adb95b629a4521843d14bd2b6e8838adb187d47de5d78b890886289a8b8c50d22e110ee0b1843aa3eb179c308503ba1fe406c81d4113822e044c0f35039a0723b341da9018a3e70fc42195043a08640528f8c3910a61469e03a91a6a3df0a8c77251d382a2474a8cfc54304a91d160f58685017a1d12299c795233d14c629884b10a6542d60f586b50daa42d28f6c133027a00a28d1d1a301ed47ae1f88436a3d3013c10951e78a96095a8f2c11d03d206ba8f1c6230c8d47868e281aea3bf010c0454193859a17dc14c4135832604d40e4506b84f241aa8eec7b30b0d476e0868292a3b3058c21c51d782b210e28eac32f065a11928e9c5eb0581474604591cf803205128e6d1750359472e34281eb017643528c5d18b0eb14726365875ea38f1f6c0d851c58daa1c92589c1890c4a2c4c0d851c38d7a1be28e0c6950df146fe3358646a37b41a439751bb808643f401451b9a1fa02228dbc50106c546d61f28416a3671ca40c5862303b2108c22a51b182ae06028d7c1ed00e603e28d6c0d701ed46ae8818338a353158c06b90d4832b064c0ca8028a34f052c0bc51a58a1e01dc2c287b501f50b1e0f382c704e1468e35986d8a3431e043ab519f8f52161a8cec5f50d01466e1cb91998ad20f028cbc5b50d0109862b48260a32b14648c9d0690dcd1d1606a856521a90df63a2837ca323035407b518f8312189417c471d8a86094a09bc49d0e3904be09b812f0051463611b82f8a3171dbc216517f82720612881c6ed0e6d416e36786ac97ef18a41cb845697df056c1694beb81be0f0a5ecc63b08d52f363ce86469783158c8bf4bb7808e0322148c63503320a441834b718d0a11d40c58623072e191c88184569627191c3edc6d70fb52abe0d889cba2be03da37ec15705a5162e030821a81e72fbc0798315155e0c345e0818916e2162c58983d717b2272c5e680c103d601dc07d86af0c5a45dc0d840f381e62fda12dc4fb043503ce589858b17b2272c1eb8bcd07aa2f8c06b80f3155e01dc1858b71178202fc07a86af0dfa096c11b8bb681e701dc23a81eb017a03cc357862d0ea206c40c3818b03122fac5e0863b16e2416c1ca847b08d103c68af80f0a30f065c23451858ac60f028bcc62308ad440e39487d8a12f196c20d4bf3827207223a9c1a10c7611a22c5d0970ea646145898bf3179a143c5ec8b71018216143d986b5139607ac8bc45858b1619942c2475397de2f6484b8bcd16262fcc2878bf70d0a162c3d987530f561e748c38aaf22ee191c3359103231311fc88e518797e62fdc34284750c8e1884335862522062f040d08b7101820eec1ca846908f62fba84bd09717dd461618a8aaea12f128484b51838c8e19ac2c35181891644728bfc0d7078145f60c481b0a2f718bc234517980ee03ea8bbc46d223945d631686c2a2e743f404651718ac616228b7c7550d5945b62b48262a2d713ec88a516981f21ed42c45167836203ec8afc6b30da544668368732a22307840c1510d8e6a1b7287ec05d00be079a876c6950db9439e26e852aa16b42d40d850df83b21e5a5dbc273176d435607b85870f6b1adc3da50d3802e0222866c4d7229d430e1ab8438a17b188c3d750b181ae03e284bd11d08f60f441eb8be317b22fcc2b191028fcb04642dd82988d8b1f5436281788fc7011c86147e183de457a3efc37322211f760f791188ecf0aac3b347d3865a4352309c4410c25128624c84a08fa300cc87e47cd863a44323e5c15721d91f1e0f790de8f830c8486647bb807a439a3d8c53b21a51ebe24990b08f2700ec84b4791865a42f235dc03d0d75) (ReplayFast.packedGroup 6 0x37fe24c849f193f15fc1ef4c8f83c6102c0c0426181be0982639c1e318e60602642c499093e0f6a639c13f1aaa126424e8be50932127433e861d187e0b945a347d5a1ca04923dec4470edf1ddc397476d838603323b4c25f1bc51d9e21e8b468e1b0de41b98d6d1b120d7c1ae800d09620d0a36fc10f07f51b16289857f0aad1a562208be48b4f1bb4101442d865e433a1a0c2af04050b0e64f913b191d097e24d849f035315041d441a780c60d7a0a7c4a30671036e2d38625051102e61ba84d30c1a08a428c405b89a2491a02ac05b0b4200ac26c80db029e0abc12f827700aa09643c986e50dd61ba483887610d7a1e6c1f790990b8e17140d381ab0d06188c32387d90f9e1ca438f926708ad015601580db00b613640a782af0b42011419380b90f2643c437286eb0dd21d8435e879b07de0fb484c85c70b8a124c0a681a9034e06ac341862309e2179c32387d50fb21dbc394842d08ae026c34a805518e6076205cc25f0056036c02d814f055e02e42d0833f0682011400786c505864ba471146c589b21bac3de85c70c7e15749748c848587168435e87690dbd097e01580db00b613640a782af0172168419f8341008a012c007825f04b20b0c36285c50f6e1ef43b086bd0dbf0fb484c8129034a030421f89d08d8b136415785a107ca105427886eb0e1a1ef42e3863f0d8a15741448c8505e2095a362ce3325ce3872278c6bd0ed204a422083ec858738c4711825705e20a2438487b70b8e18fc2ae8e5c84bf00ac26c82af0b4201143c990f10dca1bac37490610e121d8435e879b07de0fb484c85c70b8a124c0a681a9034e188c34185e7088238c4144828706320b8430981790d821c4c38f876d0d321e54161918f085a097c2788225095f0164108414f81720d04022804b25ae383a06dc04b008a02e4081805b01b6168426c802b001e012c0228103020e38040a782050dd21e6c26c85c51c16182c701414f84b24ba46ff40b980b6168419f8341008a012c01580110a6a12ec26180b9020e040c70084d9029e1b9437490710f36382c25785c50c02181c2978e0c895f0a7414c82f105f637fc1a5c2591701053e26c84ae8173016c0a785a1067e0114025802b001a02e470484d901360d2c37284af81b612ba1a5c4bb0a6a0c9c3b086e10d120fb420e834b1c0d12be1028e0f04b2150c6ff40b98172016a0a4c59b0abd02e605c84d9055e01140a784bb0a6a168419f834100560c9c3b587bf0dbe0fb42e28601029213b41a584af0f2609642978e630a863892257c4bb0dca1a2404d8e552262394a0a4c33f001a12ec20e8363008a393c2a18e2104b2393422090f0817300ac26c82af0a6a168419386bf0dda42640948793040606a40d582590172002c0a48767095e1e6c83685c70b8a0fbc1f686230d060ba422086c50c8d1d9e25d8341008a1d9c7134e2984ca086a713ce3f1c3e4b9c72147678b420cfc022802b001a05bc3b383ed083a0d2c1b18e4c9c37026c1db929e829f012c0228541029e040c707414f89b20034015804b008a0cfc0a785a10a8215346428535064e1b94370876109760fb420e83631c4e393c04c834b0d113216102869d84b2389a2d2c2a5055e38020a7c2af01b70aac701405b808a399c022805b1cae012c7088103190a321c1a0802b002600440078329064e0f942a083af089e1a74838876107de4adc1f584ab0b3e38d426692eb25e638a404c8b8104861a2417880db1c36053c14c8e65053a4b6c37586bd025606a40d381d90e4a169234ec04500963844081802b25b21ae4094869d1cbd016e022804b1c22040c19f83410056003473392f5041e398402d8e5f1cca4b1435c92f6a58b026c08183270ec21a2470d92dd094a4b1296ec103041e398496e82050dd61af497bc1290d3b05bc722420f8136040c0d583b708a204ac35c90770ec20e8425583ee80b7040c26a809b190a321c19392dd25ce4b6c71486e50dd614ec83886890d7a2e043d8812b0252036c0d481a70292076434e87250b4a1b8410784ed00b516962d285a905ed4bd6022804b25b23842962c3ed083a107c9624e1b89f613e470d80591ca14bce12c8e671c52150c97452f189f20d82107c53b20e21a24370820f0f61381e1b18e06a5df001c1a952eda4d60fa2975c54325ce483412b52e985f6095a973c65f25c14b963038444a5c718bc23152e18a86157296fc5430ab1467e132919ea5bb096495685431c514b6e26a820525b30aa472252d78b36156296ac54107594b4e3038512a5a3095425d821aa59f15341d74105a326080204bc327020a025c34452cd89da0dcc0288350a5970dcc81552c989de47a2963c4ed06e61462962c3631ca14b0e3b592c18d7e04a221dc5fd08754afe25984b1078a0d8400b83aca57b00fc10252bb806e00c46f952b98de21b9a876c0630f0d08362218ade8417082c10690ec813b196c04e52b7820e16a41f7409d89c615042ae4053813a014c00551c1814247043d852b5870a14a2886c4ef22194ace008801f01954ac600b80caa55f0694066525d80824972956c65f0ab94aae24a83eca55312d4261855ca54f18242e252a58022006404552a380224a8600f80c8a53f11441d042c582a20b1294ec4ed0a2d4a6e0818128a533080c8818336a52f0aac1015295a0ea1cb419c5293846600cc39b872f0d4e))) (q (q (ReplayFast.packedGroup 6 0x345468b8d1b1a3a134c01c845106ea394c396872f20ee1d848348e1b256e129c2558d091a460fa42d882b7083e344c874913b0c0233b411291048e4f101c20787690513126424d8da91bb636f46bc83b508a23092092c2890e4e32c409282591a42378c3b4c54309c6196c71341258ed235d43938cb100720a2409284db18fe33942068dd71b92379c70e8e4d24361cdc37692bd05c6355263fcc7f0ed235d426d8727196200e4092811d1c0e1bac6e487351c9a0ce263fc7691aea136c8758ce5222e34dc3b48d750e4e32c401c8289024a126424d83ff1b7237240818e4d02da0ce463f872d0ec20fac20f8c0f070e363a88bcd3709361c9c87581df0392126456e50eb9a6e1da46ba8727196200e4144840d1bae37246f38e4d066a1ccc84dc78f08f1398688c92b69c0f136c95e4d37851234dc6eb8dc9024a10349334e018022445a69bc7691aea1c9c65880391c02381c1da83350e6e1afc144849d093611446dc832f219e101c69b8ce5020206ac151812a9c470ae40a24e018ed2426c6ba47278e4e37226d2c49b093e4312393c7271bae071c3938e011bad1c9e144812502ce126c24f8de71cc21cb43b08727251e369420380471b72107c8758d8f1c460512947c1250382499e672816f1aa91c9e6f38e610e5a1d8409281671b4a011c39390eb232f07040a250eb85720a22393c289080e36e407e810d0e4d39863b48d751c9a382601f83349bcf1da46ba83b31c0d369624d846d0ed2104c24e82890b5e0fec00c812519ca05b463f8041189b059c044476985123724092840f19ca05b49258c7e86a3016427983508e4f34dc2d483ec85131c9c6ba82890ed236941da8cb10766375c3b687271aea127c24c83db1c120d9c6f384d7024a313424e84910936339420b9121007a0f9486783391a6e1cb439b87330e121e6c02947278e4e378a3c1c38d07b51c9e24f82890936398465890c51b4a13949248c7f0f061c9c6eb4e618ed236941db8de31bae1394924872718fd1e0e0928dc91c1205b42288ce5080a36e2393c125081637240b68ce48513036c0928499093a37242208c2081b7126433e86171855014e2d186bf09ae0c8415386bb0202171c2e281e90316036c144828708e611540a587830f121c5c39386cb23f6014c8c74e09824a126433e849b1b92185c6218c738932127424d844118750d2603190d6841f127424f8e60824b382463981e31bc60494658820f09c60d246ba90850806103c6dc8dc902fe107c93343498692426e7268dc886933724198820f1bc61da46d28e0918e6078c24e849b069233940bf803d21360cbc86783ff1a6e375c08083b30e561cdc35f82a30251426e2718db90826107c32c8d8f00c64a3c86b4349841e1da46d28c7303c6127433e849f081a101c6eb8db90766114420f803f1b1e0cd489d92c0841f04946588de30932126c1078dd70692070c5f1c65f091d0d266f3820f1bae0d246ba84d7093a126c67282af17c60cbc8678d371b9204048918e4d9c9a0da46c74be3841e375c20b83499bc6102c1fe929f1b71083e0928cb11bc638240f1820f1aea13948428349071a05fa1a4cde3041e35d42728125196242146e48c73080a36e420f837f1b1d083e23687691b4a382424c83310766083c09f8bd51bce0a9469b8e250821083e6ba8de7093a126c6728419007a426c19790cf0e6e34dc35f8101054e04a2092c20f21d635d401c87691b4a2f8c6eb83b701360c94639849d0936465c6dc832f219e101c69b8ce51b9204040d581250d72422c3448733066a39341a48d8ea32f2f8c8758d7500721da46d28dd7076e31cc0f1849d0cfa127c22891971b92107c6c7913b1c9a0cd4960c72d0ec24adc69b82d31f9d465e1f28412a1d7382463981e3093a127c201840f1b7237240bf841f1b1e3986031838306bd2f8e2068e0903c60602107cde3041e2f8c6eb4e53876a0cea5f1ce531bce1da46d2809b1c1231cc33e813f081610046ba8db91b92185c1da803909ae0cec3968be307ce43aa5f1c49f18e6107c6c787610b421da46d2832507de1a2402690d709d61b846aa839b0c160aac5f14e539bce127424d8ce5006a465c960832f219e0ff47298d371aea0404730909aa583379c6729197006a36e4081929f1aea426c39b86bf055e04a294fce0918e6078c2728dc902fe107c8a292678706363a8cbc7691b4a38240f183b51aea1394924817e841f083c01a803919ca465c6ba420f9bce382424e867d0936083c8cb92671b720cbc8678d37027e372430b82a501e6182c6aa526788da491e1f28410a32f1da46d283b7080a36e422890eb8932126c612420f8ed2369424e849b19ca06ac8cb8d7506521364157820f025a36e484590cf0dd234dc10190eb1aa9465e0d587691b4a0edc3dd909b1a6e1cdc71286bf1b72040c09250f1893a126c24f83ab0752007c26183fa9cc34b0439b43b18936127c059854d0761395e2d882989cab18fc2474e53893a126c86784011a6e0a9c6724e4d893a127c1b3837706be018c63f4e098932293c6f1825f1b4a126424f8e09072e2962713c59b0aad389624e849b0859388e00f8019021a435c69b84bb256e0ec42288da49c4300fc8cb833a9c3b0ee419d4e098932126c5304c73893e12746398a570936297452683971c0f1da46d24e018932126c247865f1bc5) (ReplayFast.packedGroup 6 0x1cba06dc0db021e189c2f2820e9847107c6a347c186f21f02248c1a51ca90846277804f04560842107c037024a083c64184910e6e1bb4256c4d50959083e6d4820f0e5a12425f1c4d504011246092840b1af2134c248420f9846026c19284011b7a30f410780610d12041c69c81e30cfa0b4c7e78be2987b0134107c1251ab2010c2008dbd224e059c6e7860d011a0d9c1c683871af2364c269820f0e661dec8014c359b2644ec6814c238572356414e84011b7a04946f584d10b4218249148cc08bcb189c06d810f006e103420581251af2135412c84910e6e1bb42f28be39ab2049433e8deb0c32182415580f28dbb0de49494627821e036c24c849b038a2f8a2f2c1e30cfa0a74350822f044a08c46858cf118c20acc030826505a2085a248c499093e0ce41cdc36707b50a261ba914e841f0ed41ba8336821f036c66a810f19ba0a246668125076a0dac24c849d041e181c67583ff19b2107c610420f999a00e409284d3066e1cbc834820f0932127c64f85128513049433e840919d6337430b860707fa308c20f8cd8821f33440878ccd19d213941bf849d093e49d41af410f99aa0ed401c812509a60cec39790690e5a41dc39a8cd1186a036c087849f093a44ec65e809b064a083c624849105121b741cf86270736146428b86870ac6179261ac49d093e0d9c1bc835f00c6314a2f2c72f20d21cb483085190bca1e5c3ae83c301ba037c108439b84523322144c3b5021e0e6c24c849f1839043e24c849b021e33341da8c24821f049424c867d09361024675861719ba181c62140db8512036c670810f19a9083e24e849f09de13b465e913b19a1043e1db8ceb024a126433e8cdd0c2e181c61540db851230d4087820f187a0edc06d4c3d85120494609cc3d198a374a107c1251b5a304c10786071b39304e33e8616841f04946ce84051b323394609837b06de31b41078d80982712646094ce5893212741bf8d81083e30fa63fc49d093e13bc2768cf72276360261cd1c907812fee24e849f09de13b413dccf522763582087cc350512049424e867d093e185c0878d651afa35b4303827b19ca33d45fd8451187235a41b3836f18fe358425e835c97f733d40f1849d0cfa126c4b38411219e34ac16a8bfb057e350a61cc4ef0c0e134419284511ad231fc61c859f0dc641a467ec2250a3133966be8d6d0c0e1344192849d0936127c89d8d6109da33942288d69065e433c63f8d2b1872167c37087b7054a1712672c1e3093a19f424d89670822433c63f84bd05a2445213dc1251afa35b4303809b064a19f430b8499093a127c632802d06f609ec67a913b0726304a13dcd6d06f635f430384d1093a126c277822b009e14643cf87a320c21a243cd92c908220cbc8678c7f1a56167c13d85c4821f19f41448617186a0494672810f187b18243038d50821f00e42698e1d0e5e41a461e810e99db127424f8cfd22763622672c12519ca13bc2768c2899cb04946e9803909a6387439790690cfa185c0878cc58c1a357261ec4d3095213bc2768c29082200e424e849b093e0cbc8678e1d0e661e6c2e28c3d22760a946964c3d854a33ba614c49d093e341c89d8d96821f0ee401c84d30642126c0878dad1c3a1cb483b8c3d0dc230a461cc499093e0e6c61c4c7f893a126c36f4c3d893a126c255859f1c361b7c6e0410f8072134c70e87330f36043c20846c5821a0a62087c4d3093a126c19790cf021e0fec2cf84c3096a17042e2863f054a34e469983750d8930d61448125093a126c6d08ddf0136134463f8c351ae230f46da832f219e34d46e285a306ea181c152914e987b3684144809b024a377c63f9247186b04946ef84d10cfa10146da86171b8a181c61a837b06de31ec1078d8a986b1c9c1928499093a126c24f8c23083e362c89d820f19fe31ec027822b0a321e7c34483e71885308e24e849b093e30f461a8397184531fe3938001000600e40168d7118f610141078db51b8a362c2d0841f06de49b2393c49d093e13bc2768cff2276362a37dc5430aad0a2605b812503be0a246708cd5039233a463f8727198a100c66684d30072387437d872c998b338466c84510932126c5d44727876e0a74672876109aa00dc66086eb0e6a0cec6668403056a33643938cc499cb0a743728cc189aa00dc1024c7f851233a4271865b04b24b84660472788a24ada37dc65b0ec241dc1db83170df633642288e1b256e14ec66282fb19811bee32d84e30cf212740ef849b065e433c20185af060e333466e90e903e2150c269803906760dd430084cd0aae1cbc275857f069741a42894289881e101c1448125081e101c3938c7f01321bec6e28db51b4235c4193853b09a600e41da833b0e5a1cdc8388761069632c469a81070b520fb400586e1083e013427590d71b151bee092840f080e1c9c63f80990cfa1bec6cc8d9d1aca134c01c83b906761cb439b876119ca12ac6768d2f0b620adc684c61d21d133b62038d99064e367424e849f020e0fb4005841f009a36041af913b19ee013c1c38c6c99cb1d84838832701320d2c6588d2f020e16a41f6800b0dc2107c02684eb21ae360237dc53b19ca35a42288e1b0e9e1d3437d906d256e34ac658834b85e20d2a672c53b076e134c01c833b0e5a1cdc83b86ed1c36428c1178d4c996316c408682b7053131fe24e849f1a1e)) (q (ReplayFast.packedGroup 6 0x3b541da901ca4db045493651c78316471c8f15275a056397472783691c9140ae815900706e24062815c36d06ee40aa2d2c5a51c220a8c71a41cba4ea11a20dac2fb057506ce0d981cb036949ee01d8200a47b0e441f051bd8612095a728d1bd2171392e034821c9c8f029491e47c98fca0b523e1c06d04351b1e277821120e6145a0c8ce5b20a6391a08fce511cca0dac725409f8b7e1a0c06b849703da18443e487c30d8e1d740ec921d0f2a05dc0bc83c101fe027c311811d023e01c40c8868ea4eb06840cb8316a4db0bf414c526781823b0e1cb8ec2a1bf17a40a590dea4b7003492d524785ce2b9a920c441174548f60de80c6a2bb011c8ae52378dea1d0434b522d879601b41b0437d86fa1d62914c72d20ea0d4a913c30104ad484e17082e915d1483e0868296a3eb2ba457d82e1140547660e380cca393123406651a786e60de4803519b8c1241228cbc48907bd45760e092a10289454e08983faa29f0e2403192f0a22f0e4404847c58f8a1eb2875c7350f8140fe810903f076a3b62690c03306f2013c1088d2100f943061e390c0a19f018c1b04e55820241f2729c01704a9393622091f49c5300f47294d2d89a634b270ec2a92505379e0f691a69b1713d46c54c7b822a31ea1f7c4d507dd359601d8d648f7f138c3df4de38072394a07ec4d301f902e627780b89bbf00e470e4dd781be466a5fbc18f17ed12b601884ac9b9300fc95d47d186421f423e0c4d30f81371626b92409aab134c01f8d549b7317f48ec4db589ea13dc3404da189f638a2160c5e9058136760cb846686bf01ac1af4d8f83b607226c5c53d09ba1332687c4fd06c133b603381e6995b32b415282a31e2932b677982af1f65326e64d8fc3055e3bda64dc2a505463c9263fd113043a05548a94c7b83be20f62dc8298907720ec41e84cc98db09e41584ac98ae613322c3c6850b0d297606b85630785295e058845d075d2936053825693f3177430f49cb81ae272c8be425fa0ea1b841cc92cc81fb0dac8ae407b83be126c28480fd0806295c03d8ca91b62036c08d8409039237140d589f91b3a097c6e749f988a20edc564407b81fa100c52e807b081236d203dcc35083e0a2461a80fd14ae0dbc52e84e703c612740ef8409081e33940e48a4d00f649240bf8c7b02da27e2526cce503c61274924817f18f605b4526407b995a00d405e807b249231ea03dc05102da0d4c67f807a94bb30d452b80fd093212740ef849b08da297420f840f0392297c61084711875297e24c849d15b129762368a5701fa100c27381df0a12329406d811b0392046c0d581e3093249240bf8ced18e1295e07e8c35080631fc52b8ce11b79295e27384030812103c52b8ce51b4a107c924840f03c6126424e817f14ba31b40b68a5e94bb126424e849b08a230ea52bcce51b4a078c24e849b093e36d46d0841f249205fc63d816d149a29741cb8a5698ff33846e74c4d8ec20fb2624c41f245d03f66708d59186a03f461e8ce11b9e18342698289007e08bc10792128cdf115433786988b5f16bc1fd4b498932127c1ef420582de05b463040fd986a30f41a281e3093214246b68b49023603f4632839302fe05b452140fd9692127424d8c491ad216bc1fd801f01fa004467784d5007631fc626812921161ba41028d0f0196326a687c01f04b235e48cf8d0e989b33bc0308c4c98932d246b68c7f189205bc6a14c4989aa040c01d8c49246d2d266b68c3519ca101c6b4841f1ada127433e85090c3a350c306822f169136162d885e09b030aa45734d7584ca0bec2c584bb04a535c627185430f7d359615482029a6f138c874865b0986155a684c04100c20222681c2fb062d33e6000833899df33846814ced82da27ea63fc2af05523574154924b1a8530d624e849f19c230d213dc49d093e09ea5fdc23109aa0aa491e800725051efe32d85568e4f040c916462780820232144c4ef09da1efc28484ef09da0a2414e8d350e4e30a42d88d090c4d1efe3df8d35053e0a223dfc49d093e33ba393c2ab05110fbe11882028587489c101428989de13b41448cf91a6a14246b2822f19ca036c1618ced094612a46968bfb1b4a31fc2078c291a6e1edc3df87610dda080c00183ef08a2102c3934d2d807e0dd493d42899aca339427784ed1a6a33b430684a30952101c2028c2917f600fc1444cef9a5a44ec6774d6583c6046c0c084ed09de33b469a816f0cfa142430e860d093229a267cc49d093e33e489d8d849aab08bc1014d37894612a49534c57893a127c634913b18ad34d624e849f1a8e44ec67842c3893a127c1614d238afe157a690d0610d3d3476112823118ad346e2a182fb04a5345e0868047232d34562e3803f2299344e2cd82749a1319f46844d07a0ea4bba67fc6a70e8533de027920e99eb126424e86958d2a28d2672cce919c3126424f928699ab13948424cc58c7e157a660c0a7019530f61b7836b1ad92e0614b83068bcb071424743b18b42171206dc0db024a179461e8ce90c4e0ec48788dbc8c4f127424f84ef09da30d21d8ccc10762189c26a849b093e2e0429a83a899830ec4313803709aa1b94100822f1ab1327e00f814497030c9c83886e1170216a42d082f11a7232c46f54c49845e350a61ec0db0bca0ec4691462784b2348a2f2c25f01b50d2e0868144841f46f419c410f8696) (q (ReplayFast.packedGroup 6 0x44649e7c5a1092612541f453cda0da4ee29e5c49502da111c9dc93c98ec21dd29e3c3fd1bb94f1693593b8a7871dec39f5253892e125492953c18ef6111a9dfc22f1ac94ef604d839ca77706ac23c53b98926125408183ea8f170e7483b878aa3d301441a746dd89de013c39686dd20c247a2131c0df04c54ede2f98680a59f02cc96753b180da4ec29dac5230a3e13329d9c0130042032a75bceab1d6e0dac76552c5817e4b129d8c50506c14ebe03c807712fd4eb62fc8438a3cf0c0c8f351c5897612cc29742958b720a528c7c189231e471490b522b89b248aa2d9c5b70b661a029d5c4e506854ea627d821ca74f07a40f58982a74b0c0c31e53a38b5a16ac34041b183d602ec0d8516d81be45b26a8cd5103cd1f362b482090f994e8626e8528a73f17bc2f684cca73b149c30e539b8be205648eb862b0302010c9ccc3872719020e2f884388103020c0008080a72f140434053959b6a14a29c9c50b16214e460f78270a71f004c00d808ca707442c13845af883616bc20942638ad246649c18262824700ec101908d02454a36258928c8f8b1f142c4538d80c602329c5c1eb0176471a9c4c54907514e1e29f85568f93058c6dc90950f861f229c2c26123324e0e3ae87048b0301ec092412d89b6040c91c4127825a000c093445789f20e2429643c1872e158c342846f0c4616043d987290eba115c0e9c1d307814e0608181011f4d4bbe2878584a357163c8d543f38bea0fca8e6c2e123994a3e2fa92ee97d715a45f54dc5806637121f7c03107dd0a362fb828c8af318cc2bc51758c5e45d2944c5fd251d1f0e28287c2a183151486051b3892646ca61cc497187113c608184f095874a2456147678ece2caa687cfed044a3cea1e5c3cb1a1d4d762c6935ca48308bc1108f52a06f49045135015a02a3b241da9036a6ff08947a14ff39e7a08947f94f8d9f1a3b529bec0130036023a9bdcb55168e1104509537986ae36e29b3c06126cd1cc623b878d0e61117e058845f03454a6626d803f2531030e0d5812b0012030a8a6c4d7007a45342e45377a6ae2caa9bac4ff04314dce09f81849c334dcc11682211c314dce72182231e814dc675082591ee94dbe72d82251c293e267c482591d9937e66f883791d2537d66fa836b1bf140be1bc836d205d4db6288850f14d949ce0509272a6d7088c73e5363845a088c7a151ab89ca4c0a6f7cdef044a37e2703ce0709b600fc8d54e179e7e4d8c11782211c2d4d8e9b18e409e7f08b411882231e7d4da626a84db20394d9e27f821aa6cb13fc136821aa6c7089470953618b424332690c22b1a41171e2d185c6a6bf16842e3535d89ea4d6e26e852ca6b338f41118f3a8ecf1d9c5aa53579426110c5aa4c2f8a22143c6174f8d84b23e3234ec69d1bf54d5682e8182a6a700f48664629921625244378939122e25842f484710c514d461da921b89b6486a9a7c36d1d714a261958329072543fe3128189203540ee311818b08e6115280dd2890c8d0bde8f5848e8583076c0f080b520b9074616081d105ed19862408660a01b43fc81d901b077240329a6c4430321027e17384410bce053404f534b80b2084a9a4c441023605da9a3c47b2239415e82b918ea68b046c15d529f80b24a7a9a1c04101154d063428b12a4d349a403f533f80260084064533da32607fa99dcfd71fda0dac7e64929888624a299cc4fd06c93c3e1da8f0ea66f16c414b5335854a3be2999c3f5086d4cc66dc8ada9e9313bc7a4532fa65e25ba561cac309fa0e4a997c957087a24aa996c71f05e54cae23a847318494ca62a283aca64f029405181e6a64b092418b5323822a0bf414953218a8e095298fc27923a54c7605781e6a6370aac8245319865e0ca420853178c12396a98ac3791bed2fde5fb86c0a0af415c90c5309802e0d823edc62308e6062c3ed4d9d8a8e094a2bcc4831b390b5633d81630af210ec195901703de07cc16a45798aea15e433d832f25f2405c0f782d4915722b445584cca45b13f4916510989ea14b25fbc18b0d3118a624b8bf70c524c223edc1af0fb64422354c6a924094c4e197832b087622e2988c2d1059e057c10d43f387e610da987c04702894c3629e8556a61707bc0f982cea6131e043cc530789ea14aa8f0d20903124782982c4f50a514c0e29e8558959315dc5645301802a008c0674d9d87ee367297fc13f01e54bf621b843302c20d8297dc32f065610ca97cc1f3065e16ec26652f7905220ac26648c9918e232426648c1917e2304266428d851a44d297acbaf087a2e8a979c50b0a222be2977c3f308654bae1f99094a5d3065c0e452dd97ee46846eb43c381be05441e152db8c46062c32292898fb606ba17ac62505e90f0e1a385eb078545d6242918682eb45d40ba4611a512184296cc47503661f6c32552c98d6a1c92962c0bd151d32b600f801901d5326e0b182d48b4b326c65683730b494b060f689ac99ff014491d8cff00f94af6184829b05754aee08e8176a46f0c341898298a31748dc25743c3a3160f0a8e6c14b058127ae08e81e9239a05da0c8c9eb03214a9e01f833aa54304240b24ba7887e2e9a82ad0551d414a7e27983548d2300c4256837300a21a42841c17921061842949c03f006e3ac2947c16305a54a1e01f8202a507398c80e836d205912be27984aea48349045d7503da07a) (ReplayFast.packedGroup 6 0x186a426c32b06520e4c2ce884d116212dc262855900460ca400a832d019640e248dc48b04e9244e228924e918b13cc9a5484d89020cac19483930b3a21347c48023098a122c12a44818046005406544558902520a210c42108a90eee1cb87570ea20eea213c7970842109c8448454916b166ca0b489ba8fa25ca42ec2e305ce226a426c4b7098a1562245d481091609cc426848928e1213642e885910a207d4426485d84e60c4c236831128de219c42e8876911b1a1c06b85630a1a45a242ec8730ac61a142c387ab0f3a0c2490c885c8fef09cc1ef448ba9021fdc245888d116a02f445848b5a8de22d406b88cd03d609cc462856328592236139848b017607ac236946f065a0cbc446894d01ae03dc357862d036245f40c5891b17b22592446c48b017607ac236946f111a4dac48989511396247a489c0bb03d61a14589947f12252236446947f113d4dae197832d17b2122c18480bb03d607d448088f90d0a471a3fbc7f72901499e118936a8fef09cc2439470891751bc25b8023098a0054196880f103209cc40e87f709161fc4063948908fa202c2ac92671029522640e94891045122e2b1848b08fe202c41190dd1029522623d880b16e22052a40d481223a2062a40d4892901523609c8412a91725bc343896aa8f7132425b8329065e104ca3d8410a91351bc13994878f420f7aa40c023002a031ca405485804e0ca400a832f082610442ee8144a9070cb419792e2a903520425b84c504e61562a40d46f06520cb4806893310ca035c139893d0ac622c48e5894309420f7aa3fc0d70ac6472aa3ec86f08e625828d0d18523421ebaa3dc1430bc151e6195832f28ef056421a54758be24beaa39c7b30d6a03d2a38d46f07bd4c662ea9318a8df15ec195832d01d20f3a8eac19723a941fe074907e8127395c3f2811501254d962f982d1059e078c0af93650d0151b60ac81808ca7194c340546b9792110c51a52d5878a4b52a34c5010bfa49421bec37d17d53a9e01b803f1d4d519e28085f124a1519629e853f0d0149e626d9278a8c702f48e354618be6482aa2fc5db09d14a0625992808233046484a545d855249f2999c5f12665516e33d861c8ba7172c2e984cca4f300fc93c519ba336411aa2cc5010be20d9293ec4db24f9515e32c9242a8ab4a64755545382b251462f88436a89f13ec901544d866614ac7f6520382ae392a8add15b024d26de4db9203134201e44be520380ee01d450149b795da26dc0398a20993717f464d51d384f241ac90191d2a89705cc9425259809e4962a08d41122754bb6976923aa4b3089c92c52c5a58a26daa24c3c506bd511e0b38090a88b152422d83aea8870f149d845238a464e7aa20c0b30a9a0952a1fc27104e94f069e0873ea87b02b41e483aaa713116c9c4543b8b3a14c2a1cd2bf078a0d0c006800f24de0d82a1bc017001e0232a1ac3c506c150ce2ce83e2a7df01441b8841f27de0faa8e3c473238d1a461188690a86312f425a852ea33b12748ce542f8b720a6aa16c68521a950ae25a8554a85329c423a89fe839b09ac10d40fb88620d9207ac0f5039a03eaa13c68524314c461288253003e4c42729c219042e12ec729531d84a202ac98e54258be61872988c4bb09860a649884837906e03cc1748b0a906f0b8c1738b3c906b20dc41a8028a84719ec9b382d2a5434a840f35421898e12e42ae541f89ba1554a0ec4bb096614aaa0dc4c1097214aaa0cc4c709721552a0bc4c5096e1552a0ac4b106c5504e25d84b30a514e460f89390a823425482c540f9b721f0c944540d8be61bf27bfcf7f04b23ac2a05c3c5229d502604c8688a80f127424f838127f90e6e24c849f07354b1e24c859d07bd464e05390caa297126424f92569bb7378c8a5935e85871364161935e99c333846ed4de789ba16642ab4bf789ca490a580c27307b91c4e26a8231095a464c96341d185b609e431286830b7e07443e7864283a31c4c38f81d08cd31f0c07493b087872ce41e184a1167d0f0e3418685167a2cec33486670cc6051c6f38b3f167209cc3d08b0114f244741ea89a701aa5014236847b166607ac58c8b370786062c36587890ebe11545f583e5068a107c5fb4de789422ce25fbcb350ccb17c421943c38cca1a0c3428b3d167609cc1eb83d516022c9c5fb8b3307862cd25fbc5f117ee500c30d8b3b0bae1a1459f4bf7934e44745fb80d716660f5459d8685090e2cfa5fbd39b134e44742438b3f0d0a2cec1eb8b27141a07b43348667028e2c2c16c87a1268e379c53c8bf7166d50162f994038b3a1872a00c5d90b9a13329ffc2b521654ff627c835ca51f067c94753fba0ea0d329fcc4e30aa94fde31984cd074a11a29fac4f924a14f9619684e327c94a3e0cd8028874f0fc494791f3086a19d42fc81db20be13341d3846aa7e707742354bd983422f62319c6330c6e13329f8c4d71bbd4fbe935834ea7a3135c9e853ed89ee17d426653eb84ca1f0a9e4d3c90889426e9de81ab21361d329f4c53f0a82118a9e4d3c9279d4f9e376877ca7cb150426653e38dda4f5a9f0c039277a42b419b53df892e124c050853b074530de24b8493092a30ec1ab8c36a7bb02a486553db8ef61e8a94bc22f252d4b9624a92e4a7b302a485d53d5a7aa0ce29ebc2af07dd4f563b78444a77b125c24993bca7a7446419c53d18672))))) (q (q (q (ReplayFast.packedGroup 6 0xca41958fc705523c22122c41f048a0ca4196832f055239c47858f170d9a3ba22bec4c9053a009c14c82fb05e20ca4196832f0afa1ffc20f90351d8e3e1c36690128fff0ca4195832d204e3af48048f830d9b026c1da803709b6096429d86cd067515f6194832b065a15f426c82ab1faa3a547b48fc70136378c12c853b0d9b4a44396457d883e0aac122c329065a0cbc7ee8e991eda3f2c04d83b504b214ec1228369215638221f3c08f06560cbc1f386cd081a1dfc155857c8eff0cac1978fb9083e3eca1f3c77f084a023c26484b7098a0ca425f832d12b620ec3ff840d07ce197c49a905505563ed474883b51f590f9e047877f12b6131425f8425096e132441d87ff081a187c2628de707ce21641558e8490b321a445c80bb10211ffe89b8907063621a44ab847b126a254c0c084930316051c24588e3102207ac06a80bd23451dfe047829d038a12243bf86cd12ad1dfe264802706160a62366c32b065e1dfc154857d9f26107c7cb4425811e0a742648027096e13140b38699224216f432e85e1084a15f4185855d05320f9a2bec43f053a059c34c857d1c521b343bfc32b065e3bd420f8ef28d9b0cb40b7811d0ffd15f614e81670d32448426484b70cba1784013829705320bfc366811d10ee15f443746cd865e0cb4264829d004e0a645ec81670d32448425b865d0bc20a5c2f985bd08da1b34437896112e624ac0f492db273a1a144b546cd853a059c34c9121099212dc32e85e1004e0a5c2f98329065a1b344a1892f273a505c44f82e320a91b36264829d004e0a5c14c82ff0afb12649db8561098a12fc24594050afa0f4440388ad10c224b446c80d523951a66013801529111096047829d08da1324013832d065e109414b82990be651845ec82ff12ba254ca12830b10d204740f492db0d0a25644ab849921dd1096047842510d21e844ab442582ce0a740138015034a04740a28eef05c6223a1f3cf9f1f8a0aa42068ef8811f11b4194832d07ce23cc0e284250d320acc04786cd1f6a3a444588fac8d9b0f9c47981c508da109434c808f0236131425f813f096e132441d88690efe256c30f82b306521b347d5865f1bcd1b3619588590d9a0da474488b1876a24d242cc4d71e6216842e290cd0f6e000c626477f83d211b44ab847b090e254c4ae818b0c461a0c80d408f91e60f9c0e2846d084a1a6409f82b302360ca4195832d065e10eca3a808f0efe21d4412885b05c23e443ffce851f2a0ed4432477fa8ea0cac197843b098a0cb43ff8f310efe3e847428f9509ae168401c8ddb219a18fc3038f9f1bce3e723bfc01d097e0c24189848b043e1dfc3058f35044249f23ffd47506523e447d6860b06120c4c3bfc84712ee24740f491e0811f04fc00e8329002a0d9c047836906e2022c716408f86ce0cac09f801d065200547d18377011e38ba366c32906560cb47d283691f5d1a660138015028a51e447b44258992009c196832f1db60acc42c829705322f6447c8425087a03cc337c5f30c3510963bf818b092a046c194832b065e1ffc0f588b1035e1b342128699084619bc800477f863a122c468466f86560cbc7718eb4884b1dfc24a841f084a19ba76dcedb1c520cac798841f1f263ecc01f860b26c13cc6011832f1d1a3e5c798927c9dc702ec7034edb9c520cac196832f087a0da47d78fb11d123ecc26d85a122a2378a714c32906560cbc7d3841f1f4523ce89083e78992009c25b865d081a3b6c2f08e29052e0a6417d832f065a2f6447c82f128ea23dc771841f07ce3de4a3a88f7083e0cac4798e951cde05bc7b048f38be651d447b832b236220c421f88f31c0e4e7412c855f1f013de6194832b065a3f1c7528f791ffe3c240b7803704b204a48e190f49dc70cbc1948ee31ef63aa412c88a49dc717cc7c288f3273a12dc262832f1dc6155c7624f85a8ea23dc21f8f61a36220c2771c4b7098a0cbc4798e07273a09642ab8f849db70ad4714c4c506520cbc7b08e29083e3b6c7438ef11f2200dc9c087270d72422c3b086e91f560fb425293bf1bce3ea276dcf611c52008c01f83691f6e3bbc7348e0724fa09641108ee31df2467c76d4fb7883e008c081836909b6381c19c91230e5a05bc83a8e850d2e09647978f9f233e3d7a714c32906560cb47d78fa31de63a247c9803f09b638a487287269ec3008c194832b065e3e9c7d88e8d1dea3e5c1b4945d1e63381c11082591e623d848cf8fb6a923077c340548f8cba178288dd11b109952260e28144a50f136c9435481891644e2a38c5f3059d4c0683b872d1bc54ab609f8416a017136c6f140f1836607ac0784e2189b63882713c84d003a005404640cf909a008c86580ce91eb25cc23789609163035ca3888f528de2342067c329065a22c481c80cf096e13147138329065a123444240cf91620ca419680cf260240e41978329082212dc26292ac819f22c40118329002a0cbc8058413019e12dc2628329065a40e480ac6590ab9402e194832d081a4c04442d015110a402c1db8eaaa8fb3e641528ff0a8e303543ff488587660ee4760484d909a12dc19484bf065622148318190910b213444294711c7a51f41178e5aa8fb213425b84bf20c551c64269471110a12dc25f823120c63fb2a38c22d110950b620b865d08254dae155927ca69715942b189cb91ba51bc499491f8cea) (ReplayFast.packedGroup 6 0x2e240800a861f076c0c0421f881a187a06cc329065e15f2047c48d0ab9002e047800b01b212dc26285590016023c2cd80d8828f0d1c5f540dd8ac615944a4946f11d1023e49c800b011e0f5c243941701b20c7c243800b011e0f5ca0b80d91286202c49e934b0d0a11ec49b862301ba1254236848910ca07ac0c591b3084d037606b80d513950366195832f07ce1a641da8ec5083e3aea047c00b01b2023c06e848704ee248c21e846d091211ec432893f126e250c89b89051016054418d8623031607ac0a3893328de0f5446e893d0aca03543428420828f07ac0a8831b0316125406b83470d961d7c5f5830e81bb002c06e814701b2023c236848708f6087a1f3c32906560cbc808841f200d087e24a8277100e20741ee8823102a10f4a3786850c46207c3fd9137063a159440085eb0f2a1f3c8f14147898a0ca4195832d07aa201c4078347090e11ec40a83971ffe0dd434c8de72045037606e847b028e0f9c1ea8487043d0f9e2448866843f10941ee946f091221dc43988550aca43720a3c0dd00161314194832b017a121c0a3821f083e3a941ba8ebb1bce3ae210fc32906560cbc75a83691d51051e492892f28de0f5446c87451259037623d800b01ba10941cb83bf06520cac1968757068e3ffc1ee83750d32165c81140dd86520cac0d280bd028e0e5c4938487068e037475283751d76165c75c40d986560cb406c83d507ae122423d821f07ce10fc412883f10721fb41a38397017a3aca1f3c0d907ae087c23d83d5124e1d5c4928807072e02f40a340d981b21224243847b282e087c1f3843f124e24bc49687570d320e5c492946f11b21d1440343e7908a2094424883f0d320e5c41c946f105e1d143f6421f804e00740118015124610fc41a40d988da0f4406c814d0912121c23d9417043e250c432893d10164e9c49b89330d0a188c0c5934b01ae108418fc31d061f122c46e421f843e19ac433421f861e087c40a430f81ba087e1cb8698828f0cac196832f1d66107c75f40dd90d625a43d7896481b30f443f68839003a00540138023106a0cb4244848708f62094a0b883f017a3b0a005c423001603641f3893881b30cac97d832d065e10d40ed867508d6069406c848f28f2009c00e8023002a20d410f81e906564bec33d832d065e10d40f083cf03b619d4235831b28ea24fc49b89331286110c249818b0d06188c49183d7127a202c9a580d721bd0366243893880170cac21192fb0cf60cb4197843503c20f3c0ed867508d6087c18d814728f251d421d808f08da036406e948b1022210c0d2848f12de07a40d2832d065e11ac18f832912c225244b5818b072e158c753800b0c521e2418786d723ca23f206ec0d90846037424392fb06560cbc21a867b065a07841e781db0cea11ac10f831b0bc61e84435886710e621dc3f88493072e1a142b1862301ae1e5c3ae918481bb121c211808f01b2114c97d832b065e10d40ed832d0cea11ac0a3821f08da1dfc06e896912ca20543d7c745091623923bfc32b25f619ec196832f086a07841e7866b929a254440787450916237a06ec1e906360372229c32b25f619ec196832f086a07841e781db0cea11aca3c883f107221145b8848710910366195842325f619ec196832f086a07841e781db0cea11ac10f831b028e51e4047846d0efe036441f88390fda07ac06e40d988460cac197843501b20f5c047877f043e0c6c0a3846d03d2114c06e832b065e10d40ed832d25f619d4235947512ce110c49340dd86520cb41cb8ea701b9114e19592fb0cf60cb4197843503c20f3ca3a89250886253a06ec18b09260c7c00587850f121d6c365919901ae122c3fd40d9811e108c3bf832b25f619ec196832f086a07841e781db0cea11ac10f947908da210c0a38329065a25844a483971d4e062c24981e906360c7c00587890d96035c40c400b83161ebc229866b020e48bc61c876b01b20374005477f8efe20461979475099212dc194886f091a0c442f081c5082d1dfea3c947507ae1d5c3bf8443091220923bfc48910e91d5e24488608847023c3ab895d08da255c244847b10d224d44a98423031625141cb90bd0f121b5c90b88108eaf197432f831311ee0a9414f8ffc8db7050c2ee91208d330cac196832f2066107c812457d8bba4ab2211d46f07aa238c408874512b1108624981d90db61e5c3c0842081bf0e5c18e8dd70ad2037c3ab8c390f02108c22943e789122192122c3972179087e195832f28f251d421d8833121e110c481890b07ae1e84243890d1002216c48289110e8a122c46a408f86520cbc047829d043e51d4a3c8699048a197420b4245899212dc194832f0bc2105a10fc08f053a132425b83e70c02087ca479120843f023c20683e7003a12fc2458245043e132414e8027052e0ca4195832d065e15f43058f2f1f223a147ca8f931f2e016427983692016107c914457d89920a7401382971f421dfc16d8906848b0a7400a81c5004e051420684c90afa0a6491b824505f64c4c4ae85bf0ffe0b9444747ff9eee0964751457d891644e48964425891221aa1f3c08f053a132401384b7098a12fc21283e7052e09144ad883b0be646c4206861a848b132414e802705320bec178832b0afa103412287ff10b222b43668e95055239ba456c32b065a3c4c1548fd490b33da41548ee68fff)) (q (ReplayFast.packedGroup 6 0x48aa1f3c86d08e6257a1ccc19709062fca197c1f303de51c2196c1f303de44b2195d0c702e90ca60f78e168417056404141f98baa187a0bac175041607e43fb42cf9e8208947fc42a18026008406384cb0972131c260880510be220c45580bb054108ee0f8869c83f305d411d827303f10a860f78283a4ce37ba0fcc4c709724ecc2ac84a103f10a06110937083f307bc0fc881b118602fc73f889704423a820fcc1f904160a0440688210ac6161c3d987ab0e521e7414187a10fdd0a0e3428475048a4864409802310050a060f981ef03e202fc73f8e8f26e20a7c110887d11162274188856301ae472c42541f98416132c25c84c709821fd445988cb01ae125c2b1868523fe1ecc3d486b50eba29748c28345072e22ec01188a9243a178c43c91af25ee44748c491d708da213c0fc88b6847705d411d93b31242202400d81f100260a040468887115e01dc2cd869c8503082c1ee423b90121e8411d8863050212844a0428182ea082c498856301ae472c457423b87ae24ea105c0e90af64e420fcc189063207ac24b86250d0a48643ec87cf0eba07643ca842914b907de1cb91a082eb228443d81f7105a082c469814b06520a8446b81ef05ba07e40fa88cf06260c4447688530bba0cbc9b1811b065605d20fcc20b03f2234a105c1f7105a07cc0f78c9b11c2053415088d7004a07c40099471059e23ac2f18441041623b418a831310a6051446788a10312047417389eb04b23b92105c1f7105a23ac220814d0d0607dc41683290ff221ec0f6807305d2420a0fbc1f303de07dc89688d283ef0ca415088d7004207bc009820b065a233c189831111da214c450823b24121fe406380bb10f607dc15f85dd1d0108ee15088d7065a233c18888530312228439286d504761fe211ec6850c8508ee0d8846d0731082e43d81f991d60b7c0fbc2a111ae1f9c0f9802103de07c400988a10ff207d4467831110a6031c05d8e791d063a1411e823b05060a040fc81f704150ca61f383290622214a194c32911da0c4c1f3c8cf065b22840fa887a865306940f9801b004207bc0098329065a20b4a3888d3114221ec3fc80c701120b7405d80731be10e6688e88e6865f07cc0f794710576234c46782d904f20474777432d8c7e16f415081a5062e07cc19643298b7a07cc47585bf119e0ca4416832d827e0aea194c329065711d446d432990f607a447586830542235c0f981ef05d20cac19488d31936238415d814d26910ca615088d711d60ba40f9814b06524d140ba432b8c4a2f34361417583d205d4899432980e61fe2150c309119e0c2c18688a110a607cc0f888db267e50840609371053e3a3a011c1a100450a162ba8270831b475c0ac862b030205c6021938c82d3192c331864880fb168c1b684f309ae00cc190804f05420afc46286f50de61bc43a086a50e6a1c2c3718351250a01f419b907d050a159c1cc80d702e205a40c68c38863f51a437e41d38ae2508a0d7c4ef09aa33f20c7c5ef0a0d037601e81030faa0ce206cc0450119009e24785ae804707cc0f8863b060d007626e8554802b135c19c400b801615fc48d400b803a009c25f821d001603640e9839101ba063a005c8990016008c1948015065a032c444859b2071009e013800b2235009e013948128190376005801d002a0374046884c81bb246c01385270016007425b8023098a0ca425f8015065a4e7430f85f3043a032c92088892072405444240cf9f923a72013c0270942246c22a8961019e03660058e26819f20640058023002a0cb41e980cf129224e41cb80bf01963b02013c027119a009c06e890103ea227a013c0dd01b2132425b85e1004e131419484bf002a0cbc0d7814508320c7c452882b119221440f4811d11821f6c23d88bc863f06bc01184c50916095406c84b7002a037426485e1018e22d41959371063e217443f432b908e20c441382e50b7e1ffa18fc2f9108e0b9441842f985c60ba407941af899212dc06e85e106520cbc20b81c50821036601184c5091609540d780d883a7002c42641af81ba132425b85e1027244820c7c00b1a1d037e3ae8729072e074c8bc40d9896e131406c40dd862212dc01184c50916095406cc55d0016033c42680230ab63e22005c02706520054197800b01b251e420884131c46002c06c9475062a51ea06cc00b06520cbc18f80dd223a21bc208841307ce16f408d897301b2226c4b0862301be1b543ec864881bf062c0d781eb10310366005818f01ba44741f38973063e21bc06c88fd065e0ca4209811b082216f42648027065a2f6448b8299226e242c13c92090e461c4463682d7112903760c780dd00160ca4197813f0825037606e82f911f9037619584210bce002c194832f08220be42de889505ca122c47480df12d6522c06e850d0f8a183a06fc4c9096e1784005948312c24cbc18f886f103207ac0c5832b07a624e44a4847101bd108617c896e87cf002c98c432b85f2255a18fc18f00160ca4197948c831f002c0c7911d12ad063e005818f290a0c7c17cc00b2239063e005818f063e4604a3d418f8016475426484b7098a0ca425f832f223a210c4b084110db610fc2de85d511fa122c495897311d2188c18588c1122e08dc0c782f90e3e1f3c195868512d6149ca12890b05b2474a195c96112e6188c32288f512710c7e421844112dd) (ReplayFast.packedGroup 6 0x6c2ce812505120d9c2bf867f0cf219f412f85070de637ac3808607006236f48ca84051c4a108212fc12505120d9c12f859f067a108a12fc32509aa145c12f879e8e832d5c2df8b548d1f166c3474721801a4ac2380c499093a126c228841f18751b762d085a31ad23894695468f8cfe19e4347854f0dba1c046d483b31af11c060248cc08dbb32dc1db8da88d1f12cc25d849b093e43c486283ab0d1e003c00b834321ae1b74347846d196e0e2c06d811b08291b76347846d03be103c0e48dcf19d236f465b8d93083e06ac52f468f9af20ee465b45db845e08b473145778cf615dc2b985cf8656186a2b4c18b0926035c844824488430abc99a43e79db209647c7432d808246e2195c5db0b9e108a18ec0e301ce190a17ac4db1a290a8636e815d086909fe75182a51d0908ee1578eee804717c430d401b8842031c43c8023003612e40f880130b3a166c1e98343276602344418f7f04760ddc11fc379208d027e5f98139061d015e1f8843480470cac13f823f013e015c0ba88bf122a21b405d8023061a07ac8c8895f12e21abc0c583e70c5a06c211fc23f04ff015c40b423f813e015c0ba8947117e21b411b81eb0176098482d91908243031c43c409f80ae0c544b883110616015c0ba831d03e607bc40b89470fd222fc48a88fb0ad208dc13087010e420bd413c890919360cb419789551082027c4b640578f420a844a5874112ea206c43881eb02ea015c0908963004624643128189118602ec8c692c92321048640d88710316188c23981750612230c48c80bb231a42d4392405792ea206c43887eb11fe1d5c48c8057017a24ea02bc18903d6125c0ba80d5063a03dc8d186ad0d5e1b3c38f87550c5a09848b69209233245f40d6823f00ae09fc239847502421a3c3a5924e8eaf07ac0ba802312c6230c0c58473017606c48af91908e830a8440d87a110e207ac4a58175118602ec8c886ad0d9e098411b830d12310a863d082a102ea1d0406a80c71096222c43c81eb017603dc35686cf04c208dc18688808e83031c3f942a18f420f5c99f82a1018e166c3a088788e8b0da475c42a1803613041b09421271e031c284801309720d0c99f81f110f20a848298f7e8e8307c42ce8f8c8e4701ac67647198a4a1484211471588e64e2a385c0bd21691c0e31d81c88de7081c88984fb0b011bc607380288dc7018c06c46dd886636e42fa82968db702a42e9c0490195000600080070251037e237856301bd147634291e28a371474251851a89fb13f49cb400b8016174a291c00b0a451b6600594008daf002c9fb4633801618ca1d3c00b074d1b2e00593ec8d87002c94741958016065234cc00b273d19ae0058bee8cc7002c9da466180164d52160c00b0581192e0058ac88c93002c6c5412f801604ba321c00b23d9190600590168c77002c8dd4613801645022b5c00b0ad5133600587c68997002c86c40d1801603420adc00b02b5131e005905c884f002c82f4029801600a2211c00b09990ca623785630d0a188c06f87d90c810bce38c87150daa1c840d6825905e50a0600590870a965002063c3290502006c0f78013098e1fd406388c70c2620a404482dd084d031e14087f509960c4442780210026031c263832903de0b7c2118e788c270a043fa84cb02ea0974188884f03d60c24454818901aa09d4263831d0c2622dc24a81510db21c0c3e688b307aa22fa309c5f128da0ae430d45878be2177430d44cb898e0a0445182d7065207cc0f78f2f054609e41528edd11523d0c011830b061a22ec42788cb081a11cc79e44c7850207bc45383290036004c263832d065e231c17487f50112109e0398e1286530a0421383290626232a194c17504120a043098329098f132c25c84c70982229c19692f6865318ec2c382810036004c0b382e901120ca429388c68c27109c0ba8209050207cc00d81ef00260c4445387f5109e326c196832f03d622dc4148089118e01cc19486830a12184a31dc42702ea082414081f303de229c4618c9b065a0cbc18888b71052231ca0d884f03d20ba4343850d1e7e184a314c4b90982418a2c3c17504120a0425c84c10c5205d410482810b0e07bc9be8e168c5314bc19788a68b0f0cb44534555844a3c0a213c17504120a040f9801b03de004c4538c9b116e44b4a388829118e0be4220808926b10a060108013084e0c4406382810c521552213c58702ea09740f9802103de004c321912d04ea192410484270c760c2c06381f50ffa215c05d8e7e8c7707d4478442782ea082400d81ef03e2004c178823703ea109c794863b05be023429380f28c9307d4477464382ea0974689442782ea07bc0f8820903ea109c795822f1e51161e2c3817504ba006c009808904ea166431dc1ef1c3118a626383131bcd0a060f8828103de07c4307cf2d04b239fa2c3c1ef0036004c0448e168afb19d418345678a4e15962f8861c8aab07bc0f88555045e088473e82591e5515560f781f10992096479482251ee5132673c82251d3d09162378244898b0ed49f044bf844e1b7225bc62f0cc1123626a9296891700fc85040fb8a0203ea240c4d5277d11561bf943881cb002c12e817501c9014e2498052818700d4061445388e64b6a21dc0c125b110a61b98cfe884f05d44788237114510961cb9384884702f445744218d2605d220cc2a50b46))) (q (q (ReplayFast.packedGroup 6 0x126424e867d0c36488456d417f81ba126424e867d02fe091c30d8ada84f712f425a852c848f03746be82470c16350a123c0dd000a078c33e861b244203ca0bfc0010722049406e8d7d09a2181c36e80050b8a1ee48348dff0fdd037606e825f19c2078c206818081bb091c25f8d430932127406e8adb02fa04942c0822926f505f61c8800081bb177425f825f19c20ffc6b48001000a126424e867d093e33d4079861d229e358420f8be48003097c670800101ba0fb463240dd800231dc06e825f19c20cc40be8c890c1609ec200817e82fb00fc00080dd18ee05f4002825f19c20ffc63892010e6e1afc393835287db10240008c7702fa0fb4644427b800232240be8c710b4212420bec3670002078c24c849d0cfa060c63b8adb0bca1872000c67d01ba09ec30d81e3030608b4002825f19c2126424e800102e605f456d927d084235f42058ceb17f6201a210c0dd08424842000c27b01ba08b4018800504be33846e986f309b249f41018d6d0dd6102c35e878919ba0004908427b84f6097c67086f308120374116800524fa35b413dc25f19c20ffc06e822d006200140be87fd081249f40028d6904f63334351908b0e4d09ee92c944b04f51c361bc88048e031b9c834929c8de731dc24e849f06ce179438681248bcb0d9c8a5449198ca00fc401417f8b7a05fc1f68c65007e4804399879b0e5a1c2439b8c4718a6105c1f287e70b460a9c401805318e50fb626c800504be338420583fd18a631c401d85a1020612441f6841f18d2315ca0381250512181c38091948923001412f8ce10932126c3b587610d7e1edc84c849126bd05fe12f8ce103c6126424e867d06ce1794632840b02fe2b6c8a586168bcb0cc41b486f285eb12d42954205806246520bec499093e0d9c1bd9257024903760f281e3093212740ef867d18c20bd408d817d01ba0d9c6a88adb06e218743f48d4681bb078c17a811b02fa318412f8ce103ca12740ef80dd1aa21fe410283ff0bca28fc6a687e9184503760f182f518c207940ef80dd040a3542402c23124f903760188005100a350c06e86a32116202494d8d4c9013097c1fe8ce081bb00c406e8d35250a08c4403c38b02492016002825f19c2136c8ac8d4d07fe38946ae82a71a4d0bd60f281e303be332417a8d508d2b00c41118cf68bcb001409285810bca0fba17ac1e30306097c67084011a9a318401880050932127424d840d08161fe46ae8d4306ce168486682f50d2a18fc0a1848e854f135c15347f983ca078c24c849d03be19f430d87f88f1305cc3c44803800a31948668c889003001424c849d093e2f7c1a38be48fcf127424d8c5d085a31c2379c3670de604943f48c6906ee3582379c36706ea1f9a33cd2810f7d179634680dc897f097c2048ce086a71034629424784be33842048d6c840f0ddc93c40dd8062013c111807e800b037410380051aba126c12f8ce109320abc2f28cc881bb081c12f8ce10cbe3562002c207097e349c14e825f19c2001432e80dd09c6356206ec67d0c3a3612002c207097e349c14e825f19c2137c002865d1b090016103849b093a12fc693842d1a9a1ff466481df03ca078c6a8818102060a7412f8ce10cf219f424f84092416350c01e80dd229e351c20f836924021cb483890750ec21a5c1f68cf1095612a437983530b16001412e82471cae0e44952424785e20bec1238d0a81bb136c12f8ce10932126c630820506ee03740d2848e897f0a8c25f47f386de1fca25fc207097e33223fdc00d239d12fe152825f19c210341038d5c889712fc3e84207900a1ff410382e50932127433e861b187e200c103825f19c21fec20082ab0442370420f8c28840f201c401880904be33842008207053a0aac6e08c29038a1fec20f840b1afa136c01f836906721cdc39986a70ef6512c64480430696059c2258c1310020492404c29f055634fa403c2a9093a127c33e81e3100e0b4c89d825f19c20ffc24c840d19ba3364668841f168d201e103858104be33841ff81e3093a127c3fe8181100e44ec8b582a919ba33646688c53083e05cc5074807855232f2103c207100b0aa4672480385520aac67542078ffa1fec3fe82070556200612f8ce11bd60d2632f924c840f19f40f1820705a61ff414f825f19c2100408d829d024a036c30682ab1976370469f810d1a2e0a5c0b38183191e12f46be834906ea02e46cb93db20051ff612f840d19c11fee1558dd28ff32b6c6a847f78566345a153c2a722911fd62cb85308fe7107c34b926b245d1e260f281e303be1e223f8c4fb0a591fbe14492d28fdb166487347eb8976162a3f4c49d093e4ff23f3cc3d093a127c6b68d6106f6069c6324335807a04ac87283348d2f107c34b45c789b20a942e347d5893a126c697842d1b311f1e300943a8f8b127424d8d39085a36f23d7c50b0a1e2a0a3cac4d3007a0cea3c4cd5118ee05ac66e4757a50e136c88192a68e03081c68e468f89ae4544953425f8d1e126412f87010ead1a3e24c825f0e022f54188868e8e03126412f870117291dfe1398aa08ebb0104958808c8eaf0c4c5ea470183ea2ce2347c25f0932126c6168c2508e62b2a33fc4c3096a156212fcb490936127c34783a904be166c6d44421809e014461a425f990a166c2ce8125076635e41c68c8304621a3c1d98d7906fe364c1c68c831b9e) (ReplayFast.packedGroup 6 0x12ec9844553a53a41cc46240d18aa2154c0688872915b195429f855c9157519c1e748a9899642ea453c84b05a12296425913490af07840c0485590ae2152451c0af244d22864d88075165d227e2a784228e4f0fd421a46398e4e507a31ac6390c6a1c6244ec4dd0ab11c9e39390e691372c943128b569133011c0c2489781520f3a25fc49f097e105a096c16b025922560078342911f19ec30d4119823242ca445c4f9275921960be81e310c9222631a8306910f19d4443483f907e17122fac5f502f921ee31d85568a97152c43d48878a9e212a442c1111015220e0208e470659220627784ed1e71184e438849a82cb005c0b245f589fa0d8c2fa861290ff04743ed487b8606094a43ccecb0c123b3a43bc00106c521d603482168caf195c0be4873909605f2438c67505fe0b42433c8671bea0de49a7486f837e4032423c8471e0908fe72e823f203121b6951930e90d7097c10e486983d626b2433cea51d5e0dcc6f942a18dde0a82432c6350845218e8ce85f90845218634187148e8b1d14752836f1d5d1d161ba874485230a4418386390845217627e90c8908b095c25d884490b720b4707816f1cb92166883919a90af39cc6f6816f1bed21567398df090a73a6c3038e9e90a33c3c78c484d89fa0d82425c5fb0bee108a124c25d02ea092418084c702f121262a4817c908f0a8c7cf4845898617fa421c5430845059600f8164907f0c040bc483d8caa05f2218c06b086120ee94191a71c920dac727483986d63f6a41ac0c1017e265a419cecb262a3aaa418cdf91d3d20be31d86170ab920b60b9816b1e3920ae1cd82c90c76108a414c57f2539209e0b28178904b138c80a4823821a202a410c4e52289207e1e783de903b13942ac481b821a00a240cc4c70301205e2018434902b51ac07947278caa108235cc63308c5107e0818727083e313435c434189b200ec1a04813a7861112365c6cb086520463bd8444901f17c497e40dd8db20372406c0b1015a1262405c39b052d202675d82591f01201e2c99108900b118431e480385460aa47cc4801a5ea2e223fec19d033200a23fcc61b0bda0a5a218c431236d1fbe023878382f6132c3c180c90fd306dc14447e781620eba3f1c15702f11f76098813b01c91f561d2863727e60f3a3e2c59709ba115a3c4c2fb0fc91e0e00d84cb008e04bc064447d88fa4472391c17d00020f2a384c4db254d1c0e07282708de70994a20406980d201940bc46dd80a208cc1b9816b005e01fa35dc3b31225042e021810a8d5302bc0bc46198be61862340c3ad0756152423344cd89ba13349c3400180021c8a33ec00123710cb6000832c89fb000427e465380021c0a140c00105010a56000829482170004085463b8002519230bc0010ca5179600092a08b8b000498e45b9800250ba2d9c0011079160600093948997000499344bf800216ca24fc001274512760009172893700049db449980024272248c00118fd10860008db487db0004877439b800216e2089c00102250b1e000863a854f00041634289800243f2131c0010fc5097e0009112848f00043ee41e78002132a0f2c001210d078e0008fe083bf000484f4109800204220bec0010d0105e600081e6824b00042d9915281bb1a6430d40db800206dc085407b80021c8c1b040538002151c140400589a60ce2000c39b00f60374000800503ca078c0ef8c85070e0e446c481250512134c0298db101b6456407e872d0e5e418483482470b023544114910505c2231206dc25f19c2337406d876d1951014e642800100f60e4409283871b12312c06e806f000a097c6708499093a126c1f283ff080238946e98cdd1a6600f407e817d0b461cb439b873326a61c2435f879b0c12014c72a86bb029607a461d86a902f1091e06e811b066246d20bec0dd04be33841ff8e251ba60a9c699407b82fa01ea0e1c59d23e101ee131807b01ba0da412f8ce1024a10840e1840119ca03f4397906904be33848e483ec8387108406e826306d20cc412f8ce1019a070c12384168843098c03d841f04be33842108ce501b61004652442181ba098c1b48247024a037413180fd0e6e1bb40028d551aba037413180fd0e5e41a4399879b09a601ec20f8369000a181c8a692650fde18fc69187c4848f0494123858087db037401e84d30512001412f8ce10932126c5a4848f0afe0694289844122b5098e06e817d024a0dd461a824781ba0014112927c82fb127c963407b81ba0da41f682470662000424c849d04c610840be812509224dec112803f240233bc03d87332252105c6d6879b19ca0f9493287d48923127c24d84210756005c0078089000105f624e849904c610840be8ada88430fb412382630842078c0c080dd06d2001424e817d027e2f12210c167024a108467280db097e183424844bf9a96369464b4491800a4bfa210c0dd09a60a241b4800501fa448c683872c84c703741b48001000a127433e861b0c3a0e442ee8bc484130824131424789321274123849124e21084002849d17a112461238005093a12442108bd08923001424e8bd1000219f42ee91170c2d10860f19220848f0e5c24e849b093230ea06ec24701b90fb624c849d093e30ca123c0010932127c3c1417f8612094a06ecd6d0002127424f817f06ce069c6b0880102fe0d9c06e824686a70d9ca1d424783c6)) (q (ReplayFast.packedGroup 6 0x2ce2229c62108a616744cb46218c2a137c40381e51fde16644a044538b3a137c884852d03ca13e430a85090b7a18844ba843f168e17548f984530616438a4bac5bd12e905763fa815d141e28bc51d8a2105c62d9246ece1721f2509413988dc94771fd40ae8a0f144a28be4e58a2f136e08bc51cc59d1cb528be4e58a2f1c2e516c87c825f0936416410c819104ca166c27390851f1128be2ce89ca941f05745078a2f16da0b8c5104a2f941e0574512c1f51791283e0ae943312cf283ca12861d0be2259a507d42512c5272e46f822d045e396c26f87f0932f137c30a91090a5a05f427d89411c3105765958b0f12ca1fd40ae8a13132e01d44d6499789be201c154829f03ca127c7058e3105fe1b124baca1512ea175450c4975847a085686d858482bb1fd45958b0f12ca006c5878a130c2a137c21f82d9168e2c742e6815d281e42cc94482150c82395c432852c92cb284c16c8957a84a2c723fac9570fea24ec4b2896c82c3503c10b87c3043205849d6496d86662384897935892cb255c3fa893b23ee25560fa881492774ddc71e89b71fde166c7f8893b055e51f4780810d0fee3a6c12c8f6f1a360bec13485b28feb255c1f9896512aa0be44b680f3146214449d787f51cb525c6298896f845a396a4b6c1f50f1125561f9866912aa03cc4d18a0500ea397c304859b0c72396a4b2c95707e6259417c896d01e625fc518851100ee50ec72d496d85f20b944948a4700ee26324b2c95707e625b44ab895587e624ce4948a1305ce2282494c2ab1cbd1e2649982f914560b9450d466992522cba1f9cadb26ee20544aa82f905ae0b9451d93312166058c84a92890cd20fcc3c4922d24da0a9a4abc61f111e25944ab897312de25c44ba89c3146225de0398e4292eb4ebc7214973936e390a4b8c1f512df2cac50989ad00ea390a03cc0791c8525ae27c852c92af187c447896512ae25ac45d896d93462c2450280751cb925ae4ab931a92d30b6458e49658b3225724abc88f123e2594587861b093617c44ab8967946a10fc16e8bbc92cb223c48f861b093617c44b18b2b142610fc16c8b1a92c70b8c4b0c2d71471256e24d895b12bf257c17182d71439257e50182d915d1257648d84dd0aae14b427b883c92b7286c573895985ba2d8a4abcbb914620b74584493b8a62205449d8fec92ab2b6c9bb8815281e24e617c82e51271254e2ce861e83ff08940ff438f871e105a4a8c4bb222a0a12439c64d10e5253e2bd9338837f06fc0bc42918ca210820ccc199052125360de8178910f19ec443494b89624552497c0f3125e03cc58382e11409252690982dd16f5251e3278420928b20dc506492b85522142229cb0f14262d4c5ab8a7f16961a140f48452819f3f24067892b07663a5a497c2e9125d24a658482e7141523ce49488f2925b24b44a28ba71455251621e84431449250e5b2843d16d521464288e749283138c31d864d0aad24fe2a283a8927b4cdc08ac115022205e249dc0f312762c242868bca927714449c94913922630bc59d850b167924e616b8a3a926f0be416c8b1e926b42c43da91fe92672bec9238a02909317549fc45458a8a2122082c1af09aa0412498c49b10d524be16f8a2e88a70474229492d970a28842208b8c92573f24749492992523f441b48fd892530dbc1ba8fc6923300fc48c401d923600720dac1b52215249e48d889c924b18340b78a1692470f1493790ce92434ca4a22817c8bf717ec2c5491d964e2cf42218a0c923712ec259852c883340847d592930831246601b803b1cd9245e5cc8a2308822e4a393c727206d0bd625e82f4922b41fc1ef47af8f5e2b8c2888a8092272c9c602850d18052446871825e921f097c211490d967a28342208b349217130ca1549098836105c23d83fa920f2e5c577850d1731043e269810f067108161188204920b0dc4a25451d88de14723eac475231d15ce2b987d48dc70e0c371490387124fd2410c38d104105760ae933281f701ac07d49018a0605f247fc68722e11f262fe87c88d8f08ac36348fd801e434a2b5c01b0ad502be05580af093123ee16c8b1890ff07a443f415b85a24c2c0ad48a7914e07bc16648f988d60ff423448f787520eac25d8841802e086a335d30b0cd51f9e4b689291081173e3f381788a47147c29185ce833b007c0ce8b8091eb2c2c59f8b191646074459e489f963a2d5c5878b5503a22c922b5c56b113d23ce7f68fd706664cec1b992491c79218e431817c91e302c41d548ef80d2086a475cb8911d6289a476c62f02f923ae21f8ba282774dbc11882231ea504c609d8131005123a623d83a891cf18ac40048e58fc649b489648e39e6e38da470cfed046238f246fc22d0442385246ec25f0431078e25d84c30bfe078a45ccb9516c22bdc5bb8b9d11722ea2437c6ff10dd236e24183aa91b3076c05a815a8fcf1b0c3f348d7a4fe1a82413c289104d23565a5847114fd234e315876691a311d453f48cf9ee6096474f48c389a6230a393c15d0e4d233611782211eb5232e7b382591d2523260848113082d231e15a8d8491873944289489991321982460c4c7005204240c048bfa6e222f6116869c917708b472e48b9872e082245bc4e7068522d612881650b892256129825109662252459c1590bfd22be2a584fd115e0c0403d48b189ee17fa457c25304a2) (q (ReplayFast.packedGroup 6 0x14c30f80830c3a157c44886990a6a5094449895702ba390c0b684d51e0a3f3c2078f9f07263f4c13e90590fa244347a0415d8abe3fe2029c083161e0574029807903ce175403c8083065e014c0ae81e714261854292852710f6172c9858547053e18822a3c61526161494293887b0cee4d942d887190a8e3e243fb885a8c43079431a885b19623eea2e5c85b053e3f3c7dd41e78a4e247c447849b03ce0c3414a829f05563ef20f3c55f2635057602980790a42149c29280831c7a00c40ae887d0c4218547f781e710f6172c32446218c023fc426c82030dd21e6c2e9863f0b91174e2af8fee82bb057430a8fef0cb621ea1f9c2692641014e0418b0f07e6020c02985d50fe9014e1f9832f00f2149c29280830fea185443d8a130a4205cc448885b053e1b6471980530fee1a72229c969142511460b6915d1e090fce1f985d5010601e42938a1307e61854290852510f6390c0b68f05081a3fd444884070db23fa42a286b91fc611445a543f381062c3c03c861b010617c448f888f09360fcc293850916a62c745a385850f5a1c5c98f830d16490fce041861b0be201e448f888f09360cbc293850916a62c745a385850f5a1c5c98f8b25061626b4066855f167202fc750432f81062bda0aec91f111e114a041c07902ba020c30f945b21f2238470b895b284a41641c988dd10d60cbc13a408382ba01e404185d307e618844b08a348c430b8c31045d38a42149c29293590ba64ea48878e4b00ca09947b782591d36253492d45d383de17cc0f3826d04e9079e0f3887b1fdd020e1f985d307e601e4290852502ba38f49ac81ef20b24ea48878083006209b41328fd7009a006412e8f6f0646193c30a81e5266e127c31986d91f320fec2a28fe51fbe041c8e0464f901651f450d807313690fce03c85210a4e14940ae85f326160fcc30d88070b96193c0f348078be61494293887b117519be2d8864087e717cc29393590cde09d4136897503c905760ae83f30c3e516c87c895b0baa23742af87e79ff208c472145d392be256450d43f387e605745b682e3144d0fce1f9861500f205742ea85d28c9f190413a45d38a4a149c43d8a2712ee26f21f9c15d123e223c4ad849b16da0fcc513859380e626f21f9ce45054a0abc71588231c05096e0f3855e82bb01e40ae83f300f2096c30f90f9284a18742f78e1720b221ac10c8393065f005c13285d50ba6157c45e425b83ea0fcc32781f5146a164c2ea83f302de05cc0fa80790b262fb419786150a4a21ec3f3867726ca16c438c86410a8e1a7493687f704b608846fe47e7865e148429281e50c66037402989c70d3a2fc45f386850e2a383c0e08aaa84b701a412d459387e6247c447849b0b26193e51a862185ba2efa2c9c49b12c5147e203909487e701e40ae81f5146a147c0fa85d507e514be03989c68a3f07d403c8a350c3e149c1f983151556271c03980bb019a37c21f9c9c700e6157c7214083a0b2392c041415d8a4e237203cc0790a3e01e457b807916da01e40ae89b71c7a24a41718a2f1441057603c88eb0be2500c03c88eb0be2057430d85d907fe233c332896b1c2d01e62978b0f00f214bc9bb83f3126601e429783f3127514be03c81f5102a03cc4b686690a2214bc9d78a388a5f03cc3348511102a25c21f9c07907e64ddc0ae8b2b15c60ccc507943122c2251c29743f380f20fcc33481f5102a272c2ce8a3e87e701e40ae896d15b61f9c1ff88cf1c2e14c48e2943122c2137c2c9864f10c501e63108b0f07e601e431087f5911e247c50982d909362c72310c3f300f207d4447891f146a0b7424d8bbe87e70fcc03c94330c422c3c03c83f328662594310c967145d0fce5e48b2b00f20b8c521407980f20fcc3108a0f0c3d188603c83f30fea38f43108a0500ea268a3face3d03ea4eba1f9c07907e62caa310c333100e188448f84539fe251f424d82af07360a5c0868f0087e738f40fa8a3100e6270a03cc7f500f20fcc48f888f142610fc4aa8b4687e701e43fa8453142610fc2b28b4680f31fd41f9891f0c3e01e44cbc1f5146925562f8817c80f310fc0fa8be50be2482c1f6801d00f10fce3fa815d08a6385c0fa8a35087e0fcc5f247f5944a2caa1f9c3ff119d05760ae83f30a3f47dc3c48a5e87e71fd40ae851f12aa265c1f98a3f15c72c3c564ca1305ce2d5251fce17139609cc3e1819109ce16542cd9085093e3e242f08651061a05f493082cb0b8925564cb851f02ba1fd44aa8a0f9476283a4cbc15d132e19a633482f9148e0b94518499782ba25544b68b2a92ab25549bb48cfa12a416421984350a06392a28fd43b02bb057428f899715da233c51f88e0932f147c595851f1449233e28f87f50b3a265c595451f82ba233c28f8a3f14bf26dc71e4a3f8aca23aa28fc8cf02ba1fd430a8a3f0a3e006c4db86d90c76390a51fc7f509be233c0ae852d09f613e457b935911d6199420188e306ee0da471c497592823fba467c15d0fea114ca2d90f9119e126c51d897503ea385c9d790591c820dbc71c4a3b8b363fba4bac9ad0bb225d403a8a12919f1fd40ae8453141e233c0fa8bed0a1e4ebc7204a0f866638f47f683791f9a421474d82591fde35c47b748cf8fea057422985d90baa25d41bd83771fa2421446786fb1ff125d671f8e4106ea0dbc71b8e3908aa421471d8df1076e) (ReplayFast.packedGroup 6 0x8cc1138f528ba70b8458c417f80f2014c0bf826f0b26166c7c4458991c208bc4b7417f80f2014c2c48593053a09cc188817f0ba6166c2ca8f890a960c240be85c50862411c9658e5c8ba704ec2bf89a514ee02ec7658e7b0ba637da0bfc2730b3247140bf8f888bd303a413845898b2616242ce807900a60a742f488df06ce09cc188859b07a63e24840854b06120c4c59c85c51426076c47c848f11aa216c2079045208239647a884ef0c1208122c4c59d00f2014c14e85e911be0e4c2cd85891f12495481c8b388bd30d9c2bf8e3d1e764d642ce8fed0ba713541f784ef24ed0bde16e8bf880f317a42e9807900a60bdc9bd8e170b2609bc33c42f780f2164c17b864f119e1a242cd88bf080a1842344c265281e172a327c0790b36174c2f48e170c9e0bdc207910716a9193e2f48e1700f2166c308c32f14250bde2c985e90ba601e4029861105ee193c15990b28c9f17a42e9868900f10bde02980790ba617a42c986110d62503c135857102c617f4327841b0cae06fc17b46b18b26014c03c85d30bd21844344c5cb20b20e4c9bb86798b3622fa148c3130521184670b937707260d5c2cd86110cf24dc434e8173142519e659c908120aa4034206903f0c162d52308d357053a19e430893708cf32ce49ab908120aa18463088a128c9f4ffc029462184ca368400b84508c2305cc0b7927d1c0917a62ce80788baf0e4c1e983648ba7014c2ee895300f10a461848311052110fe305860d087d172e1328e528b9305f427e85fe85230a4428dc017034601a2148c21d21c621aa03cc0790522386402980790a360a442c9826f1179114e1cd84528a5f014c29784df0c2a175c43d45c3948a1434523451b8a36164e0298589862203322c1c4df0a55151e48f888f0622496c498452f911e0e2c4ae451f8382033228dc29100a601e49b88e1904df0994184854b24c23674137817d059620fa229c49b0537045414d44518612094221fc22d1cc910ee32d855e874f01cc0f6888c87030c4c2af43458e66181c408433f949a09c20f3c1e71c2d0cbe42d91fc85631a14060847503661b4c36a87a70fb246fc2c142918abe0c4c02941778b9212942e1407980f24dec5aa8a1302ee0a44305860d05c205cc0b78e0d163a147c732429180a60c4c0bb8b5300f22d543438a1300a62d5c59c855f220e390c2de816d08763c140a18a7e82ef284c03c937b26ae4ddc0298313283a22445aa941f01a6182c170817310b62c7428f8e6681a70a74721816d1e0a49f47e984e102ed01e602989f90a1201e4509817316722d4c4d680bf28e61612041c6850e2901e602989f900f2014c5958a13087e161c5a3407980a60e144d6801b07be15dc2848a1316a62ce496080bf0b0a1ecc35a80f701a60f3c18890a7019a3a82029c05301060ac43c4807905221674470429185622bda03cc08300f20f4c148805305622bdc81b8e1704e6233ca0783f111710ac61588327932e284a179c8531d450b5618a8a6a8563014c15882f916aa0b9c58742b1856228ec04142b18106014c15882d50106166c4bb81f5138d0b5616a84410522020c00d805300f24dec96089ad07a62ce45a080bf01ae03dc35886ad0e2e1d541798367068a0e4c6dc833d067e2c741d391fb1696375c8c542f397d609cc58142d580a603cc0fa805316a90ac617c937b161e08e4139940e852316740414189a0aa2e52041c0830312289a13cc6391c3106260418bad0312014c041878915ee2ebc28685931c81062604180530f122bdc13c89bc810706240418a3484fb0c54066408383122fb4029818901e6020c28682f904fa14bc720427d80a6020c0c482f9138e09e603986391c8506260fa808282ef10141c086ca82330d5c1ef4083961e014c564808300a60ccc5878b5514262d4c3438279062a29fc08e81e9061a2c9413e8177168e1f24859811925d60b542d94177831207a408e814d1c9a05dc4f582a50d820964996427d9e022c3c58e85e9029618442de91db28f909e658787411fe219e47f7408380a62c3c5648053161e4dec03c808326f236e41a2937b216609dc5aa8a1316a62d042b18687135a4b0452e87590ebe1d5438886b70f5242c42c4816d0c0e0ac2041c08300a62c3c5098279062a174453f811d167203048748f0510da3a8213ccb5316aa1a1c50985bd16ae227c33c8e43061605b453f843b1671020e0298b0f16aa284c58e8083062a29fc08e81e9061a2c9413c818905e64732041c55f010508e611c8a1705b6281a11cc2e7126d07ee7fe82af054a3c149078f9e82bb0a4485b40838e823ff2029c07906ce1804029945b21f20574041895b1fda38f425687130dce3f5c83481af1e76079ea1290588107020c587807900a6079c0ae808312ca4e742f985ef06ce516c30f86010afe3fb471e84d50a3609cc0fd879f0f4a086439a8f3b0fa2013c3638fcd0806103c7f28f01064e040c4018689052a0bec11c8f6e83cf020c58781e700a6020c4b241e782ba014c30f85d50ba505760418b0f01062bdc03c808302ba4e742f984530106284c0ae8083135a079c59c80bf1c86114475041e7810626b4029861f00f2176400d939d0bde03742f6854327ca2ce405f81e721f6215413980cd16060c2c11b8b2483cf1034207915d019d057604180530c3e17544b280530c3e17640418a1300f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x420482a83a90a56137c1328367283622c40fd83171c32034c50641fb861238640fd8b0a87531084181847b0c790d960298285a3b2447203cce1704ca22fa029c053030605548528079050a061400d83650c3e516c87c865b09c6127c0be819d0a861a621b2c3650752014c13a818302aa429403c865510d618ac888867f0cf212c42ff86c710790ea61b2855f00f10d962cd807980a645fc1b28275050a01e430f85d500a60a1403c945b222243cc85290f9092209c42eb818480f301e41d48af68a5f2c3c2978b54875301e45aa83a9050a03347c49371084b18347c643a980a607c41d4862b214a0d94142911100f210940c245c98bfe1b02212c27504d20f7c2eb8313061a442c83f85c916aa10943a045c98ca2127c2e444258ece2c3c1bf852f08491d0642c8fee8baf04fc09e8249062d14be16d8b1c8753029c44c436580a6061409c83650ade0a14029818521e61d041d4861f21f2126c7e783070572175418b43a98e82175c29780790752014a3a0c36500a6175c2b7911104e61b040c194410e4f10c41e745d787a60d961b2828500a618742f885ef0c3e06140c181550bae0f6a330c24f062d175e20785d686cb014c0c2813906c9109682a8b3886cb14bc03c8053084a16541b283a995ee234c7c4436580f20a142978053214a18ac0c1818521e60d941c9801b00960b0433085450751198609f88850816103c33a9125060e227a1b2c155003603ec1b284bb075304fc1d4442584e616541ed80530306152c0be80fb046a0614142807921e60e4c202840b08ce10922c9d11104ea15ec0c1944f04e113d67c4869d06e22022142c6610b3a164c0299111003609d4852818302aa4ea41428271111e13d436c472389f20f3a140c1f1050110965818b39168210945a546618b3a0f8c029859d0306164c13a826503e219840c246f58cea17b42b5419d827e04e40ce86428dab2bec57482db15cd164e2ce85930d9709d4363c57b07bd164e2c98053214a060c0aa93a90b3a4444a1f43a9827a0b041d4874711da0c5a360c54b02f9164e2ce8053030a060c0aa82750a620e14a0d85930c85031e5978b1705b62c2203cc0c700a643cc852807921f2124470b46b189f221da337c599124d0f8644784df221101e603c943284f3139439c40c7818e09e403c805321e642940c1815502ba19bc2e5905910ea392c136850307c220f494643e18b12239c45f8899015241fc1f0466f84f2385a310c6211be1193e337888e80f3014c0c1815500f2193ca2d90f91262385a330c5210a4a18e2327c07900a6060c0aa90a52752149c13a85250a42031c0c181850c7305540f080dd0c8615d419ec24d04e101e6029818302aa42940c28079027e2db416b827902ba385c3f08e4b081e0cf425d84bd0ab207ea310c2311d3d09e602990a5030605549d4859d04f1164e05989148a5f014c0c2813901990b5e17282d716f501e603c8053030a42940c1815502ba031c8798e170b961f8482c8e4b10ea012c25d8661103a22fc054891482bb09cc10b8e1680f3167403c838500a618e40c18155214a4ea40c2827505ea04e40ae852f07be033425b907f259e22fa297c0c7030605540c2864302720784852932504e219dc0cec19d062d05760ae915680f34dcc029c05300f10fd63a186ed09590f662bd907f02ff03a49c1407980f22bda029c05302fe162211fc97d05d2270208cca2905d22ec2029c17f00a627e403c8053206e05fc57b8e17119e0fc41fa823f23ee0464148837f1b71046608c8392870328841748b8c847f08fc0bf80790b122bda11fc17f00a627e411f422b9ff2390c1158f40847f01e40bf8b95137a2bdc81b805304e60c440b080cd050606d605e8a9882ff05fc0298599070105fea198053047e09bc0bf852700f204840da417f80f22bdc0bf823f0b3a142427d88bb28990cfe5cc82e9144508fe0bf8079047e2bda0bfc07900a605fc475858723ed05fe1c5807900a605fc19f858711d50cfe0bf8079067e386457b433f8b3a01e4090805304de06d62ee888f123e1484292893101ba126c00c854f07be0e94148417f8b3a01e4298903715ee05fc1c28db9027505fe03c90370b3a14c41b38af700a60a741c287271b7205fc46783f1052105fe70388e28277252451582df143901e6310805313f204ec03c862102fe14ba03cc62100a627e409d84e10c4205fc03c8053067e3e242ee888f0b26246c296914709f20f6439c81b5079d164e1c5813a8a8f1084211433fa2ca04ea11fc8df26b104ee029817f0702014c09d826f00f23e24029813b0c4217742a3413b80f2014c19f8593027608fc327433f80a601e40bf86211fde0cfc46f8f8903e2193c1b3891b1146397481584f90656247c34ac7230be221da19fc0791cba014c0bf862100f23fbc34a8367123640ac31483e104ea15dc1e68309067d1a5672e9019053a136c7aa86950a3e20b2344c54310391886029817f0702188233cd2df260609c2308c0c1017e2642108c2111a421bd405f90ea84fb09f42af4227844e184470a462180f2164c0298f8904de18840bf829d04ea09748238e5d1eaa0fbc95c82108c4305fc298838b02fe18e40bf853106ce01e402985931f1218847f788df0c9f3e2414e8309221640e494c90188bd315ec2f4417f80a605fc2ce89f8844f08a41138e5a8c23) (ReplayFast.packedGroup 6 0xbbe88881850896014a073c053223a11b4a0e804b01ce137c0fd82ef0f120c44184836506260cba1b2c8e922390cbe81f90390c1628ac5d889c1176a2a745bf81ed02de1a1487f42efa23a23a482a41fb9372288c5cc8aef172e0e9c5c840e780a64474a0e804b0a5644ac98384f70842195c07382710fa6078444582ef03f61e22177c04b20aa245c7f740e7a23a0c0c07341fb8612039e23d90e280fb0ea402940798cb2157a025c0530752014c02581fb0c3e092c03c80530096061488e81fb043d01e617783650096014c0fd861d0be217bc87c945b0c3e509403e911d081a197403c832f10760d8c218835d20b21a5407381bf04ea0974138843f046a0c0442d8a09141a28644bd87d513e10cbe505885b065e3fba03cc1fb00f209d2177c3650096014c0fd861d0be217bc03e83d506ba20ec30f911d11ba10345058b27134a02fc42a41fb80a607ec0c2911d0816014c25081fb030a014c88e81c50b3a444487987e3030605549d4807d0c561ac408d85091c3249d45938b2d14ee0ac459841fb80fa014c02581fb05db13842ce862912361a6430d824b881244720fdc07d00a6167413d891b050a4474284804b03f6186c2f885f304960b142508113023607140b2869d1efe3e240b9837713ea28f452282b11491059645181790bca05948de87fa8227044c20b42c584ea03a4580411382262422125c61b0be617c42f7891f050a44749b8914711461a540bc816504aa2c0483f847b075d07ee03e804b00a616741f08285223a185426f81e5081a14b427c80d326e213d445f885b1415034e18186c1221641fc580407d8096014c03e861f223a0a141eb827500f2103430f911d0812097430f865d07ae0f4430e85ef0aca516ca128367072603ec864945920b206fc0bc8271002e006421f85a507860c040d1845d10a25174758407d80fa012c29382750a4a14840c19203030a006c31c407d80a6012c2938385071609d412e82850a120d9c30080d303f601f434e8f7f10123e240b98033120a285434f86a30b0a418438d877b0f5a12bc17782ed089a1c5c14f85eb058901f60fd80530096149c13a80d3070a0e2c14285210a4a006c132826904ce0a0430d891f0d32092c22984a10f420f0c6fd8cb31d763b647588e7f00fa3a3a0fdc0530096149c13a828503f622fa212c65d03ca18d42ee831683f7099470c40d387160f44142911d0a4e3fbc9b8908104ca415470c8a0d065e071425085a4818f0f5c06691810abd012e02983a906ca034c888818302aa43cc3f181850c56109434e93711f1207ec45f80c709ea0ddc1b194491efe130402582c0818f04fc06341fb81a606141b2842500a644440c1815521e61f8c31583d704ea447420583671f124dc434e87e11efe09c44a78ac3260e07ec404442581a6014c888842521e61f8c2e581851c2e17fc310911d038a169a310c18500a644740e2846d046a0f5413988af0c42102c41d462194ee26945948b2715fe1c2c130c70504c117fe069911100a6061488e81c507ae169e13a844b8942175a212c0d3030a014c88e81c5222243cc3f1862b0b3a0bd4458827504d2195c2eb40d380a6034c1d4d0a9223909be16f8a3681a7034c1b2826f117e1a749b88f8902e6109450b426f81a609bc2c4836500a60ea425087a11d9a411c1e1891301821ebc53b43c387a218442d243a980a60f5484083d701a609bc2c483651fde447413988af0752102c204885b0e82285a1d4c19120722c9a137c0d306ca014c88e84a10f420ea42058409065e0f0c03c8e170a9609bc2ed8301062d0f0e8838a168753014c88e847b259e1e841d480d306ca0f0c22585a68bb7097c477444b84ea01e4132891d0c223b5473f8dfb08963ac22d3d05512263fe21e1c053223a11ec96787a109420ea4069836506ce0f441c9827527d6097403c843f0b4a0f0c308840d1daa249473a45a5966629e44d38b3f28fe2cea21fcea11fa63fe47a082111c850ea602983d521021e841eb80d306ca447413988af07522254205840906120bec19785a70bb619a42d280f3087e28122edc5ff0b4a25fc2ed8a048bff260450585db817e18822d3ca3d0b4a28ca1d4c0d306ca0ea42d3832f02e610342ff903f1cc6176c1558d2d0c2237ca2ffc83704de385c593934d1679169e2d385db1416184443345a7947a260c4fb80bb10cd0ea6479905513a2188459340d380a6167488e836501a63e2425093710d3a05cc244847b117e284450a897b13e2020c50c41fb8066133c19c87370d4e08b448240d380a61674298911d04ea0e2c1e8836706ca099484080d303f640e446f89a7167a2834173885b28aa071405d8a7883f7014c250859d00a609d4134911d05ea507423d81fb274a05f20fdc0530b3a14c488e848901a609d4133941d114605e41e8908104ca08d4236838b06ce0d9427b852b099e137c1e183a903f50f0e81f8e190c224dac75843a9883a17f41d4903f1b92182c15584451c32169c3be43a987520c2470c8b3f14f22c8c1e19056875320dc4979101146d034e2ce80530a6244741e8919700a612842ce805304ea09a488e82f5283a0ea429580d302fa0c0c23d90e081a71674029941d0a620d947f7838b07a2420482a827504ce228c0bc826501a6058c0fdce191219034e2ce85310716014c13a941d05ea44741b28fef07a2)) (q (ReplayFast.packedGroup 6 0x8649ba90e3120102be05786428c5307843ee818081bb1a6430e852101b91886352800700fd18467f58e9b07723f322ffc4d5267a146219ec685235107fe26a81fe83330e1c4914025804a0662070c0e1067917ae236900c8bcb07cc40d45d783e2210a2e9c1eb155d06f60de886e8b9f07cc415456983d615a22dbc00f193d0fce1f9817c8b4f11c454c417f8af605fa2d2c0bd15dd164e05d8b668b0302fc4ca454f810e0214014452b95be11c4621451b870a0f3a283c11505251136995844c89ef018406c44af895e0f8a10bd05920fe085a27ad26d0391107e00d837f083e0f7a257c37f103d12460dc828888d72cdc59a8b191646474c585445f8b6e10ca162c6c30589116e35f812688a73a1c1db8fa4889b30b42388c44889719342c0443f950602f44d8443192164a3427193e5261a0f3a10bc7c3042e4dd403283ce884b3f3c3778412883f038c1e7441980b25022071c0e30de10f8608a85b88323295c0c843c389ba25aa0ddc1bb02f10e9e21090e68703244410d435f8a1a161208bc11708bd0cfe05e80f4865f41ec46242f58cea19ec43142ef8bd2416483f42ed8a820f242e742df896212ec25e86c511490b5e0dc90f6823f047c817900906e6407a162c63308d506d60da89bc8523277405d8aca8507182c3068ed6847f0e944254239985610f4610422b800205e403d80e30051089e05586a883f71b5416b80f305be2d8a0f3c10d0b6506760ce89d0837f2cf42e98a0c827704ec8fa419d906a4b120c8c3c902f105962f786f482c3184453c80bb134d057605188968243078446c41199fa63a841dc8ff4822720dc4a28a3305ca294a07bc50710c901f603e8939125d034e19f8aee8193197c84b40b38996032203ec239125d014e2d0841e809701f406980b30096187c1258052809703dc02540fb88164472025c0d30166014c88e824b0816061407d80d300a6447420581850166012c70b8589125a0ff446740fb80962bec0258aed136e280c2218e3d262e397a07bc05307ae034c88e83d101ee102c0c240f780a60a1488e80d3009607ec07b89a11406012c029840b0f42046207bc04b03f6014c88e846d050a03ec3c4831106260c2408940e78032146a069c0e70166034c0c28053043e4472069c0d304ea039c31580f70166012c1ee857b024205745768afb15e64bcc21e904682bb0614029911d2222042487987e30c56012c70b858905ae124482c83cf08b60a444a180f28243039c0c28053223a071414280f70166012c07d8aed13422bbc53980bd106103ee05987e681cf02cc06980f700a60a140258275136e0f74721857b01ce012c07b89b71c86014c88e846d01a61e243d0848708f60c2407d8af91342280c5778afd15ea29cc0f6868528c503ee089833e81ef014c05983d10726034c13a911d01ee18ac87981852222060c89d8001038a03ec99c86570bae09c207bc0530166034c142911d04ea0f441c9804b01ee187c87c861d0aca103442e80fb03ce06fc4d08a0315de04661d38a7281ef014c069911d08da0a141e8804b03f603dc3c4831106260c2408989a114062bec5398afd15d607b434180bd1625044e08c823f02260ba40398a9d017a37ea089c9f3145a287c0f580bd268103de02580530166034c1e881fb050a0e4c82a8395022608ac57c89a114062bc45e081ed01ae1d7c35b87a101ed044ea08913b07e210bc49f40d380a6012c05983d701a6061488890f30fc644740c1815507aa18ac1af876d02ba071457689a115de29cc05e886681a7012c02980b307ae26dc13982850b2a390c06980e78c3e43e42ee895a81a7014c1eb804b0f120c44069811301ce26845018aef15f629cc22180bd1065044e02587c302c224b40c840e7809608fc1418227130a503c1978949017a27ca069c38115d902ce073805302260bb4029811301ce16741f0911d01a60614206861b0bc6247c0c181550c5643cc35882c50fc609ec02581210a124d1c2508643033a02cc1e7927505dd034e17a80e700a61674089804b04ea447423d87a10b3a0b141f0827b12360484069861b123e23242f885f312b62424148816504e1034e30a86d903ca13ec27c80d304e10bd607380530b3a0b1488e827507ba0bd40c28593038a112a17ac0e7009625ca177cb8f170e2e2c5c18b730926188c3428563063641e2089d43b01cf0e2c07340f781ee02f453940e78096048407385270a42149413a8113030a060c90186388227014c25080e70a4a012c090805305ea186c34c85f3111e247c29383d1050a18041b3850905de0f0c4af895b06220c2408982b31c0e1062089c88f123e044c428854f207205bc11a897d145a27cc3ea8a1e8787012c284805301ce149c1e882ef05ea0a1482a80530c3617cc2f883d1223a044c23d943d11e20eac00b85e48227186c2f885ed223a11eca1e8112874f02f442a42f58a4e0f44142911d04ea14840908509081a197417782f52072214482a816f0552286c188832b0aea109217ad11d0cba18541e885250a421e448408921127e15140f280b123121c64195864f11120c5a177c9b914462bbc5cb8b91173601cc0f6856301ae1a148b440e780a60f441eb82f504ea447414280e721e6061488881830fc607140aa93a909420bba197cb9915de0b7c5ba42efa222061413a804b02420bbc13886770339) (ReplayFast.packedGroup 6 0x166c0fe827d1d2107f67d680ef0dd61cd426d859b0dee377c7df40ef81de3f0c2ce8fc509ba0bb41f78fa103fe3a447e28037214609647d681fd04f20aa477d43ef81de3f0c0ff8e911f8a13742ce838b25be3eb48518f6485db4b7c7b241ff81de3f0c7e280cd062a4932077c0ef03c23eb494381ff1d22012c020829d1f4212047238efb22ba42ec051849883ff03bc0f08fad03fe0dd47de41ff81de07847d68fc50b361bdc7df83b9007e026479a84d5066e1cbc83482ed1f4107860f08e9104b23d947e281ef8b361a220f0c049019602a40518fc50b3646ac2af84a1095d03be26a80991e6a122c25681ff17c61db493d8fad1c6a0a740158e911df60e343f780db011503b6030862681331f7471a8fc501323f0c8b584fb0b321fb42669364813307bc1328f6501da38d47d0809904b23a4428f8efb02d60aa495781e0813307bc1328f6501da38d41188fa109aa097469e8d3b095a1b94373907120d21ec47da80ef07de2b9c15d93d91d22026421543ef81da38d40f782651eca097425686e520e21ec47da80ef0dce41a47d0823109aa34f469d82a91df64f6474880990486129c29c85370a320fbc28b41d981524b52077c37906e63eb422a8fb281db018426a81ef04ca3d94135825d1f4208bc076808d06ce03bc1548efb03b23a4404c82590eda1b94373907120d2090c25385190c1a3ef2077c06103de09947b28fa1045e03b4046836709aa09ac12e8d3d1a7603bc15d81d91d22026412c876d0dca1b9c83890690857090c25385390a6e145c2ff83ef8d0e181429941d99a12391c24c40ef9f4214247de861f09e903b67d0804100863a4477d82bb04b2360204bc4ad0dca41d401880510d221c4c1f792cd247603bc07686870bce11040a680970f6647fa04bc77103b2025c215450f89aa08c425683730e0112e626a870124f50fbe26a823106e601443ac41ef87de07bc2878e350b16487c25884bb11490fbe1f783930a1e38d490f84b90c321e247d0450f87263f0c25c850f095912e625c8e9104b215ec7b283010606176a1f7c2bb0d2a0fbc71a817b0bf6487a34ac3ef225238d21f7c29d07263f0c1f7850f8dce41a4287457b84b23f1438e8f648a1f0e4c7e1823109aa1f0c7d9827506e620a20f0c1e107dd13d630680f289733e841c98fc3097238d428f8efb09021bac35286dd0f863eca25cc58b1a12487c25881570d510e4e2ce82748133026c04c8fb50de63d92176c0b91f790b2e0818fbf07fa3ee20f0d08d024d036e02e800d01b60a220bfc4f525660a6208bc1e10e4d03a6074859b07520f8a074c3a90b36344c0a483df0d2a41fc186817f1a26166c0a483df0af6137441e84e5227a12c410e82cb0d2a0e4c83f80e90a1e12e4186817905da045c021942c8d2b0e5c02545bf9d3a0aac769458da4820cca2b0cff3045e1a522a8c3090345151e12c8f7288a7033c14f84528a5714ac615450f8b360c542af447d89be19342a8858d093e151a1cbc38707c508562cb889c841316fc54e8a99268e2a5c5488a73042a2a6c1ea82730b3a2a4c543839704125094545421595322a449a38a9709422a7c23e82150a3911f623e89f30b7e2a742bf8275009629cc2b0884f0a12143c30f942521f22a3c2ec8247010e021406e80e10d6116fe3008a730fc22a3c2888a99094244749a38a9f08da2a5c54886830fce10f454a87eb15364bbc3d5879d0b7d1fae53983d504e62a4c54383970412503c54547e795222a3c53987dd0fce0f541398a93150e0e5c1be8209068e2a2ca078a948fcf14c42af90468fc31f8454f84a115311f863f38a7315362a4454c835f268e1ecc1e88a9701be2a4a3aac397178111f654c81670f5a0f5c13a816708fa2a4c1e887ac88fb29cc1398a9b132607b403980d701f21ab435a87550f662f045488397152e11f454f868523fd15862b085950fc20f722b0c56115361f9e1eb8a988ac31f8454985610afe1f9c3438a99223a2a44250847b153e2a5c06f91dc8fcf1f9c2848a9b0fc22a4c54c911d094211ec5488a9f07822a5a3f3d45b15391f862b7857b04e91f76037804a8b7f05a490c8a8d0b7e0c2454447d5870a4bc21f9d1e707e51f4e2a087be8f5f38847e647a9a0861ea480c47ad8122012a3d4c3b91d991e4627c838528691db601b82008eb300c4934471b8022006404640eb80ba03aa260c4c11e9240a221cc35908711c668c086388e2f157c8c083e28e0b1d841f5445388a60ee41d98e8a8c2f13841a144f3a82a0d0a260c4ed09e63d4a109c4ef042508fe11f8886803b14c448d84c109ba4d7400e86990c2d17ee16685fb2269118627e8362816302c423094908983130425c852c8deb4dc41178f8c8de3136c86846d5a5864242014c1ef00da00a2230c461075d1b1e89686fd0b6a23920e8c1d115cd117622e88f08d873b5480e83b920951ade33a89408d63131c32181808d5344b43f588a68d2b1a547f946a39f1a1a741b988088d3f134434f45a79752169c5ca46798cf22f5231bd20d2216095c31b84628d3f181c2e0469584423d5a33ccaab08e22f9a334c26704910a866dc82a08c9f134c85c463987ae157a0e8caeb15fa2ba40e88afa8c6b2bbc5728aeb15e24b7457a445f85ea117c4314633892a125c61942df8b160b7c90f462b91a22d5a226c44d15962b842378adc8433))) (q (q (ReplayFast.packedGroup 6 0x10a46d588211af60e5c65c86db0e250e5e6f4801d050a166c1cb4429803a37a44108d7b00e2510ca05925503b234146f28d25197208942d286eb1ba21cd41ba9232803b37a403884291bca165c2e2801d223910a66ca8de9104235ec0ffc36b24a641d4396923280e337a403886051b5501c66f481ff1af601c46f28391070a13742cb8c871b2a1b7439e874b25be02069ef8d2480e310a465c836700e2321c1c391931b2a3494929906f27bd01c60ff8d7b085232e41b380711a4a4f7c83b872d1c120ecc8ec8ddc80e308c40ff8d7b09b610a465c8367019a33040d280471ab600c41548e1d00e202020ffc429197207fc6f4442986ce37a424a80370e2635ec410837f0716321c6ca8de50462494c21487430e7a1bb43a584ad017e4ef2389c4db09891c0624b83d707a62e7236ec497092a01441b6834e8db70dd46e846d78cee0e443d094328b8b0e441f1425384a614dc2e284bb0986055c45942f7810e0214097881884df0bdc174826e85ef0bdc52946d5908a0fca0ddc01b001a005c0aa81bb103108f607a86af0f3a0aac11e46c187ca40ea354c5ed0c351a961c8804a8d2b062c2e9469380d221aa348ce851d3e3a6474a87f31cf11a3612c87b0847708ec027c0310546013a11dc2a5047513262648221045e39f233bc2cf044208bc7ac4665871a012a320c29f05523bdc778836b1de5184e155803085af2e2c05d8ac083cf19042f9861303ce0b5c905831683cf055c89b867703ce46c216bd40d0936097c136858b05ae176a309c157281a44dc17e887102f2097c03241e78c26079a320c15724410a3e11388c082b70044147815a8c431964926460581d214e2148c291172917fe2a188248bf3150413d45e784ca152c10585da818706ac15786bf0d561bb4061812700e60d02238ca8101762be20fbc47103ed083655f820d13f5169626a82590ed9083e05c8375041d15ee210861c8aab155476e4575856649b22a8c1030da914e62a092d68707018c1c1808c8a6f3674360428d897a0a3410e451789da0dbc28c450f856a395a282c03b068248e431086ea89e305b409341438fde050a215c38d01210ec62ca83e282870e348ef925d0286036a176c6e90f361bac01d82af0b4213c41d8402180420bb2105c1dd085507361c3820a81df0114077406580ca073208bc67b022d10e62fc843881c315d40704431a83210c21a8c4e310e50cbe197835089eb2f3c4e18aa316ca21845e344f382c208242d289a0886f03a496f43ef862215421b0c437086a14041b0425b8bb2149430f42118262477a018c0311e4d082e1e290ce8063012c28b825b06c639dc1088f15072e096c1058f2500623c4428b855f2302143c0ce43638e2e0332108c0311e22082c792836b0a2e084412c8eed0dee3c841dc8e090e5a1cdc39790610dda41a47838d5504163c940188f1103ea48d414f82db009e23146ba8ee08423082c79280311e22145c783822f0dee486c1dc8f20806300c41c58210845b42bc36b42119e4e19bc01840b38036011403184f301de0f340ac8137032a02ca018c0311c22208479340319e4a0844793851700620fbc78d40319e4e139428b822d009a014478a85391e4a00c42bd84ad0dca41c43d8825d24c6141479384e506fe48b427a8362845b3c9426a85371e4e08b4783457b9e4e139429b8e770a2e096429c422d9cee145c3448eed04b208b478f4539a5be3bb2119c2330c1a05cc3ef453783fe3c9a28bc59b1e4d143e1ba8f1e845b05cc116875884fb0184046427b81d2156212dc25b071a3c4212dc36704b61e9439a923284b7082c7928f07045e3c7c3069235070e3c52105c20b20ca3c42105c59d23e20e4413d91170e360cc412d820b12120f8a12dc59d23e20e44a33861a84230dec78f40319e4e3b8410884d500623c7a108cee104b639dc12c8f271dda166c2a1881d1e221a4c108425b9e4e088e2cd827c840f0a7c0274031844600c41038f10806300c411182010dd61a9412d92591e0d0f2e38b819c84b713941b3837b06e20d0c7928f15001a004c2cb84f924620f2c9d085f104b50d661ac866489eb42cc2e79288870309cc1c044cda60a1c8c294415f82be0b32095c03d0256439419d444b89c611f422544c7899a46c400d8181030a516c30f90f9010e131c13a861d048e17bc07086d8899b006c2668181030a021c26385212362392c29282750b9a0bb2266c18510ae148429291b122d6006c04280871182186c2f682ed04e903661c680d8821f13b408744af96ae11bc59c448ba22202ac07544419f9e1fe2215c1db107d107e2d182a50c0e1a3a1f7c54110390e2614e8d02864b0894794429b843a12f414d42f58be64c4418182fb26c90bb6211864101c10b2e3d08b0e840743e4a2d893083fb1284400412385ea10ca038c00700e2048a090c121110e0b4a096c22d055204b2040c231090205ac04041e189b200c4155822d04050206346808081df018c1c1808a81330e249c6409784423592027c0991e6a013c1108fa0809f3f1407786e503fa026479a88211c6a013c018859b09ca4b7c7b2907703fe3a4404b83dd04f20efc77d81e11f6611547da832524e650241db82ca83c3026479a907506a20dc47de409783c234f469d837f07163ecc7e180970a1d07fe2cd80cd0abe012466a86db256646ac8c0841e83fb) (ReplayFast.packedGroup 6 0x7424b849506e201441a7873f0ef61114223860702da378492f8ce6842b00341ae8d7708aa369c10a86e319010e76006835d249235da10ac09b001a0d746bb8215003a125c2498477073a1d34836878f279e36ec202848d19cd11de006847706f63784270802d003a124c1db87391bb2339c1fe816d055e15446dd44778136003400e84970926125423b84cf09c237843038231088a1dd43bd90770f460e8c253851888ef003424a84771b761014673816d088e1de43c6848d84ae0ff46ec4477801a4f2c39c8ce686bb0854006801d09ae00e46e683450e2637846d380151b22502c1ae8c811b760ddc9e84015801a007424a8369002a1cb439990750ef61b74223944719010d7624b8493281613e41e28c8106ba0ddc21bc3f11811085610a8367001a00746e68d7706fe0e2c1c68d911bc2320492984d10c0e41d43cf82310a2d0d261bf83851ae50856006801d007208541a4803906ce003400e80150e5a41d46f08d9107221b746404349801a0e146f0801d0072003410ac3451b9901566dd800d803a088c00680550b360d9c64a849501d210dc65385591922182c2a0844519421dd483b93de80ab003402a85f903df125c38083d307ae307405f89e680ab166c00e81ef00aa135c0068367098a157c31f87170cbe367a0f7c4e5001a0d9c111801d06fe0e2c10a853903dd08561c5837f09ca0d9c24b8493092a08546c38c9d1b1a026c30384450eea1ddc83b87b927be0e8c68884ab25c209e631f869e842b13949248497092a0854929834f00a231f210ac73f0e7a1dec3a593df042a4b940408d1e842b020468c41ef892a368c6bf8d9b02ef181c409925280ab00341b38497092a03a402a8391070a318c6af8051069e1cf43a5859725be429c047cd0d27be358a02acd6b04463264006801d092e35cc303805507a21c6430f8ba115ae030460f40558c3e2ebc4f780bf1855003610a800d044600740748055011e135c3898ca719560ecc0bb8caf0b2e1c240cec4930e5a1ccc83b878f27be07bc23b4177892a181c1ba84450ede193a047c0e9092632646b783b7277a1d3c3a686ed0f1e11dc31f8037011e35cc2468d40811f165c48d855680ab0074111800d042a03a40bb827900aa32646b5808f1ad60dbc1a48d72811f125c24a808f1a1a4f7c3a687490ef61cec2229253069a18046b984eb2261023e2a1808f0339015613c80e909ae015465383690a024f7c2d28c908a03125c24a874920ee1cec396840199f20d3a13ccd5f00aa32720bbc0e9042a05dc0068223003a163c20082791ace4f3c3b2874b27be1694686427981d213c400e8223001a05dc10a858f080220bc2808055194e328c9e782790eca18fc3a592a927be175c648458f9996015464544f18b1e4c0a13cc01d044616849e7906d0ec21ccc3db8dc50d3e313c3e28cae842b00343028223003a32846b18039042a367c6cd83450692368a10ac3b90db600e40748d9b068a368c2cb896a82ef00343028223003a05dc10a803504f2358c6cd8345892a0d1213cc01d04461814006817709a2085438984f10e9a4ef41db827889e3085427881768b4b166c96f44f189a21c4c3c7825704f342a46b7425789260edc9dd421582ee3264650803d09a20854399833906ea329a10ac59b0f1e157c31f84290dee32aa0bbc49502ee328465784dd0b2e085496f9413192218049ef8ca7192a1d340b7877b089107be648863f0df505de0bb8d631b46165c926863f0e2e1bdc6cf417780aa026c6b98597092e124c92682150c7e14d4a0983a30c021d346a0879b055a05da02ac4d70e25003600e8223001a181402a8257055e09e43c982590cde07bc68f42798b361ba43cd86e520ee139440e855f25be18fc0bb86012826368c9ef8d1e84af19bc657405589ca1ce43378ce2801b13943028223003a12549248279001a334c6288c8b00aa0edc66f83fd19b6335c303837b27910156272924918a208c49de874f0dda166c2d28689197d003600e82230c0a4eac009800f001a139492491ab00aa095c2788505892631ac63c83b7213513c615793d70dd61af42828d9f035613c46cd450589261b94374879b20ee125c04d93bd07460edc255805b1b85095e24b8ca1189e4f5c372907520ee4b349ef8c9d1922150c96f82570aba18c42fa4055803a088c9d584e5249213441fe8055194e328c38e8c4e80ab007424980550e4613446d78231055e0dec0b685048e4742449f1876a8e3b0bb49eb471789264fc41dc873080ab01546374713876a4c049de46db892a135c01c833b0e5a1ccc83b877b277a35246cd8d7f0c160da422246ab86ea370a2e2d0bf24a50d161ba8345002910a624983b308ed0fd605b80cd0787157c1cbc6710926073c0eb8667230245d462090d513d901c61b59252803b37a4038801d1972047e2cd8362818b4e24426401d803a34946f480818b3610da00ec0811b56007464380711bd2096406284dd09ca4afc6f2811f1b2a0fd492940c5810236ac29c8de8810301c46f483971af609e42728031018a0edc6ee83fd1b7e4ee43b2874b25ce0202062c071072e35ec6f482790062139400e8c87005a4ef43a7874d0b364b7c355906d1a4a4ee412c80c51b7e06ac9e34397803a321c0388de9076a4ef43a490770b361cec39686dd0f8236541e18de4803b37a400e87c51bca)) (q (ReplayFast.packedGroup 6 0x165c9ad4297818a00b40178d771ad60dec6318d6f06ce0dbc6af8063052e358c10a81a919950a5e2a083c506ca0f6a0dec65b001903160068d770cb2157c2cd8d7680a30f1403180c4805b00340168297076e0f4c02880791aed014601681bd052e0edc00d802f00a20d74665800d1ade363c86184390b5608546b193e51aed0ede1db802f052e07bc1ef43b7805e01440168297037a0d748c086391aed0d76665849709260d741e883b7158a306c0d5847b1add0ede24b83b70676266a1dbc497018202f44dd435d892e0d7456a8c1d017a279a1aec00d0b7a19b424981cf03ae199c1ab8d5f06ba27746128acb035635bc32e8c2d07e219140e3908e86bb0cc44ce833b817e0822198c0c1036906f614b802f092a06f41988ad906ba3082198c497092a0f445698c19017a27920dec297005a125c2498495037a0cc41e8847f18610cc62498495187618cc24283d30abe35da0dec297005a01446b7833b092e12541eb83d12302157c60c81bd03910a5e028802f0926125414b8c0b181a2ff44e980bd157611fc974429780a200b4665802f001a125c2498495052e10046b781ab15722afc55e885f156e0f541db8d631aee0e9427192430c5e0cc2200c297005e1004202c49308f62af45ff80bd13a91006028802d1996124c24a8c0f07e235ac6b393b90ec61ddc223816f1a810a5e24982970912120c6074297852e00b46b78051005e125c24981c9032e30241e28bff076e358a14bc02d00a2003424b8493052e46040e481dd032e30241ea84311aed0a5e0288493085100b60288493005a0a5c2368405080210a69748c0e880311b46c7800d06fe1002202c7a10059100640b833b88da124c24a92e918750a5e0068409001a37640cec59b087500b600684e7005e49240ce837f0716100c0168c5118ce31bc9e28048805b00b40e38d8704674f2c6c141c7838e050c39f93cd1b5d00b60168493092a336c6678ce319ae4bb42528233198d067600684e72492124c24a84090686100c008819d0676314466f8cd719b6100466182b50b62143c14b920d212a302a200c4970926041c95b93ef0eca333c3a5845519a60d261db93bc867706ac6e18c79279636ca0cec493157e4d1c55e405180a20034017840f033a35da0d4c04301190676006840f092e06745c48b8307aa0f2a0cec00d04b20cea028c00d005e0144207819d035209646bb833b8ed234320d4c00d081e0e1c63184ad06910676006840f0dca41dc0ce8d6324aa343412c81a91aee138c38094568353003420786e520ee06746b192551a1a09646bb83c5001a138c96a8701248606a4203913e80a300340288129881e357a028c00d0252014426f804d1aee10042cb833b1ac5013624b8495038e0d3c631804d00861a2a028c1291aee04a46b99253080201446b14401801a1cf43a593bd076e10346b7439d8fa6003219dc65b24850cc61f183dd23020f1c4318aba833b00349de93df076e34346bb85ff1add04a6207800c8093494c0e38c7c805f00340178c8b0092103c64c4049805e322c0068493067632740ce8ca3025232ac0248331056e324c730923286630cec64e8129195601240ce8ca3066200bc645800d092e124c24a92330e5a41dc3b092b707d20fac64984ab001232c421283a3241a425465083c518610cee19d90750e5a1cfc8368ca706d200bc645800d092612542038ca307d20fac252800306710cee19d802f1916095c36e8c8d2252313a19dcca7092e12540b3833b193a0da41a2c401088e128c9fd87748677329c0948cab02ce125402481e1888e1dec39992328093329c1ba8377195e0124627419d805e322c0bbc407001904a60178c8b01fb103400640558b52041c955402f996a00bc6508051813a0032002c375000900be0178c99007a003465a8051195618841ff8caf1946329c1ba84d327a64ee2028c00d005e326465a84e30b364b7c64893df0e9a1e3c6628428805f003424a840309ce328c653810327721dac3b186bf0eee32d49248c4f005e05b49e5812908920d9c1bd829d0c0232bc32d894b2261012600684df281632841d98709196a165c0ce401d86d6171407e40158a7e0792006c051001a32d40068dcd03c20154006801519ce00741a293e30ef9005600e81e102ee0cec0068c81002a01241c1433b801a36420f0c01522ca00346f04143892a05b41b893c1038d015600a814322ca007402a833b073a4f3c3b586ed03c2354a1cec0150286015419d800d003a4f3c3b187771b9a0d1624a839c867700346404055802a101402a41c7892e12548f44015802a003400e84a709ae00cc23b8345038e4f646d383b30676131439b86ed03c1071e0e3800d1bb113160068d56894f00346bb4345838e106a00ac00d1aee071c0068dd908ee00540068dcc802b003400e8c81007e0d146f0839101da00546808d571b220884155940b0eae0ecc6d341c7838e033423b408f8152029c04741c7838e11da246c033007a314203dc36706ee0da463e8c67078a13e422e807a8803125c24a8369088e1dd43bd90750e66100223bc051001a32d21cec60706f611121aec0bd13d1095e24b8495253d085604d849709260852028c00d00a2373210ac3b70f16095a028c00d06ba35dc00e82151b22014464081771bc213841ce4177892a0dbc0bb4051801a0d746bb82151b22) (q (ReplayFast.packedGroup 6 0x190c0a18bb680d713e400d800d09be004c023849300ce1e4491887d5058a109ca2883cd099a0f54530406780d6019c131414380d6006402381b70455048e00980fd83be1fbc2ad87e923bd03b60098047003a360c637806303be006c321808a81b712540f0407b892a111c024c493092a1dd43bd87610e660fa42528338805b003401682b9009100b601687ef002501260168013008e036c044402d86ea00340248c6f24661cb43b08055005a316a024c37509a6125401983390e661dec2238167005f1c3414e915d00250076076802f001a00740248db7080e338a024c1ff009101e62038cda803b01240768079003a371a03cc04901da125c24a8369003a354c0b78344809301246b5800d005e359c03c80491ad603b46b9836f24a601ec00940ed801a048c0768599052d005632484df2742005421140ed824637340248d7706d2004c24a80fd190203b468082570e7e1deca23844681fb37340a180fc824703f41c881231b9a32040a1c1770286339a091c013016e16641ce924d072e033207ec02f1b7616641ce805080f71cf43a5808f219501e663184070286332a038c071001a335c1ff8cde80e3003420684071b65014600980b71b7603342cd83c2809b004c006859b0fa60fd2024c049001a139c842801280930e34006802f081e100c66b8daf028631ba017c013001a0f94024802f09ce103c8428cdb24920d9c0e38c74805f01240178d6a809300bc009849500a21d8c39d877704ae01340248ccb19e6050c0388c63088e494c020806102ce35cc1c8808a809301443b1873b002600342739165210a49241b38048809b1d8c39d802f001a103c12b8cf300e2494c0268d7280e3004c1b3837101da318a028c02f092e124c24a93b900aa0fac1f4800709520d5439f873d0ef61d2c028836f00f2004c0238371001a103c694808f00e2318a03cc01319964594671405180261254222805119964594671860d198d0146006840f1a5200b67e7802d196100be24b8493092a00bc1b4805107d60fa4001812280a3125c24a876320da1cec399834d069e128c67c402f80a21cb483a802e80a3124c24a8051277201541f583e90006129419c836706da004c0068cdb18ea34c402381df00e30adc3f780db0bc901463b1873b005f1b7412b8071002631d467d8dc7072203b2009c01301fa01e4028807b005e336c9dc801d0ec6371c39d86dd04ae31d467d8dcd018b0e441ae402f80f601e4028802f002600e424b8493092a0da406283eb07d2048e00384a5252a0d3a062c01300f201441b4802f0072125c24a876320da1cec399814f069901ee03c8051001a06d41ff80fd0026335c6d78143003a0da46378db7072201ea03cc00d024606d406283ff078a11749c48001109a0f5c03c8dbb001a031409183c5036a4e2422e8001109a0f5c03c8dcd001a031409183c5036a4e2422e8001109a0f5c03c80fd19ce00340628123078a06d49c4845d000221341eb84fd00f20d9c0e693cb190101466c3805102460314006807b07ae1f4c6c8407b818a06d401787a108090146009812306ce06d41ba807b00a2363400686211b2106d688e80c4824700bc0da8123039e4ef483b872d0e12004a0e7c1b5024603f4009802f0926367c66981ab08f21e3c3998708836b031423d802f002606d40e783b51b4e031400686590c721224310824b0809073e0628013005e19c424b8493039e075c3338c1b09120f541e88405184e276c1ba837722d106d60178013001a366c3898dcd09a618846e340c5836a0314148802e836b06d40628331005d092e1ba8da2836b03144ce802f018a2b2c05f81b4842b06d45ca40c581fa124c1258215018a4ba461242158496003424984e30cb615744568541230e0852125c49309063094249802f13da02fc5d441bd87a6157a07ec24b037a03f40068495081a101c091846308ca19d40ed91eb1841092e0de80fd001a124c206821582463092106d06d00a907be8338054837b488c0064123802600bc1da83b91b3d03f607e8123018a00342498407037a44740f783c5086610d433a81db08ce30920f7c0fd0246031488e8497183906f688e84951841048e07e802f001a138c2a08407073a07bc2cc801b037a048c1e2911d07b506f6009802f092a44746108c0d07721aac6ea40c5802600bc1dc8dd8805b003424b8493092a1034203920d212a30ec61883d11815004e0de800d018a139c0168367081e00bc8a28409002608540c2824b068631f46ea8ce31aa605b40d582a9041a0c4451a4343801a103c1bd836f18a2319c22a85048497092c0624215801a139c1b38409228a103c66d8c751b86371c10a83731b3611546c34013818a00b41b381bd001a139c1a180130812100c87c8349223a12ec1a986b9074a203c3194353892612542b28c3a86930034273834300261b6434c857a837b003406284e7005a0d9c24a81bd069241942018617001e004c1a986150b9a151436c8663075a1fc41ac824b1c322d1a125c24b00190d4e1a9802c8693150430b859900262fdc424844a837b03140168367005e1674006840f052e06f42048dd8852f246c3df41bd99ce08546d340c5805a0d9c017800d018a35bc14b8d7309be16743f88cf3076e358c1a487490e76095c6af84f90a5218546bb81bd0c76379a1dbc59d001a1f4c6bb435d89f6) (ReplayFast.packedGroup 6 0xdbc35e8fdb024e059c07740ed871a13dc8328821018a3fa47fc924b01b6134492482cf06820bb419940db8fba39144108ffc80a713dc02940c59e0a012c06281071e0615544108efd01b6166c1b18e6b01da0f2a083c5990722249a062c5e71dca088c73582590222031478180611042166c083928b0abe14fc2a0821d0936197c7e48906822309b49b341078b3609ea01ec65510d600f4164826d107903b61ba8f0081b70d9c0748081044614e47728e6b1dfe09649a840098012252a063c2732881029e0f482e7257501d656580a701b6266453c8075018e2b1c1eb8ab70a2201dc1398aa101da2b141a3837c81db0f5406d40a781b6031c5638075087a029a063c075020e031c076410782222adc03a80c7020e27da088cacb09420444568411f82ce1eb203acacf1596036c2ce899907ae2adc1ea8ac5023e27dc03a81ed21621ab43678273284a2a8455987cd14f1036e06d8aca823f047c06dcacd01b61284568411f8efe0f5456283d7156e29e44cc939b158e079c0a38ab30ebe1c1c3e6411181b60f5c56640db94f2082434281110f561e7408f8625156a0c2406d411f8d0a45dc3234111a3fe4bbc56283d1156d041e565844307523fba076c9f705d229e206dc1f51549031e53c8159041206040fa813f1549029e56583d7156d014e2048053119a029a029ce17008a0e0c8ec84c9006e102c1fe805310420b3a029d241044208bc1558f4b1dbe014c7a740a7a6fe3fea052c0430f06457204bcf2f044a3e72047ca7515ce268c5888b1501062c3202dc60700760abc1a091950dd212a43cd805a8117167404587210c4e012a045c61f0116029c865804a811717642cd939d02ca4f74025407fa86e1e842ad407b870e012a02ec05d079d01e611c8c00802f003c00b880d011501c6261845e80d700ec1a086eb0d7a1b943b082af05864244239909880d30f2407540678552184a02ac5ad0b560fb2028c02d0b66007c0198114809b16c415a830d0532044465881810b620ad41868299002249b4024c67d009500f612f821a8067099c128402f8592140c10e80190b7100b61348d9c805305ec025401d8c9a11f41d34001800214ca00ac0010ce5004e0008798801b00043cb40098ca205f2003c05f23bd0016034821c80073fdc1528f9a80030014000838509f2003426f852d0b3a0006000801d1b0e0054000800d000600a46e38d4f1b5e04b466d8007081a370a003c0011b5e353c0968cdb00de004c236800701520f1401790f30d01001e11883790066125c249849500a21f44386872d0e6e1cbc83b87610d4e41a41f583e90012001c25584a900fe0e8c88282e71a9100a6006801500de00042c4802907fe370a014c0011a9e000c00a8001001a371c1bc802925320aa403c40298002004c1d98d9b03b2373200ac00118ea0054002c001003a361a001c001001a35ac2738001003a004c6c380291ad500060028055009a0004001800d092a136c0248c7d070a137c62f816f0b3a1fc40168c550c02025c9f38448800b0154000800502da05bc62f40058002000c01e849506ea1ef4002405580aa004c0268003070e019c0b380db06ea047c6f04055809a43b4009404d800600740248c67009a0dd46c69117003a01340248c670026000c1ba8d8d0002046c3c381550301013600e80010006036c0b78d4480930004001837702da036a001c001003a004c00680031abe139c842924906ce319c20182328007000c0268d768007004c024800c80030074009800d000600046658ccf0093139c014c37f210900060018049002600a400d805500d606dc000812e80d7000c0148013176e0156009800d014602a405287e3026e3f3c20380550812023c6b381ef1a510156249849508ca447461d4029802600a40e0800d057216da014c00d00d6103c006840700e2359c14e82b71a5235040248013008e041c2d480550ed61c3c14382bf254600a4679407190da004a035c1c10025012600e81290019000e0068003080e004c0358049018e339a024c06b0092314400e8ccf0026125c61b8ce703b2061466380cd02e645d40de8a5880d701246288377003a333c00183e5092e12540358c07078a334c0388bfc80d7012462883770006125c2498437009231441bb801d199e000c1f28493078a334c0358bff00e30ecc038406b87e2000a024c01d199e005600980412731000e00e80130926125400a8cd7199e0124033816700d6338c1ba807b088e000c382877480d70074667838709f2240ca29913119cd012600a8cd7003a333c24a848d18a201ac1bb8ce300920e143e3844480d70054628848d19ae0dd403d8173198d019e1c38063268500b626f84f92569005600d800d005a137c035801502e60ddc0098047003a124c24a92330e5a1ccc83b87610ef6111430080ed1b0613e41c280670a521e443ea82c507aa303a076c01d0026125c249849507d60fa400484ab074635146a480670f2100b6035801502e600b46a94015805a007407680151b1a0e1c091401581da00b41c8801481db00b400e8c7d18ce0e1400ac01d001a006c0918c7d18ce13e464085990cb6242c00a4067802e019a035c02d01b60d9c1bb80ed00d6048c63e406b803a004c006812318ce01ac00b80a9014e48c46358c59212a4f7c7e7874d041a316a035c01d18ce13e400d801300d6))))) (q (q (q (ReplayFast.packedGroup 6 0x19a418341cb8b2627120e0c1c1029d071e0b989c10182267a0e0c173018226d20d9c4f3019a0ea476a40ff96aa03fc2508b5c81ff03fc0e38b5881ff2cf457d81cb1506030413989b1160a07ac8c880d50d5e18b43a8879d0382059c0ec8b5d08ea05a40d985d3077a135c15780ff2471070657d81cb15062cf406081c1019a285c04888a10b3637ea0e5c7a116a9070659e8b5503821e8454141c183b22d540e58b0504e626c45ac8afb017e2d740f5833d038107662508b5483972d5486383d716b1071e3428b550f422a0c4d881eb268e2cf45a7843f238d07061e88b42837305dc87941af853e47ba0d5ca15142e142c5054191a6da170a094c129149d051623d8ed082531e8403a8191147a051452a812914a20f444c18a4b0ac6035c8e58a228323260c0948a510f4201d49d38a23017646945064145862628cc0a28a2282ff1b140bf414583ea2832094c7ad07ae293a03cc079009603ee1eb80d90122017c07d818080f32ce4025812d0b2a0514094838d249203641ed84f7286e12cc2c6805f00ba01e402b83ae82531994094416b8d3a4dc40b58126831f23ec5854129825a187c2738128828b1b8c025413589a6083a099c7451d6d040689685f70d89038e76882591f1500de11685ae80570244a19859d123650dc00d934707ba0ebc01585d92212115c0e083ce805750cc04893470b3a246ca1b83af07ba006c447861b038222aa00bc0c30056006c00b803707aa0f44071888f0c3e008c48187a123a244740e08499079e246c52b40e3806e488c0614037806e38040618133006f00dc30f83910d52038c2ce891a81c7006c33183e2806f00ac00b80c30036038c08084990372175420685cd080e1764207864b28a600dc09a81e512060c141e78549100904d600d85d90b9a192c9cc83cf036e01840c786d9074a1132080c1450922022200bc01b0186177430f8391026a005c0808061042104d62ee861f0722006c2bb802b038d04062ee861f0722006c06180170422017c080854d0a460644095d11d07c504062ee801b079215dc13883930c3d03b64068130806f00fc01b8eac800f05ec003403b80760312061c919209e0e3448c802b01862464832904e818722dc30f40a18ae215b42b788412651000e0598002813705f487c82810c3501b62c8867e807b15c42b78cac8073166c01e4025a6e2166c0eb80a1004a036c46582591ee200e43ff84e30f7e101c29c85351eda3dac80590ad1c3500e69b8802501b6232c05081d704b23dc41dc84db00724fc4396907700da151c0618535098615047b5809b1c360e847b6844f0dbe050c20e83750c0e4f52061d3f10e5e41a4399879b077209642cd814301d2107c1ba86070186155c7af81af0caa07cc4878f2880db137429c8f6b01364fc4399879b0e5a41dc1dc859b00da3db470d8535113901b626e85391ed641dc080853509860e841cf80ed089e0efc2d186df00da3d7a080c4dd1bce18fc32a85c708424be47af40ed89ba14e47b5907709b60c842cd83a1073e1b8422783bf09d603b430090e681db136c34785c1054a18fc7af890b085a01b615980ed05424a2403687d48187167c13c890a807b0ea41ef4025804a036c9b84025818a4dc42cd81d70142232c01284db04b23dc41dc8ddf0e6e04043ff87bb01863d7c70f811100c209d401e826b01d24a342ab85cf12a1040606282591ee206ac2cd86b709c61efc32d853d026a3d7c08082a3077204ac19a84d306ce0a5c2a34135856a231c0f29425084900969b8860503ae106c0eb80a11f92232c9b8859b0f7e12ec012829d0bba04d42c18546826b00dc06287950e6e1bb412c83250d41009632d86b70396104c01286ef251210b2012c7bf098634dc25d865b09c621ec2f883fb004a04d418b41d7a1524dc2050d3710b361bdc9b88e8301b63a4c0ce8e9d01d214e474b80cf014214ec20d81d70e5a1ccc3cd907707420e7c0ec86bb089e0efc74c85bb085a0acc07682a1251201ec9d841d99d263a8c26b83211d0a168c37084eb04fe3a4c75184d7244a18043f682f283af1c2474941cfa496187a0c7d45b031d07362cd8676838f023402ec06300b9070618e8856837b0da46249119246506de4068642836b46c442b893c82ef021404387fc82e702f419d416d8b0a1ed419f40d18b2203420aad2510095053e03a85810411051e03080d882871f7471e814300c203647f78143066628ec7e685390bce088c13a8fdf1ede3a6c12e868d0df21cd480541439fde1f7471e88210102166c11190a91ede09d474d83a90c2209642f4923d1a1e1eba000c0bb13be27844ed89e313b2273c34386230ac60c6c000412f81062d9a096c4e1071604a68a2804a824f39d412c8eea824712bc5a5410782fa0bfc2d940f9879e0f6a077c3bf07b503b6159920e81b7208402540b38556081a035c875032e086202dc0d501f245bc8cc4053a20e40e201ac03520ca0e34062805b0812014c1fe92490666036c1a084cf05da476474c405b871a016c0359215082901ae02d80c5006a0e3427b906509923a7474c806b2496036a02dc0c5007600d41c684f720ca100c06d84d9055e0e3420188211d423fe416790850d421b9c1999069220e145c7ed80b3212500d6062838d01da100c06d83fd09ee419441082af006a3fe41678ff51fde1a8402d81ab0dd6) (ReplayFast.packedGroup 6 0x17cc00e861a819f0094180910a8073046401c81250232033c2a08117025504962cd8118822f0f4c13d410785520a7c77c40fd85760c2492240fb8e361274a1b81a280e701cc577409b84de06fa02ac129031e0b8c16e8bba803b012c88b801d020e012a00ec09b01f6006c26f8055003a012c0148651010a06dc2e88421015e15ac2c1405589be04fc8ab80550bc1026e29085270c2a09d40058269013503ee1c88184800b09ac3f1800481c3179c7c440dd85ce050a06cc39103fd00b601e859b007a006c04580d904e616743d6825b0c3a159c1e9804b02ca23f470080eb0dfe00b432940d9861609cc29b82f50be222d2010c021052900f65a9911d09122a040d289af004611c401e80ff09422d6c3418b3b019a157c03687151da211ec5a6403d894200f4015c5dd0056012a01ecb11034a2d6c4d78471223a11b48ec86f7167603c43ec816905563a82016c92108ba17cc4134021852600f42834001a23a024c3d0818102a6215c18781850512006c8d8827501f60384043802111820b04016824d0b72000432b817d062e0aec24f93470c7900060c081532362061442b809301f60384010801b010e0b0401685b9061e0a244608275049a09941c8838701b204dc2f183d101260ea488e87a100364d1c24380dd024a045c07e814320aa1a4403a8001120d045e3d08677036503f633b84f301fe183476640e187ba045c07040fb8126215c0c291b104ea03ec1e8908112a20d9207dc09304ea0614187911d10ae46c41ee9437078e51143498271268e4b3a070c275286e0fcc17740218036021c13a82490581002e025808701f6012c042808703ce006c8b5800b111e03f2005c5210096079c00d800b0c522544195400b8a4e035c29285210096079c8b5801b0282007c0708021266e002c2d681d9062d05060258085010e048e00d86b081f7012c0f3808501f6006ca2d80fd8e06007c35840fba2d6080a06bc139098d00ae015861e817309740ba828f04e102660f7921e807f010c04484910ff500c607d8031020e4132018c031045e3ff2018c03120ca035a018c0fb204200fc020809901fa00c4a2e8ffc813341241ba8369209a0264818403f81f6041c76c9021209203ec8268375007e269405f9278807f412481083751db200fc378921b066e1cbc12c90691f1e179c7ae80b91ff9041e2ce81fe81f73ff41c8904d045e035a073c22f01fd035e0f9861f01fd008e01187ad01f606944df80e7175a0f4488e8b9f08da11ec06b8695175503ee10487a1175903c623a870a804703ec5d889bf175a1e8410484a11766008c5d29347019a2e5c073855f175603c48d88b79063605442b48b9f07a22e2c21e8ecc81f726fc5d687a10412079c06680e715f2012c01590f9048e1322011cbad268e2eac0118a2909422ecc3d0820927362ec4a3680f1937e07ac08d813f0fb62dba011cbad0f4208240788b6f023a03ec5d98bad062e041c5bc82d9018a4d1c88e8bab081a21fc0118bb0820f17f40b192892166056c438810705fa09b42ed40f1975a03ec5d9820902462de407887250e524d1c84a86c11755048e09185871761048e0a58bad06122df418c80fb17660824170934702862eac2218b97137e2e2c2b483d1173d03c607890b281f712845d640f184ee0a2c9048b7c81cf05cc05d8b9681ab121c5ea40b7829e07040e5404f84760aac02740ab8d321872049c59d0126012c037827307ae0f541d48285223a024407d846d0f4213cc05b813301562bfc4d28b2914ee08d485a8260816f069c867835b031a0564217836081574da42bf813315da2bfc4d28a77004a20247c680d509da07840784093a23a16740498309009609cc1eb80910e3616540e680a7a43e07940f74093890e11ec2ce8489039a039c1c0406d80da0c54024c46d223a01b4049846d024615e40cb80a7015604e402440ab86222c3c18581c9113602dc0bf814104e605240554141935a2d4c3ee823c81a30b9c07f40ab95ee2c94581923f046e06bc7b140a786222c3c2bc80a7061605fc0a48846814f04e40cb8048812711b488e8b5680930504024406d80da45dc315406d88da08648bb88d500da26b405e80a714260c4c58780cd0126196c186809d8fca077a049caf706260c3405584b70806101c2f591b1221614bc012406d935a02f40538a1306262c3c3178891227e4b8c906846703b6034457b80cd0c6e01b404985df013a4dc429782d1036e08fc1ed40a786262c3c448862f02ce029c23380d101fe0b9c0c3811d10d206b436887110c5e119c0ed920d164a4b8c89f8313161e224457b80cd0c6e01b42de80930ba231b49b88b1d0fa64fa49f283510142481a036c62f08ce066c9068313096e077c91b806d18f503460cd83130baa02ac06681df246e4c8c25e80d10cfd029e1898b0f07ee0fe405385d5019a48dc0ef40a794260fc45a3814d01fe086c9bd87730d92029a10dc3e507e248145a34219a2ee29fa0dbc183030202140db4211a6e2179c33b420f8bd209d2106c59b02c9081e30680fe83ff00ac298419383261bf2080c10105a507ce883874080570e4401541f18bde15ea058c545016102ae2ea84b6806702ac019415b803e056a0f7c1570bf5037612d80dc815f07c405741ed85160b320f2c80b0592041a0f0c22f24ee12020efc0b304fd076600d8177010e)) (q (ReplayFast.packedGroup 6 0x36209ac51d21b60d7a099c3a9009603647fc401b8036153a00fc01b003d02ae00d80aa8263006c0dc4125803606da076c01b01d9048600d817680e3006c038411980360bda087c01b0261041e00d812081ef006c07b410580360b7a081c01b118103be00d831c81ab006c32940cf80360b02061c01b058d028e083884680fb47e42344053857e0164109401784e6014c00e80930116166c189830d009a194403e93650f92012c0f788fd04a2005c051878880fb012c02985d50b360074139830d06261974049808b018601f43d688fd071a094408c80a31729030e02985d50b360074139830d062619740458253014607ec0a180c303fa038c1c68038818751b4203813d273251da029c59d00a6024c2cd830d0116187c07780a30c3e166c0f98bae81474dc47c4809f8dea081c7c640538626027c051841b0b360c34045804b0f5a187c70088fd07a6030c02780f3096e03541d58052818716542d940a38b3612dc18683150096380447e81a30249027e189804b062a458a04cc02d0095022e0258079805a0332024c09317121eb40ab8007030500ee1f1803b18221e84560911d090e052c60b403ba68e0f8a016c30b007600840168311062a09cc09c80930b360e448d8889f243e19da01dc311005a0c5413981390126001c38d805d07b615bc2d981ef01322db40e8804f003a0732010c02d010a0d9c02480210272166c300852707a6080c1c6808b0076073482a8f41013e3fe484081d702090126010802d02720c44049859b00f20c2c02e80850a4e0f4c101861f071a022c0e685d5018609cc024813907322c3c31a892b210202e203cc30b005a04e4188807904e602643e5818080f309cc18a802d0622024c2cd86d7113e055c89681930e3604541e98cac804300b4188859b0146008403c8273062a0c2c04c86d711e901e60168079010a024c2cd852704061b5c59c402186160082051c02d027246c203cc00700f20174051802d062207ec13981ee81470c2c38d802d06220a4c14c815703a60e6a03cc079005a04e406281670622069400d859b020601043ae87210196028c1b381950fc6033c8ec872b08261cdc377884708b5040e1398079005a166c2bf80e3000e3f4c9b88367010a179c18582530a6e180429383d328b2040a071c093172900b6049859b005a09cc18588fd110609449b88b95012200b444188fd0b360e341e9905511b600e2035c09107220e341c383670126166c2bf86010c3a2e542f98fd31ff2038c03541039ff201ae44088c2805b02441c683870622167418a83670b3615fc139830b11fa00fc44182511232040c016942500d61b5a081c59d0b3615fc3c48f8d1f1220247bf860d021d038e68485cb26e1033e2cd8fd2802f050c9b89036801f00940c440078b3a005c06780910b3a001c38d94370eba006c2cd82731f1a082c163885701c5001e0498091001e001c09a94370206033c099413580864e3424e820b06020f641ed413390ae0c3c071c27304a6095409b81e2800f040c003859d0eba038c304859b0dea03fa071c0e30b3600c2081c0e312a503ae11380eb107d038e02e875d0b3a001c2cd80e30dea03e607f860d1f11038e071943704e61142071d437012209cc071825304aa0c3494040e3819e001c3ae859d0126166c37a852e819f02440ab800f0dfa038c0f680cf012619ec18f8033221603e2077c27304a5033e0078091063e0af43ae859d0b3615fc7c686f50c1e202406784d50aa5038e2cd859d001e0244896831f057a1d7404980510dea183c40480cf01de0cba067c59d0b36003c048831f0eba04ca028c2fb00a1003e030862709ee003c0308265286e4b42007c0070b3a166c9b480610afe3e347bf808d0086049c139858b0f8613ac404836b03c1001e3ae800701260174048859b02860c3c42b81370fc600943b385cb0b3a19da003c00f01260f6c2b780910036001c18e80ce801f05c4048859b271a003c9b891e728da018c23040cf82f2033c1e7405d8b3a005a00fc043051d005e0e7801f002e024404983b107b6166c30e85650be6519c10f8857079e04d418581bb07c2080c4fc84830cee2c9c165864108d5007e00f80430c3a17b42f980930116024404f90f903e2187c00b83b107b6166c00d8247011a01742ea85d90db2447c1d28037889a038c2b08aee803f024c04890f903e2187c2b283db00360c3c38d85d9006d005e04983db076202449cd8103078a050413981e7243e022c00b801e820701740d48102803f022c0e6861f0b360f6c30080c707fe04d40e2801f0172009200fc01f15d905062cd82730122079c049921f01160f6c80683c5018e1ea404f81cd09e601b43a280e315d9040e04586010b3615fc81e9055002e24ac117810309d613bc276815520fe162c7a64135826a116487c81f10c3e006c09a85730db104d60fc848e82673e347c4836f1011007e099859b26d215fc33b82010dca1b9c834801f026a130428a9046803f05048028f47201e3df47868323003d04d62cd837506d240b205ccf7f1f1a3e2409a860e8113010c04680ff0112516c101817b0016099c05c414d817a46b20a5c9d7004611cc0c581a503620b5c36986b30fba03d20a2c4750289050628a84ed09de3d12095c10d03c9040e26a88d6803f040c20c40198036007c00c86b0824b011433e4117a84a) (ReplayFast.packedGroup 6 0x26e04c809b057204e204dd11d038a026408b84a10282012c00c8317007e002c18181d88133055414280010f59025689686fd009a449203cc01f009500c604081f3003e187c040803101ce411a018c031003e187c04080e71e4500c600f808106ce0e3430f803102de019c07992330e6e1a6c17582bd01fa105a018c0e72039007e03c8367003e02041c8806f006a48cc3969071018a026415780950061026601a8e07042249f204ac29d014602640da809481333a8400c825d00a23dd49b88240812b0bc47008e56803f0d9c01a8081003e44a401f829d24fa024e09b8676803f010c01a808106ce02140bd801f2466026493c8e070e5a41c404d8ffd054a3e7c2f28125012602542658fe307223dd475086770a761b34082824281370d9c01a808124661cb483b817b080e3fa40928093081a3f8c7ba86bb1fe9007e0bd88a90032007c9b84099853a043c70384cb044e4dc2049c085015d023e60a811f1492022e3d080ef019a0002003c007026500ee003803a807b001c01e4023800e008a03ec007029901c6003808e80d7001ca434069800e262a02ec0071559016e0038be080b3001c5364055800e299a029c007139101260038bec808b001c4fe4039800e2fd201bc00714c500b600383e28053001c5eb4027800e29ba012c00717d100660038274802f001c0fc80d90095003e1ef8007809609cc00383870126022c2cd8039008a003c00b88fd0136044c0698db9061249c41288f88802f01141398017000e0f4c1c8838d005a024c012808b0032152c12980eb04160c24014815902a6009c03e814b013900660038087007216541398017070e0e441c6802d01260094045859b019e060402983090032029c02484e9080e1034906803680a704fc18b4049810e09cc045859b02620c24053810701ee202c2be400f808a00e42ca8273002e001c1c680930116166c024800f010a014c9b88b9480a7094c057830905f612fc2f0804f17a9003e02480070286011401c859504e6005c1c38391071a00b404980250116166c00788fd24e22ce42f3825100e2132418482fb016e00fc2f0804e809300e4022859504e6001c1c8838d01260094045859b0966012400788fd04a9012613984b10b1612d40458087010a048c0248857061e51b48d885c90169012601a808b0b3602bc9b88118808b00e400383910c3e011403585d9000e021404383910c3a09cc00b83d3005a0094055820d0916040c12789f9062d0116003825b000e0e4430e8025041a02aca128017005a27e402a8087010a1984091403984e6005c0038391071a00b4049806f004a022c2cd9055027a403424780390c3a187c12d90f900fa08340cf81a104a100e6045859b207218340734025804a0f4c01c402580721994025803907ae0d9c2ce8049053a0094029805915ee016c0128039008a0f5c2ce8049010a03b457b81cd271246c4123405b8116166c11786c280b3381c01a4053805a01bc03a803907ae00941ca89b9172203a402d827316bd01160258093004a00b410480e911fa0eb425d806f0b3a0e542cd82730b1619dc02240498072012c03783d70b3a026401283950412005c13980e9008a0734050858b11ee140c3a38316808b2684578805b15c9009602580c70b36022c2ce8f8d004a09cc003802d00d20e1c1b3838d10123e24306804500c2080c07340458afe166c0458f8d09da4da47c4860d0a261e7c83090750172183c37a805900a61a5c109816101fe0af430f8407057224f474640398096001e045859b0afe50dc0b28043008a001c071805d006a031482a803902b60664a228ff91fb6057425c8049048e19da02ec09307b615bc02e800702ca010c38d8273025e07ec90f83090b720aec00e816281c7001c07141658b3a02340308093000e058e0e68af68173246405c415d90723fe208cc59b0cee388203cc04b008301e4066804b00824e6414283df07c6220c08c86cb02b9056e09b804a806b00d40408fd2803f099c00f410584ba0bc408240358096208401a840f20ca051c30f81f30cee03fa097c12f23621eb2097c12f0f59055607787ac825f42940219437011a127413e866b02be16d42ba40fb825e2f4a077c0ef0052060a077c0fb0932024c07783dc81f7024c1ee911d008609f404987a108f603ec180820e82a3055c0c9414d832206aa029c22900a502b60f5814c8033004400c4069815a01a2017c67b005d00c60188e66829f18e4001414b8712013a0a0c10d08810416082912880e312d403840e983d626f206dc8fd07de19f206bc4f501e5032613681e481030ea4001c149033a166c1f1813900060c5418980cd0102027605b80c901e50206001859b07c603a40ce81390a721bdc04080c9013a14ac2df409d853a4b8c3a9809c81930bcc14188788103166c1f1819d0272020406b80c9004a0852064c2e509e5000e2cd83e3033a03a427881390a7219fc37b808107be036c0e1851b03ba444418a830d062645ec06681410296035c0a780c90005053e2d38411004a1f9417384530251052e0ce859b0dee0f8c07484f102720f7c29c83150626146c0ee917b019a0504186867f01b6077c064c6c50191050605b80f30cf23b4c764860b1d3904e6352861e81af071c03a8b9901762782010c0d7027200840c2413d9cc60e3481e4073825201cc4dc41378b3a))) (q (q (ReplayFast.packedGroup 6 0x2040098035045e04dc80e40158102024a009c12d1042051c33b400d885600340408e0111fa010400991290086449c02f806305660284015815f04420c2406d813b00ae1b543074013801a02440408367002a004c14e801d1c0e003c33b4015814208bc0408015003a407200ac091002704dc018400d807e001c0408137014208bc1548f22800700340018a7f007a004c3428015002e0c4401c815b000e2d2ca1291e3163a1f3c38f906b003d005e00a800d000629fc00b801f86162c9200bc0ff001a2bdc00c8011001e00f40018a7f00261a1400b82f1284e01143eb937b0f4e47fc5a0835707b10056006806d1671004e00a8003150a004400b8311000e012c1c8809d004a0b64a128b208007000c006c015013603fc88e8489002211ec04083d1001a11b401e801313662cfc5a88b45017a0eec3aa4013802a026c07f911d0912004423d808107a20034013803d0d0e004c4d38b37166624d40418072802700f400f802300260ca2011c03d009226aa00fc03d009226a2009c6230d0e158c12283c103ee1e0430181d50025003601e868700ea2a1453e8a7b0c46158c06f800d07810056250831514fe000e57b89ad0096004405d800f00064abc011400380de02ec07a86b50f66007c0d280cd001e000c2c28e7f044a0052011c391099200f200ac01516ad007e00f801101760694025830d0626008c01780310fca0e3a011c313000e147c02181df00a2476c014834a803f0044007801d0096007c05d92af0992000c026865d0baa0c3418980230066011c04a852e808f001c0d2810b002e047414f8e68800303bc000400d8652180c3038dcb001900a6003800f225a055c0a88101009a4a8c014404586220374003403b8202476a01bc367002100a604083e7024e0ab49b8402783d607a40144015935a012459c4011813200b2007c00f0942052402580110b7a00dc03081110032179c135802704fa024438d8043002a00bc18491b10535009e2f380110b7a00dc09b80270061004601b85e700220f9c9b8801d1f1a08bc007809b0bce004401b83e7004700747c680f926e100461d4800e801312c425d84fb09fe140c0558008801f003c03d802c801f0044011800e806f004428f8285009634248d88217001d00be15d804f000d006e0308043224e006c0464011805e004400e80810de6012c9ee80e1013e4dc2017c011003a012c0308202804b001c17c80d080230094379815b0022009e04083e726e23e34304801904da09ac0848015053a039c30c914301023e3482c911510121a8c34e84ed040900569b8800703ca02ca008c6f301024dc41f38127055a001c15d801109f60064032830904da04542dc802f01620a9a008c6f301020f9c0939371055a001c00a803104fa02440308011051a04bc95e401581021bcc7c693710d3a05ac7c4861f030a0054828402581524acc06580cd2182011c188800703ca013a011d07f0031005e0948015802a01540148015004602fc2508149004e026c02c86830f42011406684750e2a3b4423d8036802b00540148025007629a44fd8049002e29aa024c68508ea03c43d987d9230500ee00a803b004a033401481730942026c0a489ff2852012476886850e2a11ec532403b944e026c51540158c0200a40128173019a0054001803b1425005688e8025005205cc250814908f6005401480531406284404189f080a71804066803b8a1a3b540e1804a802b12840148a0103d6286400a91a514b60f4404740258f420b5401d80252312016a012c06b00a600ec01480bf004a2984508835f0f661ad407a807707a22902012c053004a04d4509402588de18fc0a480530c020f4403e802480a700ec02e80ff0622014a02ec03b0136016e188832680a707d4003404994e21284534403b8f42289a014c9890942263c0348685005225e401d898708e6478c3eb87a7013626341af897a807725f44c484a1131e00a44bc8129019a052406081448073065c241804b065a380447e80d480530c44003897d03ea25ea012d43b0912412a00ac0ad0f6a23fa003c049000e00543d0805d03d600e402d83d10076009403b803c804b005402480070f4201749a38025031600a405e911d08da07ac8b34039802a00a401c8049000e0efc035911d00ba11ec05e8025048a1e1435991ac802b012402980070072005488e847b01f5014e00a804900a6447423d83d1013603cc01c8683000e01c45ee871516d101c60038015017a00e40f5833c802b0124029911d08f61e841e884a1029e026c07980390d06001c03a8aa71552158c19486230eaa0f04303875b0c06372c00a405380924d1c03880490f42014a038c0490942052401c809b01e61434a1d807117862f1c237904b0912035a038c0070092026ca1d80f30a1a12840a4807700e2024473140718116012201cc0490f42012404d80f3094200e458a850d1562001c5ed87dd02d9014e02484a100e1001e024809b01e6014c4d1850d009202dc4bf82f9000d02de02487a1132a12844e68053136a020405b80cd138a3b340008ea10236183415840afa1f2007448f404996da012405789c7161e1f7405c80bf17a902e607a86b50f6608bc2c240af8096007c01640a18096027600f8090813700ac04d8117223a476404084a10096000409b8e0121f2516c40582470cee028c3d0847b00e1) (ReplayFast.packedGroup 3 0xe00180058026005c117800d01020a7400a82250036031415182af0a121c6c1878181003a044405387cb000a0024027401d9e8606d404b401b8a121c6ca1b801b0ced005e00a871b286e004c14e800d003a010c061801b271a07743639323026e007c1108016803f00d40a18f9d1fb20a940de8ffb080e3f9a00ec01d010204dc7fc401d802a1c6c009829d001a088414f82a900ce007476f8ef702220324053401580260a740068079045e0a7c154801500ce00740da8ef6802b004c03c822f04420a7c040801507223d6200bc29f016600747994015853a0204088813702563f02009c013002a003c01b8e068027)) (q (ReplayFast.packedGroup 2 0x19c00181b50145002600880050c02056c0048003010a022400c40098022056c30f81f9015e0004001802100320c5c0da81d88003000409f8002800300041c6800100f204dc0028003010e021400c885701020d9c14e8103001203fc93e90190c1a4072004c0810016517c12680aa800300b4001807f0001) (q (ReplayFast.packedGroup 1 0x3405992230026003c57b4013800e03fc16d912d163900360bd8085014a010c08680c900761794028812501ca048405a400b8002001c00880790102) (ReplayFast.packedGroup 0 0x4b0002001c0088079000a002400580030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31338 : (runProg 6 (evenMask 217) (s31338,get4 s31338 0) p31338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h54 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4000 u72 72),Z7735,(R u1 Z3 1)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4920,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u106 Z2169 106),(R (R Z5757 u48 48) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨Z166,(R Z4206 u84 84),Z166,Z166⟩,⟨Z1247,(R Z5070 u84 84),Z1247,Z1247⟩,⟨(R u106 Z2380 106),(R Z6023 u54 54),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6931,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4420,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1481 94),(R (R Z5213 u84 84) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2634 113),(R Z6287 u54 54),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R (R Z7113 u92 92) u108 108),Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4741 u72 72),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1847,(R (R Z5373 u86 86) u102 102),Z1847,Z1847⟩,⟨(R (R Z2880 u40 40) u54 54),Z6572,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3735,(R Z7459 u54 54),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4046 u72 72),(R Z7768 u54 54),(R u65 Z29 65)⟩,⟨(R u18 Z972 18),(R Z4942 u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2192,(R (R Z5803 u48 48) u102 102),Z2192,Z2192⟩,⟨Z3124,Z6784,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z213 1),(R Z4254 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R Z5093 u102 102),Z1292,Z1292⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6071,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3352,(R (R Z6980 u54 54) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z4554 u102 102),Z476,Z476⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2681,Z6340,Z2681,Z2681⟩,⟨Z3591,Z7169,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1896,(R Z5395 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2920 49),Z6616,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,(R Z7577 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4106 u48 48),(R Z7843 u108 108),(R u65 Z62 65)⟩,⟨(R Z1044 u17 17),Z5016,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2252,(R Z5863 u48 48),Z2252,Z2252⟩,⟨(R Z3198 u54 54),(R Z6826 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z267,(R (R Z4300 u48 48) u86 86),Z267,Z267⟩,⟨Z1364,Z5154,Z1364,Z1364⟩,⟨(R u113 Z2533 113),Z6112,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z7011 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u106 Z503 106),(R Z4618 u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u106 Z1758 106),(R (R Z5288 u48 48) u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2732 113),(R Z6455 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,(R (R Z7341 u54 54) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4797 u72 72) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2001 u40 40),Z5530,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2986 u42 42),Z6672,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3854,(R Z7630 u54 54),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R Z5047 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2341,(R Z5984 u92 92),Z2341,Z2341⟩,⟨(R Z3224 u128 128),Z6880,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z340 79),Z4346,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R Z5189 u48 48),Z1404,Z1404⟩,⟨(R u113 Z2570 113),Z6156,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z7067,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z556 79),(R Z4696 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1814,(R (R Z5323 u48 48) u86 86),Z1814,Z1814⟩,⟨Z2806,Z6536,Z2806,Z2806⟩,⟨Z3697,Z7417,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4874 u72 72) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2081 u72 72) 104),Z5563,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨Z3013,(R Z6703 u54 54),Z3013,Z3013⟩,⟨Z3882,(R Z7663 u92 92),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4014 u72 72) u102 102),Z7740,(R u1 Z12 1)⟩,⟨Z922,(R Z4925 u84 84),Z922,Z922⟩,⟨(R u106 Z2179 106),Z5763,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3086,Z6740,Z3086,Z3086⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4220 u84 84) u102 102),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1260 u17 17),(R Z5074 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2387 106),Z6028,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3317,Z6962,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),(R Z4454 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5225 u84 84),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2647,Z6300,Z2647,Z2647⟩,⟨Z3553,Z7128,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4747 u48 48) u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1854,(R (R Z5378 u48 48) u86 86),Z1854,Z1854⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6584 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3741,(R (R Z7481 u54 54) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u86 86),(R Z7788 u108 108),(R u65 Z34 65)⟩,⟨Z979,(R Z4949 u86 86),Z979,Z979⟩,⟨Z2209,(R Z5809 u102 102),Z2209,Z2209⟩,⟨(R u63 Z3140 63),Z6792,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4266 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1302 18),Z5110,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u49 Z2515 49),(R Z6084 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩,⟨⟨(R Z483 u42 42),(R Z4574 u48 48),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2694,Z6411,Z2694,Z2694⟩,⟨Z3613,(R Z7295 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z682,(R (R Z4776 u72 72) u84 84),Z682,Z682⟩,⟨(R Z1918 u102 102),(R (R Z5408 u48 48) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6624 u54 54),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3826,Z7594,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R (R Z7848 u54 54) u108 108),(R u65 Z68 65)⟩,⟨Z1063,Z5020,Z1063,Z1063⟩,⟨(R (R Z2265 u42 42) u48 48),Z5882,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R (R Z3202 u30 30) u54 54),(R Z6846 u54 54),(R (R Z3202 u30 30) u54 54),(R (R Z3202 u30 30) u54 54)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4308 u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1382,(R Z5160 u102 102),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R Z6124 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,(R Z7027 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z517 15),(R Z4636 u48 48),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1774,(R Z5301 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2743 113),(R Z6463 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,(R Z7365 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R Z719 u80 80),(R Z4823 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u104 Z2007 104),(R Z5547 u48 48),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2991 u42 42),(R Z6680 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3863,(R Z7644 u92 92),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4168,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R Z5052 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R u63 Z3236 63),Z6888,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4356 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,(R (R Z5195 u84 84) u86 86),Z1414,Z1414⟩,⟨(R Z2593 u82 82),(R Z6164 u54 54),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,Z7076,Z3493,Z3493⟩⟩,⟨⟨Z573,Z4708,Z573,Z573⟩,⟨Z1820,(R Z5332 u86 86),Z1820,Z1820⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7425 u92 92),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4890 u48 48) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2104 u42 42),Z5578,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6711 u54 54),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3959 u48 48),(R (R Z7676 u54 54) u92 92),(R Z3959 u48 48),(R Z3959 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u72 72),(R Z7757 u54 54),(R u65 Z21 65)⟩,⟨(R Z940 u17 17),(R Z4932 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5780,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3094,Z6747,Z3094,Z3094⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4238 u48 48) u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1280,(R (R Z5079 u86 86) u102 102),Z1280,Z1280⟩,⟨Z2401,Z6043,Z2401,Z2401⟩,⟨Z3322,Z6970,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z446 65),Z4468,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5232 u84 84),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2667,Z6315,Z2667,Z2667⟩,⟨Z3566,Z7136,Z3566,Z3566⟩⟩,⟨⟨Z643,(R (R Z4751 u72 72) u84 84),Z643,Z643⟩,⟨(R u104 Z1863 104),(R (R Z5382 u86 86) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u88 Z2889 88),(R Z6595 u54 54),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3756,(R Z7568 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4068,(R Z7796 u54 54),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z986 18),Z4969,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2235,Z5823,Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z6813 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4280 u86 86) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1311 u30 30),Z5114,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2525 113),Z6092,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z6999 u54 54),Z3394,Z3394⟩⟩,⟨⟨Z488,(R Z4590 u102 102),Z488,Z488⟩,⟨Z1712,(R Z5276 u84 84),Z1712,Z1712⟩,⟨(R Z2698 u84 84),(R Z6431 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3635,Z7326,Z3635,Z3635⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4782 u72 72) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,(R Z5415 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z6656 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3830,Z7599,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4128 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R Z5026 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2300,Z5959,Z2300,Z2300⟩,⟨(R u94 Z3210 94),Z6855,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4316,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5164 u102 102),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2543 49),Z6136,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z7032 u54 54),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z531 15),Z4648,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1788,(R Z5306 u84 84),Z1788,Z1788⟩,⟨Z2781,(R (R Z6476 u92 92) u108 108),Z2781,Z2781⟩,⟨Z3672,(R Z7388 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4859 u72 72) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2061 104),(R Z5553 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z2997 106),(R Z6687 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3874,(R Z7649 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z146,Z4178,Z146,Z146⟩,⟨(R Z1181 u95 95),Z5056,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2357,Z6008,Z2357,Z2357⟩,⟨(R u63 Z3244 63),Z6895,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4374,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1447,(R (R Z5200 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2607 49),(R Z6248 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3500,Z7097,Z3500,Z3500⟩⟩,⟨⟨Z582,(R Z4718 u48 48),Z582,Z582⟩,⟨Z1827,(R Z5338 u86 86),Z1827,Z1827⟩,⟨(R u127 Z2841 127),Z6556,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3722,(R Z7430 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4904 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2110 106),(R Z5583 u48 48),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R Z6719 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3980 u72 72),(R (R Z7681 u92 92) u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u48 48) u72 72),(R (R Z7761 u54 54) u108 108),(R u65 Z25 65)⟩,⟨(R Z965 u84 84),(R Z4936 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2187 106),(R Z5790 u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6777 u54 54),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4244 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R (R Z5084 u48 48) u86 86),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6063,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z6976 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),Z4502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5238 u84 84) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2671,(R Z6331 u108 108),Z2671,Z2671⟩,⟨Z3578,(R Z7150 u54 54),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4759 u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1874,(R (R Z5388 u86 86) u102 102),Z1874,Z1874⟩,⟨(R u88 Z2898 88),Z6608,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3771,(R (R Z7573 u92 92) u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R (R Z7810 u54 54) u108 108),(R u1 Z42 1)⟩,⟨Z1026,(R Z4987 u48 48),Z1026,Z1026⟩,⟨(R Z2240 u108 108),(R Z5833 u48 48),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6820 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z255,(R Z4292 u86 86),Z255,Z255⟩,⟨(R u94 Z1333 94),Z5149,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2529 113),Z6099,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z7006,Z3412,Z3412⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4608 u48 48) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1736 u42 42),(R (R (R Z5281 u48 48) u84 84) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2718 49),(R Z6444 u54 54),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3642,(R Z7334 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1942,Z5511,Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z6664,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3843,Z7622,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1082 18),(R Z5032 u48 48),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2326,Z5971,Z2326,Z2326⟩,⟨Z3220,(R Z6874 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z315 15),Z4332,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1397,(R Z5179 u48 48),Z1397,Z1397⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6148,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,(R Z7036 u54 54),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z545 79),Z4684,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1808,(R Z5310 u84 84),Z1808,Z1808⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6488 u54 54) u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3683,(R Z7395 u54 54),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4868 u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5557 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3005 106),(R Z6695 u54 54),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3878,(R Z7657 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4190 u84 84) u86 86),Z161,Z161⟩,⟨Z1236,(R (R Z5064 u84 84) u102 102),Z1236,Z1236⟩,⟨(R (R Z2370 u42 42) u48 48),Z6015,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u127 Z3255 127),(R Z6920 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4404,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),(R (R Z5205 u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2623 113),Z6272,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3524,(R Z7105 u54 54),Z3524,Z3524⟩⟩,⟨⟨Z590,(R Z4733 u72 72),Z590,Z590⟩,⟨Z1834,(R Z5349 u86 86),Z1834,Z1834⟩,⟨(R u127 Z2850 127),(R Z6564 u54 54),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3727,Z7444,Z3727,Z3727⟩⟩,⟨⟨(R u18 Z877 18),Z4915,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u106 Z2116 106),(R Z5623 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),Z6728,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3990 u72 72),(R (R Z7685 u54 54) u92 92),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u72 72),(R Z7736 u108 108),(R u1 Z5 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z4921 u84 84) u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u106 Z2170 106),(R Z5758 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3073,(R Z6736 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z167,(R Z4214 u84 84),Z167,Z167⟩,⟨Z1248,(R Z5071 u84 84),Z1248,Z1248⟩,⟨(R u106 Z2381 106),(R Z6024 u54 54),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3265 63),(R Z6934 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4432,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1482 94),(R (R Z5218 u48 48) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2635 113),(R Z6288 u54 54),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R Z7115 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4742 u72 72) u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1848,(R Z5374 u86 86),Z1848,Z1848⟩,⟨(R (R Z2881 u24 24) u54 54),Z6579,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3737,Z7460,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u72 72),Z7773,(R u65 Z30 65)⟩,⟨(R u18 Z973 18),(R (R Z4943 u86 86) u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2193,(R Z5805 u102 102),Z2193,Z2193⟩,⟨(R u63 Z3127 63),(R Z6788 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4258 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1296 18),Z5105,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u49 Z2509 49),Z6079,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,(R Z6981 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z480,(R Z4556 u102 102),Z480,Z480⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5249 u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,(R Z6344 u54 54),Z2684,Z2684⟩,⟨Z3593,(R Z7170 u54 54),Z3593,Z3593⟩⟩,⟨⟨Z669,(R (R Z4770 u72 72) u84 84),Z669,Z669⟩,⟨Z1897,(R (R Z5404 u48 48) u86 86),Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z6619,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3797,Z7588,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u48 48),(R (R Z7844 u54 54) u108 108),(R u65 Z63 65)⟩,⟨(R Z1046 u17 17),(R Z5017 u48 48),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2262,(R Z5864 u48 48),Z2262,Z2262⟩,⟨(R (R Z3199 u30 30) u54 54),(R (R Z6827 u54 54) u92 92),(R (R Z3199 u30 30) u54 54),(R (R Z3199 u30 30) u54 54)⟩⟩,⟨⟨Z269,(R Z4302 u86 86),Z269,Z269⟩,⟨Z1366,Z5155,Z1366,Z1366⟩,⟨(R u113 Z2534 113),Z6119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R Z7014 u54 54),Z3433,Z3433⟩⟩,⟨⟨(R u106 Z504 106),(R Z4620 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1761 u102 102),(R Z5290 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6456 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3651,(R Z7342 u92 92),Z3651,Z3651⟩⟩,⟨⟨Z715,(R Z4816 u72 72),Z715,Z715⟩,⟨(R Z2002 u40 40),(R Z5542 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2988 u42 42),(R Z6675 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3858,Z7631,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4154 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z5048,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,Z5991,Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z6881 u54 54),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4348,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1408,Z5190,Z1408,Z1408⟩,⟨(R u113 Z2572 113),Z6159,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7069,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z557 79),Z4698,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1815,(R Z5327 u86 86),Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z6539,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7421 u54 54),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4875 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),Z5564,(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨Z3018,(R Z6704 u54 54),Z3018,Z3018⟩,⟨Z3884,(R (R Z7665 u54 54) u92 92),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4016 u72 72) u102 102),(R Z7743 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z925,(R Z4927 u84 84),Z925,Z925⟩,⟨(R u106 Z2180 106),Z5774,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3087,(R Z6743 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z189 u72 72),(R Z4222 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1262,(R Z5075 u86 86),Z1262,Z1262⟩,⟨Z2390,Z6031,Z2390,Z2390⟩,⟨Z3318,Z6963,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),(R Z4456 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5226 u84 84) u102 102),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2664,(R Z6304 u92 92),Z2664,Z2664⟩,⟨Z3559,Z7131,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z622 15),(R Z4748 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1856 104),(R Z5379 u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6588,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3742,(R Z7484 u54 54),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z35,(R Z4060 u86 86),(R (R Z7789 u54 54) u108 108),Z35⟩,⟨Z980,(R Z4950 u86 86),Z980,Z980⟩,⟨Z2212,(R (R Z5812 u48 48) u102 102),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z6806 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4274 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1303 18),(R Z5111 u48 48),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u49 Z2518 49),Z6087,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R Z6996 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z484 u42 42),(R Z4576 u48 48),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5273 u48 48) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),Z6412,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3620,Z7304,Z3620,Z3620⟩⟩,⟨⟨Z689,(R (R Z4779 u72 72) u84 84),Z689,Z689⟩,⟨(R Z1919 u102 102),(R Z5409 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z6627,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3827,(R Z7595 u54 54),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4122 u84 84),(R Z7849 u54 54),(R u65 Z70 65)⟩,⟨Z1064,(R Z5021 u102 102),Z1064,Z1064⟩,⟨(R Z2266 u42 42),(R Z5934 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3203 u30 30) u54 54),Z6847,(R (R Z3203 u30 30) u54 54),(R (R Z3203 u30 30) u54 54)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4310 u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1387,(R (R Z5161 u48 48) u102 102),Z1387,Z1387⟩,⟨(R u113 Z2538 113),Z6131,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3445,(R Z7028 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z518 15),Z4638,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1785,(R (R Z5303 u48 48) u84 84),Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R Z6464 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z7367,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z726 15),(R Z4824 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2009 104),Z5548,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2992,(R (R Z6681 u54 54) u108 108),Z2992,Z2992⟩,⟨Z3866,(R Z7646 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4172,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z5053 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2347,Z5999,Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z6889 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4362,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1417 u32 32),(R (R Z5196 u84 84) u86 86),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2594,Z6168,Z2594,Z2594⟩,⟨Z3495,(R Z7080 u54 54),Z3495,Z3495⟩⟩,⟨⟨Z579,(R Z4712 u48 48),Z579,Z579⟩,⟨Z1821,(R Z5334 u86 86),Z1821,Z1821⟩,⟨(R u127 Z2834 127),(R Z6551 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,(R Z7426 u92 92),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z760 15),(R Z4892 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2105 u42 42),Z5579,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6712 u54 54),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3963,(R (R Z7678 u92 92) u108 108),Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u72 72),Z7758,(R u65 Z22 65)⟩,⟨(R Z941 u17 17),(R (R Z4933 u48 48) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5784 u48 48),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3096,(R Z6767 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4239 u48 48) u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1282,(R Z5080 u86 86),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6051,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z6972 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),Z4484,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5233 u84 84),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2668,Z6316,Z2668,Z2668⟩,⟨Z3572,Z7137,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4752 u72 72) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1868 u108 108),(R (R Z5384 u86 86) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u88 Z2892 88),(R Z6596 u54 54),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3763,(R Z7569 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R Z7806 u54 54),(R u1 Z39 1)⟩,⟨Z990,(R Z4970 u102 102),Z990,Z990⟩,⟨(R Z2236 u108 108),(R Z5824 u48 48),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6816 u54 54),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4282 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1320 94),(R Z5118 u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2526 113),(R Z6093 u54 54),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7001,Z3395,Z3395⟩⟩,⟨⟨(R u106 Z489 106),(R Z4592 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1733 u42 42),(R (R Z5277 u84 84) u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2699 u84 84),(R Z6432 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3637,Z7329,Z3637,Z3637⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4783 u72 72) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1929,(R Z5416 u86 86),Z1929,Z1929⟩,⟨(R u113 Z2952 113),Z6659,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,Z7604,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1071 u86 86),(R Z5027 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2317,Z5960,Z2317,Z2317⟩,⟨Z3211,Z6860,Z3211,Z3211⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R (R Z1392 u92 92) u95 95),Z5166,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2544 49),Z6139,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,Z7033,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z539 79),Z4676,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1789,(R (R Z5307 u48 48) u84 84),Z1789,Z1789⟩,⟨Z2790,(R Z6483 u92 92),Z2790,Z2790⟩,⟨Z3677,(R Z7389 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z732 15),(R Z4862 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2062 104),(R Z5554 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3002,(R Z6688 u108 108),Z3002,Z3002⟩,⟨Z3875,(R (R Z7650 u54 54) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z158,Z4180,Z158,Z158⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5057 u84 84) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2358,(R Z6009 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z6896 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4384,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1468 u30 30),(R (R Z5202 u84 84) u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2610 49),Z6255,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩,⟨⟨Z585,(R Z4720 u48 48),Z585,Z585⟩,⟨Z1828,(R Z5342 u86 86),Z1828,Z1828⟩,⟨(R u127 Z2846 127),Z6559,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3724,(R Z7431 u92 92),Z3724,Z3724⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4905 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2112 106),Z5584,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R (R Z3982 u72 72) u84 84),(R Z7682 u92 92),(R (R Z3982 u72 72) u84 84),(R (R Z3982 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u72 72),(R Z7764 u54 54),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4938 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5791 u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6778,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4248 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5085 u86 86),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6064,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R (R Z6977 u92 92) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5241 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2672,(R Z6332 u108 108),Z2672,Z2672⟩,⟨Z3585,Z7151,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z657 79),(R Z4760 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1885,(R (R Z5389 u86 86) u102 102),Z1885,Z1885⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6611 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3773,(R Z7574 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4098,(R Z7813 u54 54),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1031,Z4989,Z1031,Z1031⟩,⟨Z2241,(R Z5853 u48 48),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z6821 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z261,(R Z4294 u86 86),Z261,Z261⟩,⟨(R (R Z1338 u82 82) u92 92),Z5151,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2530 113),Z6100,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7007 u54 54),Z3417,Z3417⟩⟩,⟨⟨Z499,(R Z4610 u102 102),Z499,Z499⟩,⟨(R Z1737 u42 42),(R (R Z5282 u84 84) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2719 49),Z6445,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R (R Z7338 u92 92) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z704,(R (R Z4791 u72 72) u86 86),Z704,Z704⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5512 u102 102),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u113 Z2958 113),(R Z6667 u54 54),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3847,(R (R Z7625 u54 54) u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z113,Z4140,Z113,Z113⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5035,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2329,Z5979,Z2329,Z2329⟩,⟨(R u94 Z3221 94),(R Z6875 u108 108),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4334 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1398,Z5181,Z1398,Z1398⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6151 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3462,Z7055,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z550 79),Z4688,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1811,(R Z5311 u84 84),Z1811,Z1811⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6491 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3684,Z7396,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4871 u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5558 u102 102),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z3006,(R Z6696 u54 54),Z3006,Z3006⟩,⟨Z3879,(R (R Z7658 u54 54) u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,(R Z4194 u84 84),Z163,Z163⟩,⟨Z1238,(R Z5065 u84 84),Z1238,Z1238⟩,⟨(R u106 Z2375 106),Z6016,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3257 127),(R Z6927 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4406 u48 48),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1478 94),(R (R Z5206 u84 84) u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2624 113),(R Z6275 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3525,Z7106,Z3525,Z3525⟩⟩,⟨⟨Z593,(R (R Z4734 u72 72) u84 84),Z593,Z593⟩,⟨Z1838,(R Z5350 u86 86),Z1838,Z1838⟩,⟨(R u127 Z2852 127),Z6567,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3729,Z7447,Z3729,Z3729⟩⟩,⟨⟨(R u18 Z881 18),(R Z4917 u48 48),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z2135,Z5645,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z6729 u54 54),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3992 u72 72),(R Z7686 u92 92),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4010 u72 72),Z7738,(R u1 Z8 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4923 u84 84),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u106 Z2171 106),(R Z5759 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3080,Z6738,Z3080,Z3080⟩⟩,⟨⟨Z176,(R Z4216 u84 84),Z176,Z176⟩,⟨(R Z1257 u17 17),(R Z5072 u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2384,Z6025,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z6959 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4436 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1483 94),(R Z5220 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2636 113),Z6291,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R Z7116 u54 54) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4745 u72 72),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u104 Z1850 104),(R Z5376 u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6580,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3738,(R Z7477 u54 54),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4052,(R Z7774 u54 54),(R u65 Z31 65)⟩,⟨(R u18 Z974 18),(R Z4946 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2198,(R (R Z5807 u48 48) u102 102),Z2198,Z2198⟩,⟨(R u63 Z3128 63),Z6790,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4260 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1297 18),(R Z5106 u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u49 Z2511 49),Z6080,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩,⟨⟨(R Z481 u42 42),Z4560,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5254 u48 48) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2687,Z6347,Z2687,Z2687⟩,⟨Z3595,Z7171,Z3595,Z3595⟩⟩,⟨⟨Z671,(R (R Z4774 u72 72) u84 84),Z671,Z671⟩,⟨Z1911,(R Z5405 u86 86),Z1911,Z1911⟩,⟨(R u49 Z2929 49),Z6620,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3799,Z7589,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R Z7845 u108 108),(R u65 Z65 65)⟩,⟨(R Z1048 u17 17),Z5018,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5865 u48 48),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3200 u30 30),(R Z6828 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z272,(R Z4304 u86 86),Z272,Z272⟩,⟨Z1367,(R Z5157 u102 102),Z1367,Z1367⟩,⟨(R u113 Z2535 113),Z6120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z7025 u54 54),Z3434,Z3434⟩⟩,⟨⟨Z506,Z4628,Z506,Z506⟩,⟨Z1765,(R Z5291 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6459 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,Z7353,Z3654,Z3654⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4817 u72 72) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z2004 104),Z5545,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2989 u42 42),(R Z6676 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3860,(R Z7632 u54 54),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z5049,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2343,Z5992,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4352,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,(R (R Z5193 u84 84) u86 86),Z1409,Z1409⟩,⟨(R u113 Z2573 113),Z6160,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R Z7070 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z562,Z4700,Z562,Z562⟩,⟨Z1817,(R Z5330 u86 86),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6540,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7422,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z755 79),(R Z4877 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R Z5573 u48 48),Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z6707,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3885,(R (R Z7673 u92 92) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4018 u72 72),(R Z7746 u54 54),(R u65 Z19 65)⟩,⟨Z926,(R (R Z4928 u84 84) u102 102),Z926,Z926⟩,⟨(R u106 Z2181 106),(R Z5775 u48 48),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,Z6745,Z3091,Z3091⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4224 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1265,(R Z5076 u86 86),Z1265,Z1265⟩,⟨(R u106 Z2393 106),Z6039,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3320,Z6965,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),Z4460,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5230 u84 84),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2665,Z6311,Z2665,Z2665⟩,⟨Z3560,Z7134,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z630 15),(R Z4749 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 Z1857 104),(R Z5380 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2886,Z6591,Z2886,Z2886⟩,⟨Z3745,(R Z7486 u54 54),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4062,(R Z7794 u54 54),(R u1 Z36 1)⟩,⟨(R u18 Z984 18),(R Z4951 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2214,(R (R Z5813 u48 48) u102 102),Z2214,Z2214⟩,⟨(R u127 Z3152 127),Z6808,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4276 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z5112,Z1304,Z1304⟩,⟨(R u49 Z2521 49),Z6088,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3392,Z6997,Z3392,Z3392⟩⟩,⟨⟨(R Z485 u42 42),Z4580,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5274 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2696 u84 84),Z6416,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3632,(R Z7305 u54 54),Z3632,Z3632⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4780 u48 48) u72 72) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1920 u102 102),(R (R Z5412 u48 48) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z6628,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3828,Z7596,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u84 84),(R Z7852 u54 54),Z88⟩,⟨Z1065,(R Z5023 u102 102),Z1065,Z1065⟩,⟨(R Z2267 u48 48),Z5942,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3208,(R Z6851 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4312 u86 86),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5162 u102 102),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2540 113),Z6132,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R (R Z7029 u54 54) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z519 15),Z4640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1786,(R Z5304 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R Z6472 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R Z7368 u54 54),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z728 15),(R Z4825 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2010 104),Z5549,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z2994 106),(R (R Z6683 u54 54) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3868,(R (R Z7647 u92 92) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4174 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5054,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2348,Z6000,Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z6891,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z354,Z4366,Z354,Z354⟩,⟨(R Z1419 u32 32),(R (R Z5198 u84 84) u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u49 Z2597 49),Z6236,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,Z7081,Z3496,Z3496⟩⟩,⟨⟨Z580,(R Z4714 u48 48),Z580,Z580⟩,⟨Z1822,(R (R Z5336 u48 48) u86 86),Z1822,Z1822⟩,⟨(R u127 Z2837 127),(R Z6552 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,(R Z7428 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4894 u48 48) u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2107 u42 42),(R Z5581 u48 48),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),Z6713,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3976 u72 72),(R (R Z7679 u92 92) u108 108),(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u72 72),(R Z7759 u108 108),(R u65 Z23 65)⟩,⟨Z961,(R Z4934 u84 84),Z961,Z961⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5785 u48 48),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3099,(R Z6774 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z194,(R (R Z4240 u48 48) u84 84),Z194,Z194⟩,⟨Z1283,(R Z5082 u86 86),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6055 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z6973 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),(R Z4498 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5234 u84 84),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2669,Z6320,Z2669,Z2669⟩,⟨Z3574,Z7144,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z646 79),(R Z4754 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,(R (R (R Z5386 u48 48) u86 86) u102 102),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6599,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3765,(R Z7570 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u102 102),Z7807,(R u1 Z40 1)⟩,⟨Z1023,(R Z4975 u48 48),Z1023,Z1023⟩,⟨(R Z2237 u108 108),Z5826,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),Z6817,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z244,(R Z4284 u86 86),Z244,Z244⟩,⟨(R u94 Z1321 94),(R Z5129 u102 102),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2527 113),(R Z6095 u54 54),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7003,Z3397,Z3397⟩⟩,⟨⟨(R u106 Z492 106),(R Z4600 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1734 u42 42),(R (R Z5279 u84 84) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2700,Z6436,Z2700,Z2700⟩,⟨Z3639,Z7331,Z3639,Z3639⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4785 u72 72) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1931,(R Z5417 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2953 113),Z6660,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3832,Z7611,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4132,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1072 u86 86),(R Z5028 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2318,Z5967,Z2318,Z2318⟩,⟨(R u94 Z3212 94),(R Z6861 u54 54),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4320,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u95 95),(R Z5168 u48 48),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6140,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3456,(R Z7034 u54 54),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z543 79),(R Z4678 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1791,(R (R Z5308 u48 48) u84 84),Z1791,Z1791⟩,⟨(R Z2800 u102 102),(R Z6484 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3680,(R (R Z7390 u54 54) u108 108),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z738 15),(R Z4863 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z2064 104),(R (R Z5555 u48 48) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3003 106),Z6691,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3876,(R Z7652 u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z159,Z4184,Z159,Z159⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R Z5059 u84 84),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2368,(R Z6011 u108 108),Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R Z6899 u54 54),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4392,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),(R (R Z5203 u84 84) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7101,Z3505,Z3505⟩⟩,⟨⟨Z586,Z4726,Z586,Z586⟩,⟨Z1832,(R (R Z5343 u86 86) u102 102),Z1832,Z1832⟩,⟨(R u127 Z2847 127),Z6560,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3725,(R (R Z7432 u54 54) u92 92),Z3725,Z3725⟩⟩,⟨⟨(R u18 Z875 18),Z4911,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u106 Z2113 106),Z5585,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),Z6722,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z3986 u72 72) u86 86),(R (R Z7683 u54 54) u92 92),(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u72 72),(R Z7766 u54 54),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z4939 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2189,(R (R Z5792 u48 48) u102 102),Z2189,Z2189⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z6780,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4250 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1288,(R Z5086 u86 86),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6067,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3343,(R Z6978 u92 92),Z3343,Z3343⟩⟩,⟨⟨Z471,Z4508,Z471,Z471⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5243 u48 48) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2673,Z6336,Z2673,Z2673⟩,⟨Z3587,(R (R Z7165 u54 54) u108 108),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4764 u48 48) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1893,(R (R Z5393 u48 48) u86 86),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6612 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3774,(R Z7575 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R Z7815 u54 54),(R u1 Z44 1)⟩,⟨Z1032,(R Z5012 u102 102),Z1032,Z1032⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,⟨Z3175,(R (R Z6824 u92 92) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z262,(R Z4296 u86 86),Z262,Z262⟩,⟨Z1341,Z5152,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z6108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z7008,Z3418,Z3418⟩⟩,⟨⟨(R u106 Z500 106),(R Z4612 u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u106 Z1752 106),(R (R Z5283 u84 84) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2727 113),Z6447,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,(R Z7339 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4795 u48 48) u72 72) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1950 u40 40) u54 54),Z5515,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2965,(R Z6668 u54 54),Z2965,Z2965⟩,⟨Z3848,(R Z7626 u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨(R u94 Z3222 94),(R (R Z6876 u54 54) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4336 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1402,(R Z5183 u48 48),Z1402,Z1402⟩,⟨(R u113 Z2568 113),(R Z6152 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,(R Z7056 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z551 79),Z4692,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1812,(R Z5312 u84 84),Z1812,Z1812⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6492 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3686,(R Z7397 u54 54),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z5561,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u106 Z3007 106),Z6699,(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3880,(R Z7661 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,(R Z4198 u84 84),Z164,Z164⟩,⟨Z1239,(R Z5068 u84 84),Z1239,Z1239⟩,⟨Z2377,Z6019,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z6929,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z406,(R Z4408 u48 48),Z406,Z406⟩,⟨(R u94 Z1479 94),(R (R Z5207 u84 84) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2632 113),(R Z6276 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,(R Z7108 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4735 u72 72) u86 86),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1843 u40 40),(R Z5360 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2855,Z6568,Z2855,Z2855⟩,⟨Z3732,Z7450,Z3732,Z3732⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),Z4918,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u106 Z2167 106),(R Z5755 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3063 127),Z6732,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3994 u72 72),(R (R Z7687 u54 54) u92 92),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4012 u72 72),(R Z7739 u54 54),(R u1 Z9 1)⟩,⟨Z917,(R Z4924 u84 84),Z917,Z917⟩,⟨(R u106 Z2172 106),Z5762,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3085,Z6739,Z3085,Z3085⟩⟩,⟨⟨Z182,(R (R Z4218 u84 84) u102 102),Z182,Z182⟩,⟨(R Z1259 u17 17),(R Z5073 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2386 106),Z6027,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3269 63),Z6961,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4448,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1499 u95 95),(R Z5222 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3543,(R Z7117 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z618,(R Z4746 u72 72),Z618,Z618⟩,⟨(R u104 Z1851 104),(R Z5377 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6583 u108 108),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3739,Z7478,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4056 u84 84),Z7775,(R u65 Z32 65)⟩,⟨Z978,(R (R Z4948 u48 48) u86 86),Z978,Z978⟩,⟨Z2199,(R Z5808 u102 102),Z2199,Z2199⟩,⟨(R u63 Z3136 63),(R Z6791 u54 54),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,Z5107,Z1298,Z1298⟩,⟨(R u49 Z2514 49),(R Z6083 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z6993,Z3359,Z3359⟩⟩,⟨⟨(R Z482 u42 42),Z4572,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5268 u84 84) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2690,(R Z6404 u92 92),Z2690,Z2690⟩,⟨Z3596,(R Z7172 u54 54),Z3596,Z3596⟩⟩,⟨⟨Z676,(R (R (R Z4775 u72 72) u84 84) u102 102),Z676,Z676⟩,⟨Z1917,(R Z5406 u86 86),Z1917,Z1917⟩,⟨(R u49 Z2930 49),(R Z6623 u54 54),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3823,Z7591,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R (R Z7846 u54 54) u108 108),(R u65 Z66 65)⟩,⟨(R Z1049 u17 17),Z5019,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5874,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R Z3201 u30 30) u54 54),(R Z6843 u108 108),(R (R Z3201 u30 30) u54 54),(R (R Z3201 u30 30) u54 54)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4306 u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1381,(R Z5159 u102 102),Z1381,Z1381⟩,⟨(R u113 Z2536 113),(R Z6123 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7026,Z3437,Z3437⟩⟩,⟨⟨Z512,(R Z4634 u48 48),Z512,Z512⟩,⟨Z1770,(R (R Z5299 u48 48) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R Z6460 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,Z7359,Z3661,Z3661⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4822 u48 48) u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 Z2006 104),Z5546,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2990 u42 42),(R Z6679 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3861,(R Z7643 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z5051 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2344,Z5995,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6883 u54 54),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4354 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1410,(R (R Z5194 u84 84) u86 86),Z1410,Z1410⟩,⟨(R u113 Z2575 113),(R Z6163 u54 54),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7073,Z3489,Z3489⟩⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨Z1818,(R (R Z5331 u86 86) u102 102),Z1818,Z1818⟩,⟨(R u63 Z2820 63),Z6547,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3703,(R Z7424 u92 92),Z3703,Z3703⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4879 u48 48) u72 72),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2096,(R Z5577 u48 48),Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z6708,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3915,(R Z7675 u92 92),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4020 u72 72),Z7756,(R u65 Z20 65)⟩,⟨Z936,(R Z4931 u84 84),Z936,Z936⟩,⟨(R u106 Z2182 106),(R Z5779 u48 48),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3093,(R Z6746 u54 54),Z3093,Z3093⟩⟩,⟨⟨(R Z191 u84 84),(R Z4232 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1273,(R Z5078 u86 86),Z1273,Z1273⟩,⟨(R Z2398 u102 102),Z6040,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3321,(R Z6969 u54 54),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z441 65),Z4464,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1533 94),(R (R Z5231 u48 48) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2666,Z6312,Z2666,Z2666⟩,⟨Z3561,(R Z7135 u54 54),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z634 15),(R Z4750 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1860,(R Z5381 u86 86),Z1860,Z1860⟩,⟨(R u104 Z2888 104),Z6592,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3746,(R Z7488 u54 54),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,Z7795,(R u1 Z37 1)⟩,⟨(R u18 Z985 18),Z4966,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2229,(R Z5814 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6809,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4278 u86 86) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1308 18),Z5113,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6091,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3393,Z6998,Z3393,Z3393⟩⟩,⟨⟨Z486,Z4588,Z486,Z486⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5275 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2697 u84 84),Z6420,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3633,(R Z7320 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4781 u72 72) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1922 u102 102),(R (R Z5413 u48 48) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6655 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3829,Z7597,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4126 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R (R Z5025 u48 48) u102 102),Z1069,Z1069⟩,⟨Z2295,Z5955,Z2295,Z2295⟩,⟨Z3209,(R Z6854 u54 54),Z3209,Z3209⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4314,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5163 u102 102),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2541,Z6135,Z2541,Z2541⟩,⟨Z3452,(R Z7030 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z530 15),Z4644,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1787,(R Z5305 u84 84),Z1787,Z1787⟩,⟨Z2750,(R (R Z6475 u92 92) u108 108),Z2750,Z2750⟩,⟨Z3670,Z7385,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4829 u72 72) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,Z5550,Z2029,Z2029⟩,⟨Z2995,(R (R Z6684 u54 54) u108 108),Z2995,Z2995⟩,⟨Z3873,(R Z7648 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R Z4176 u48 48),Z141,Z141⟩,⟨Z1167,Z5055,Z1167,Z1167⟩,⟨Z2356,Z6007,Z2356,Z2356⟩,⟨(R u63 Z3240 63),Z6892,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z364,Z4370,Z364,Z364⟩,⟨(R Z1420 u32 32),(R (R (R Z5199 u84 84) u86 86) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u49 Z2598 49),Z6244,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7095 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z581,(R Z4716 u48 48),Z581,Z581⟩,⟨Z1826,(R Z5337 u86 86),Z1826,Z1826⟩,⟨(R u127 Z2840 127),Z6555,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R (R Z7429 u92 92) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4899 u48 48) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u42 42),(R Z5582 u48 48),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z6715,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3978 u72 72),(R (R (R Z7680 u54 54) u92 92) u108 108),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u48 48) u72 72),(R Z7760 u108 108),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z4935 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5787,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6776,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4242 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1285,(R Z5083 u86 86),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6056 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z6974 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z450 65),(R Z4500 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5237 u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2670,Z6328,Z2670,Z2670⟩,⟨Z3575,Z7146,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z648 79),(R Z4758 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1873,(R (R Z5387 u86 86) u102 102),Z1873,Z1873⟩,⟨(R u104 Z2897 104),Z6600,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3767,(R Z7572 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4088 u102 102),(R Z7808 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1025,(R Z4982 u102 102),Z1025,Z1025⟩,⟨(R Z2238 u108 108),(R Z5828 u48 48),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6819 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z247,(R Z4290 u86 86),Z247,Z247⟩,⟨Z1324,(R Z5148 u102 102),Z1324,Z1324⟩,⟨(R u113 Z2528 113),(R Z6096 u54 54),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z7004 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z496,(R Z4604 u102 102),Z496,Z496⟩,⟨Z1735,(R (R Z5280 u84 84) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2713 49),Z6440,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3641,(R Z7333 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z702,(R (R Z4789 u72 72) u86 86),Z702,Z702⟩,⟨Z1933,Z5429,Z1933,Z1933⟩,⟨(R u113 Z2955 113),Z6663,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,(R Z7621 u54 54),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1074 u86 86),Z5030,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2319,Z5968,Z2319,Z2319⟩,⟨(R u94 Z3213 94),Z6862,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4322,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1396,Z5170,Z1396,Z1396⟩,⟨(R u49 Z2549 49),Z6147,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z7035,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z544 79),(R Z4680 u48 48),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1796,(R (R Z5309 u48 48) u84 84),Z1796,Z1796⟩,⟨(R Z2801 u86 86),(R (R Z6487 u54 54) u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3682,Z7392,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z739 15),(R Z4865 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2073 104),(R Z5556 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3004,Z6692,Z3004,Z3004⟩,⟨Z3877,(R (R Z7655 u92 92) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z160,Z4188,Z160,Z160⟩,⟨Z1235,(R Z5063 u84 84),Z1235,Z1235⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6012 u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3254 127),Z6900,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4400,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R (R (R Z5204 u48 48) u84 84) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2622 113),Z6264,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,Z7104,Z3517,Z3517⟩⟩,⟨⟨Z588,Z4732,Z588,Z588⟩,⟨Z1833,(R (R Z5348 u48 48) u86 86),Z1833,Z1833⟩,⟨(R u127 Z2849 127),(R Z6563 u54 54),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,(R Z7433 u92 92),Z3726,Z3726⟩⟩,⟨⟨(R u18 Z876 18),(R Z4912 u102 102),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u106 Z2115 106),Z5586,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R Z6726 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z3988 u72 72) u86 86),(R Z7684 u92 92),(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4044 u72 72),Z7767,(R u65 Z28 65)⟩,⟨Z969,(R Z4940 u86 86),Z969,Z969⟩,⟨Z2191,(R Z5794 u102 102),Z2191,Z2191⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z6781 u92 92),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4252 u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1290 18),(R Z5087 u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6068,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R Z6979 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z473,Z4512,Z473,Z473⟩,⟨Z1659,(R Z5245 u84 84),Z1659,Z1659⟩,⟨Z2678,Z6339,Z2678,Z2678⟩,⟨Z3589,(R Z7166 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z659 79),(R Z4766 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1894,(R Z5394 u86 86),Z1894,Z1894⟩,⟨Z2912,Z6615,Z2912,Z2912⟩,⟨Z3793,(R (R Z7576 u54 54) u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4104,(R Z7817 u54 54),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1037,Z5015,Z1037,Z1037⟩,⟨Z2251,(R Z5858 u48 48),Z2251,Z2251⟩,⟨Z3177,(R Z6825 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z263,(R (R Z4298 u48 48) u86 86),Z263,Z263⟩,⟨Z1343,(R Z5153 u48 48),Z1343,Z1343⟩,⟨(R u113 Z2532 113),Z6111,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z7010,Z3420,Z3420⟩⟩,⟨⟨(R u106 Z501 106),(R Z4616 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u106 Z1753 106),(R (R Z5284 u84 84) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2731 113),Z6448,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,(R Z7340 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4796 u72 72) u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1977,(R Z5517 u48 48),Z1977,Z1977⟩,⟨Z2978,Z6671,Z2978,Z2978⟩,⟨Z3849,Z7629,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R Z5043 u48 48),Z1141,Z1141⟩,⟨Z2339,(R Z5983 u92 92),Z2339,Z2339⟩,⟨(R u94 Z3223 94),(R Z6877 u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z320 15),Z4340,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,(R Z5188 u48 48),Z1403,Z1403⟩,⟨(R u113 Z2569 113),Z6155,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,Z7065,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z555 79),(R Z4694 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1813,(R (R Z5318 u86 86) u102 102),Z1813,Z1813⟩,⟨(R (R Z2805 u86 86) u102 102),Z6535,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3688,(R Z7411 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4873 u72 72) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z5562 u48 48),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u106 Z3008 106),Z6700,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3881,(R (R Z7662 u92 92) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z165,(R Z4200 u84 84),Z165,Z165⟩,⟨Z1241,(R (R Z5069 u48 48) u84 84),Z1241,Z1241⟩,⟨Z2378,Z6020,Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z6930 u54 54),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4410,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1480 94),(R Z5212 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7110 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4737 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u104 Z1845 104),(R Z5361 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2859,Z6571,Z2859,Z2859⟩,⟨Z3733,(R Z7451 u54 54),Z3733,Z3733⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),Z4919,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u106 Z2168 106),(R Z5756 u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3068,Z6733,Z3068,Z3068⟩,⟨(R Z3996 u72 72),Z7733,(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31338 ok31338)
