import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s29171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 101162318364728) (lf 57349)) (node (lf 100617059377319) (lf 7084387486198430908456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1004410480183771174) (lf 1663051) (lf 1663051)) (node (lf 140753663541456) (lf 115455700910088) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7453250302387237781643) (lf 954842291477086224) (lf 134148204101736) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1116992771199516724) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120410953392339) (lf 122607895380024) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284664) (lf 909808493555744788) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 9298113855443775946768) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 9298113889528636407886) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120885333) (lf 990906280049344592) (lf 8120885333) (lf 8120885333)) (node (lf 2023615) (lf 7231970444888118886438) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 1117024657037197336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 134153237331976) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 828755793682972680) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 1098981670956531760) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3441009) (lf 936852083834486844) (lf 1089541)) (node (lf 57727112241161) (lf 131952670539816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 1004413778987139114) (lf 13624713357) (lf 13624713357)) (node (lf 16309182643) (lf 747674510937079820) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 756683905725431824) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 1080981565829988404) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820755) (lf 122608163815484) (lf 6241820755) (lf 6241820755)) (node (lf 16846315707) (lf 8117396136133673811988) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 1134992876326060056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 120953259155548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952513) (lf 91266713714726) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414155484147122316) (lf 9297942725255005323292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 882782499154460684) (lf 565315) (lf 565315)) (node (lf 8121098345) (lf 120952453464072) (lf 8121098345) (lf 8121098345)) (node (lf 3408183) (lf 990907372917112880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 9002947964452679057476) (lf 2617319431)) (node (lf 15772115115) (lf 9150404811357684154414) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 108864469516336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104933028069) (lf 7305739392490930634764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 9150666024534118629430) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327672045637) (lf 107759119622212) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245757) (lf 9002893894868871446548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 100059182432280) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 122605478772744) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 846753699786227720) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 7305793452179133595690) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 9298023790048298139676) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 122604942589964) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930661) (lf 936849882931986440) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 846774593460338738) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2751668233) (lf 14227767331) (lf 8117513262709334491216) (lf 2751668233)) (node (lf 131403384971431) (lf 119858445107246) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 134155384815664) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 945832894541742092) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072136) (lf 9150404794865009737744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 113262583201856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 108864469827654) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007735) (lf 1098959680724369428) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 12482723864) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 111063492804616) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 990873288056143880) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 846777889042399280) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 7822203205952626606120) (lf 10805813393) (lf 10805813393)) (node (lf 7047094343) (lf 891794096455729172) (lf 7047094343) (lf 7047094343)) (node (lf 16040911055) (lf 990899676335603720) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 7305793459875714990136) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3342691) (lf 7674728343549600366652) (lf 90119)) (node (lf 127005875314855) (lf 8855274917277769089064) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 105014501376038) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 120953527566344) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 6198808649475800924176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439150206995) (lf 1135009369000722484) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410819158163) (lf 882808887433527356) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 81371108605972) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 8855419019271705673744) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 136353267253326) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120885273) (lf 114356189388880) (lf 8120885273) (lf 8120885273)) (node (lf 2105473) (lf 882796793409601574) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 756690502795198492) (lf 103914386186389) (lf 103914386186389)) (node (lf 70922862567473) (lf 666609717040283660) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876165) (lf 936842186350477320) (lf 1876165) (lf 1876165)) (node (lf 3326251) (lf 945863679390810160) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 990895279094595644) (lf 1409392645)) (node (lf 10920724719606218145800) (lf 9298239969427482083368) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832771213) (lf 945860936517435434) (lf 14832771213) (lf 14832771213)) (node (lf 68727597867093) (lf 765688909715030028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155205) (lf 7822176171160722800656) (lf 1155205) (lf 1155205)) (node (lf 64324987412501) (lf 16912449588) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 891820491177246788) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 7231970434992514236436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 864783491727163416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 136354072559706) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1099000919389798492) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 882798990016774186) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 10469408796) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 909832137485139980) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 828760191729549320) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326265) (lf 120953259130928) (lf 3326265) (lf 3326265)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 990899677409542212) (lf 4765048839)) (node (lf 129205167022219) (lf 7822284274044454305838) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967755) (lf 122609505796144) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135043461982863588) (lf 828739304498331660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892968591) (lf 819734300642934800) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 8855301948771138011194) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 122608700719172) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224522429) (lf 8117504222524730900500) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677893641) (lf 117653515960344) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860085) (lf 12818186248) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 990868890009567240) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375377) (lf 909820590197129258) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 9298113862040845713436) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 1098955282677751820) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 101162317971464) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178821) (lf 882803390479368242) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 14362894422) (lf 990906274479308880) (lf 2885787659)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 882803389875388466) (lf 16174948497) (lf 16174948497)) (node (lf 16577781975) (lf 1098955282677825548) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 8855274904083629555728) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772813353) (lf 9298113881832055013440) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 765703203366191142) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 12885426200) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 114355585286152) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 765703198936973320) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 990893079265738800) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 819747494782468136) (lf 319523) (lf 319523)) (node (lf 7047012361) (lf 1004417076045676564) (lf 7047012361) (lf 7047012361)) (node (lf 1974385) (lf 936857579513495560) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 8117459206319666413624) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 9002893916859104002108) (lf 1106053)) (node (lf 819750800968704134) (lf 9298023796645367906344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13893197963) (lf 105014769352746) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 666609713886167052) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094170578948) (lf 6862891436130552741904) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133602945163411) (lf 1116998268757737524) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092909203) (lf 936853738470637628) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 9150666003643397701648) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719529) (lf 119860995244116) (lf 106115288719529) (lf 106115288719529)) (node (lf 991257) (lf 122609506025552) (lf 991257) (lf 991257)) (node (lf 8658034801) (lf 7748569350945473429542) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 92369446043676) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288176160) (lf 1004396184787566604) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 97859890708488) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 1098986069003108400) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3309941) (lf 1098981670956892220) (lf 1155205)) (node (lf 1400875) (lf 864786790262145070) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 1099000916034355242) (lf 114362766885004) (lf 114362766885004)) (node (lf 112434676557187077582389332) (lf 882782497342357516) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 9297915697060171284496) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 8855301946572114755638) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 909834883244310596) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366109) (lf 846758101054357524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747780) (lf 1134999473395925016) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 138554572243056) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 134155384815720) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 93465736511530) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 7084387479601361141788) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 1004417075508805644) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 945853783786012680) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 134148204068912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 1098986069003436100) (lf 13355901063)) (node (lf 1548429) (lf 9298023799943902789678) (lf 1548429) (lf 1548429)) (node (lf 131405532684431) (lf 120952655151152) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982748884) (lf 846753703007846412) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 26939175854093) (lf 954842291477315600) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957911) (lf 117660227125306) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 909835989198389318) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 8117513229723985657876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946378259) (lf 138546787024920) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 105015708942344) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 765693303332175880) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 990885383489945642) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 122605479002132) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 909830483788398600) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 990889781804892210) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 16644595832) (lf 1098992666073202768) (lf 9597722763)) (node (lf 62125695688745) (lf 9298276001523035996206) (lf 62125695688745) (lf 62125695688745)) (node (lf 63228026200147) (lf 936846585403932722) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121131113) (lf 765693303735009300) (lf 8121131113) (lf 8121131113))) (node (node (lf 114359947894926) (lf 105562780467216) (lf 114359947894926) (lf 114359947894926)) (node (lf 35737953558553) (lf 8855419045659984740416) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 111057654505546) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105567) (lf 891803990382477350) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 13825064984) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135012671898730652) (lf 122610311200776) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 882796790993436680) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 882808885621522480) (lf 3162407) (lf 3162407))) (node (node (lf 1876137) (lf 11274715176) (lf 1876137) (lf 1876137)) (node (lf 860229) (lf 1004423673115541524) (lf 860229) (lf 860229)) (node (lf 62129454063665) (lf 1098987168514752520) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359067) (lf 7748569360841078079544) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 909830486070214716) (lf 1204359)) (node (lf 1035927981531652230) (lf 9150539916047970631720) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027415749) (lf 882798991828877354) (lf 14027415749) (lf 14027415749)) (node (lf 16577880275) (lf 666609717644263436) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 8855139796094808195088) (lf 10537246859) (lf 10537246859)) (node (lf 133053122240658) (lf 14227767348) (lf 133053122240658) (lf 133053122240658)) (node (lf 8929188018558074372242) (lf 1004418178241675324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599019) (lf 7231952420594004721684) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801155093) (lf 783712100156669976) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897448) (lf 138552693194836) (lf 105565532897448) (lf 105565532897448)) (node (lf 50033349713947) (lf 122609640210514) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050865) (lf 9002947947960004640806) (lf 17249050865) (lf 17249050865))) (node (node (lf 6936696433977169445004) (lf 783712100559470620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118368) (lf 1004403881369075724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 108856349163528) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 111057922768944) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3187075) (lf 891820485607211076) (lf 1613957)) (node (lf 12550791339) (lf 1135002771930906670) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 122608163455024) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 76973062094860) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956875) (lf 7084333429808762830864) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950966136852) (lf 9150539923744552026166) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6241820693) (lf 945863680263340100) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672658288700) (lf 7748515297854340235284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 11677319192) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 105012755791880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 666609712007053320) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 9002839863767970807850) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 9297996768450533867548) (lf 1319055) (lf 1319055)) (node (lf 14295801989) (lf 1004423672578670604) (lf 14295801989) (lf 14295801989)) (node (lf 16846250155) (lf 846777889042399240) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 828760194950823986) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 85766403489816) (lf 1098987168515031110) (lf 1140924423)) (node (lf 61026049810471) (lf 8855392014166615818286) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 12818677808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 909804097522712588) (lf 7986798647) (lf 7986798647))) (node (node (lf 44533509398541) (lf 7084369458605781860368) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 1004417079401119814) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056891) (lf 990873289130475540) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 1080963973643681816) (lf 6107389979) (lf 6107389979)) (node (lf 11658900734477227950108) (lf 107758515421192) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 843877) (lf 846758097832804360) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 846774590507466800) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 9298275991627431346204) (lf 4362346525) (lf 4362346525)) (node (lf 581701) (lf 1004406080929234964) (lf 581701) (lf 581701)) (node (lf 16175194319) (lf 103361072824328) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 8117414170323392626744) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 783705503086870544) (lf 1098993765584797778) (lf 13624270987)) (node (lf 35737416572945) (lf 963870381587218484) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438020456222141603906) (lf 1099000916571226162) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554745) (lf 801722100888240148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 138551351017536) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553951382) (lf 1098989367538212938) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 91266713255974) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 14630469656) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 7248273416) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 91266444738568) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 945859281344233520) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952419553314) (lf 7822239234749645635624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 663561) (lf 81371108990996) (lf 663561) (lf 663561)) (node (lf 111225898279994892218925104) (lf 990906273405468680) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277149) (lf 9002956965054864048184) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 1098979471933669432) (lf 90117)) (node (lf 96218610196615) (lf 7822257249148155150376) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 1004411579695415334) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541456) (lf 115455969345544) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1155085) (lf 9663873040) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333628944) (lf 1135007169977434164) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 133605092925651) (lf 122607895412792) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905708437688) (lf 945837291111579668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 117661569302606) (lf 66524279119913) (lf 66524279119913)) (node (lf 5839167513) (lf 990906273606893648) (lf 5839167513) (lf 5839167513)) (node (lf 1958111) (lf 846767996390572070) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 1135039055815114776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 134148203995144) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 846770192460890120) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 891820483057057840) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3457393) (lf 9002947960054632546364) (lf 872488965)) (node (lf 31339370061833) (lf 136350717116456) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832722061) (lf 936853737262678058) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 747674511205515276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537279629) (lf 6715371526736136437776) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864371) (lf 14630469684) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933445) (lf 103361341546556) (lf 5704933445) (lf 5704933445)) (node (lf 16846250203) (lf 828743702276407316) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 783718697226534936) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 122610311299164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1157563659344281792) (lf 1098969576328986662) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8117414157133615890572) (lf 837755296490618908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 1004410478438940684) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 6979715080) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 115455700910128) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 8117513256112264724548) (lf 4764803079)) (node (lf 15771984011) (lf 7084387489496965791790) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465358) (lf 111063492804656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028053) (lf 7674674273965792755724) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 8855220860888101011472) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 9298276005921082507318) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 122608700686404) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067049149) (lf 891794097059708948) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429905047) (lf 102258474123288) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 105014500835336) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353237) (lf 882782497342062600) (lf 16980353237) (lf 16980353237)) (node (lf 3260685) (lf 8117450191423830261802) (lf 3260685) (lf 3260685))) (node (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 105012756578316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 945857082320945160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 9002857882564526833714) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 945870278205522000) (lf 79790579942186610048679940)) (node (lf 855780147877691534) (lf 8855419035764380090414) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965201) (lf 860288695843356722) (lf 7583965201) (lf 7583965201)) (node (lf 16712130743) (lf 990868890815528972) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849055752) (lf 7084387473004291375120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 122608834936902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007727) (lf 765703199339659302) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1080966172666970136) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 111057050353672) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 81370839941128) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 882806686598234160) (lf 3440925) (lf 3440925))) (node (node (lf 12953329821) (lf 95668786282536) (lf 12953329821) (lf 12953329821)) (node (lf 5436399625) (lf 909808494965243924) (lf 5436399625) (lf 5436399625)) (node (lf 16040911023) (lf 107759119400968) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 7748515317645549535288) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 8117450201319434911804) (lf 155655)) (node (lf 127004935774343) (lf 7822284270745919422504) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291233317385788735498) (lf 122606687420454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 7248609288) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 6420169578360718196752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 954868679756480564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133604958691475) (lf 1004410481660166204) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615731) (lf 1098959680723877908) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 138552290541646) (lf 66524816023577) (lf 66524816023577)) (node (lf 991317) (lf 122609505992784) (lf 991317) (lf 991317)) (node (lf 8658067577) (lf 891803992664358950) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 6862945485923151052828) (lf 121506572230805) (lf 121506572230805)) (node (lf 96716463925156082222497824) (lf 1004384090159480844) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892455) (lf 990885382684229640) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 990899676335603760) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 990895279363031100) (lf 4630618117)) (node (lf 89464347826477860678582280) (lf 9298275998224501112872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832672909) (lf 990885382885965866) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867061) (lf 801717702841729036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286285) (lf 92368640737296) (lf 1286285) (lf 1286285)) (node (lf 33538930286613) (lf 1135039055815114804) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045651) (lf 891820484734795844) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072701) (lf 7674692292762348781588) (lf 2072701) (lf 2072701))) (node (node (lf 116558702747794) (lf 11274616856) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 12818677864) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227907) (lf 909820588183650346) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 1080949679992504348) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 909804096918732812) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 846774590507466760) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 120953527566384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 9003002007648207601732) (lf 11208351879)) (node (lf 1053944579064422538) (lf 7896071250339426730030) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405666967751) (lf 115461539381296) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982863572) (lf 7231970430594467725324) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842263877932630150) (lf 837748699420852240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 113262180548666) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206611) (lf 1098986074036666436) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664395965) (lf 936830093333495828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3825410069) (lf 426008) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 14965669896) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 76972793364488) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 909820590465564714) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 117658213859356) (lf 1826967) (lf 1826967)) (node (lf 127008023044231) (lf 1099000914021089292) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441600868452) (lf 1098979471933243400) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227973) (lf 891810589734125618) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 1080981565829988387) (lf 9003002014245277368400) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 1004410480989077554) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233932) (lf 7822284257551779889168) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772813337) (lf 117660629778496) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839151175) (lf 1004418179181199434) (lf 5839151175) (lf 5839151175)) (node (lf 2105595) (lf 801731996492890150) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1080969471201902616) (lf 14698373275) (lf 14698373275)) (node (lf 16980123837) (lf 122609505796104) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 91262686642184) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 101162049536048) (lf 3440927) (lf 3440927))) (node (node (lf 352291) (lf 837761893560385576) (lf 352291) (lf 352291)) (node (lf 663621) (lf 945837291984273428) (lf 663621) (lf 663621)) (node (lf 62129722695761) (lf 990900775847247880) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227987) (lf 891813888269008952) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 7674737350748855124028) (lf 1138821)) (node (lf 1035927981531660455) (lf 113260972589096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15772377291) (lf 122606955397162) (lf 15772377291) (lf 15772377291)) (node (lf 16846332147) (lf 6789068428839538032652) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930116) (lf 7084252365015470014480) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133603213598867) (lf 1135012667535654964) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361344659) (lf 936852082962071612) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332411) (lf 7674647256766074994708) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004497941) (lf 9298239956233342550032) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 9298140914424935563348) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1098992666073096272) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 8117504232420335550502) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 8855193845887406506012) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 76970042195980) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 101158828245000) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 909835981346619440) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 954858784151732270) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120960239353996) (lf 105015306240048) (lf 120960239353996) (lf 120960239353996)) (node (lf 112434676557187077582258228) (lf 909804095509233676) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301739535) (lf 783705503489703952) (lf 5301739535) (lf 5301739535)) (node (lf 11363464596172608782356) (lf 9150449851752004452406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327135158293) (lf 1004413780731969604) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 9002857866071852417044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 95661001654296) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 138555109113976) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567320846287716436) (lf 134153237332076) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3326211) (lf 1098971775351783466) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6778691653) (lf 945832893937762316) (lf 6778691653) (lf 6778691653)) (node (lf 16040943819) (lf 97863514603528) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 134148204101680) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 936857581124190278) (lf 13356032135)) (node (lf 12617859212) (lf 113261375242286) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125297862) (lf 122610311200816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147507) (lf 7305793435686459179020) (lf 8121147507) (lf 8121147507))) (node (node (lf 26939175854089) (lf 9664102416) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669491) (lf 119859250413626) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 1004413780866187334) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153060609606779068) (lf 945837292588253204) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3959660571) (lf 864791188308672536) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 105015977410568) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 81367081844744) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 990885383758381098) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 801722103908155412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 936852081955274760) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 1098976173398753330) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 1117024657037197347) (lf 990907373990936658) (lf 10403029131)) (node (lf 35737416622097) (lf 837769590141796404) (lf 35737416622097) (lf 35737416622097)) (node (lf 50033483997203) (lf 1004423675128807474) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306077753) (lf 6789167512429386874900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114359947894924) (lf 8855301925681393827856) (lf 114359947894924) (lf 114359947894924)) (node (lf 66524816023607) (lf 9298140903429819285568) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 122609103339594) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105535) (lf 909818389160394790) (lf 2105535) (lf 2105535))) (node (node (lf 51129237069845) (lf 14227767320) (lf 51129237069845) (lf 51129237069845)) (node (lf 532543) (lf 12818645000) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 909818389160312840) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 891816085010481200) (lf 3211559) (lf 3211559))) (node (node (lf 1876101) (lf 1080956277062271016) (lf 1876101) (lf 1876101)) (node (lf 565257) (lf 105013293416468) (lf 565257) (lf 565257)) (node (lf 111225898279995991999184976) (lf 111057654333448) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3391835) (lf 936849884542795832) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 7748569363040101335100) (lf 1204363)) (node (lf 1384489) (lf 9298113868637915480104) (lf 1384489) (lf 1384489)) (node (lf 14832771275) (lf 1004410480452206634) (lf 14832771275) (lf 14832771275)) (node (lf 16577880243) (lf 666609717912698892) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155211) (lf 9150287701274697891856) (lf 1155211) (lf 1155211)) (node (lf 133053390676114) (lf 1080980466318344244) (lf 133053390676114) (lf 133053390676114)) (node (lf 8929206032956583854226) (lf 990895278490615868) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599003) (lf 7453313349478921994260) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 864776894657298456) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 9150666041026793046100) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 115455969452114) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050817) (lf 945847188192903206) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 7084333436405832597532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151800) (lf 846753702135431180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 111055640854536) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 1098989367538040880) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9002902928456405270596) (lf 1105927)) (node (lf 11745452171) (lf 7084369475098456277038) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139655) (lf 107764957872176) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 1098955282677366796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 7822203192758487072784) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 1004418178778546244) (lf 7852433477) (lf 7852433477)) (node (lf 114852565098911132447113276) (lf 8117450179329202356244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159251) (lf 1080959575597105176) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 76972189384712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 747674506507681800) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293449) (lf 7231970447087142141994) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 7822284264148849655836) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 76972793782284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 882806686598234120) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 9002839868166017318962) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 1597464) (lf 936859780415881290) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 9298113871936450363438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 14966161456) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 909804097791148044) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398537) (lf 7822239221555506102288) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968418983) (lf 9150666026733141884986) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 990900776048754758) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056887) (lf 9003001981259928535060) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1116992771199516696) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696718364) (lf 122608700391432) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 876645) (lf 882786895388639240) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 882803388063301680) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 783718697629237288) (lf 2214797329) (lf 2214797329)) (node (lf 7047012421) (lf 882810540257738772) (lf 7047012421) (lf 7047012421)) (node (lf 16175194287) (lf 103361341259784) (lf 16175194287) (lf 16175194287)) (node (lf 3260747) (lf 846777891995222072) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11476885643) (lf 79168327057424) (lf 120953527664732) (lf 11476885643)) (node (lf 62126769446953) (lf 981884780365135924) (lf 62126769446953) (lf 62126769446953)) (node (lf 102157552558725185994768402) (lf 1004406083345154104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283577) (lf 828743699055116308) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570453523) (lf 8855364976076177129488) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 9150666030031676768320) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553853078) (lf 1099000918181838922) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 1098969576328527910) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 16107044888) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 12818677768) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 91266713174024) (lf 7852597349) (lf 7852597349)) (node (lf 3375401) (lf 990895278289027120) (lf 3375401) (lf 3375401))) (node (node (lf 88859811084653856798556166) (lf 100066832859176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 122605479493652) (lf 7047094281) (lf 7047094281)) (node (lf 140753663541456) (lf 114356189265928) (lf 140753663541456) (lf 140753663541456)) (node (lf 3293533) (lf 990893080071340088) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 7305793462074738245692) (lf 286725)) (node (lf 127005338443943) (lf 8043618178033072422952) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 1004413778718703654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17181843664) (lf 1098993765584617480) (lf 17181843664) (lf 17181843664))) (node (node (lf 15944059559947) (lf 1080943082922508304) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 12482723892) (lf 1466419) (lf 1466419)) (node (lf 118211795902611) (lf 1099000916973879352) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754200477880) (lf 990873288056373268) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013723795) (lf 8855401004873196158992) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 119860592590926) (lf 66524279119897) (lf 66524279119897)) (node (lf 991319) (lf 1004423677142073424) (lf 991319) (lf 991319)) (node (lf 1958079) (lf 846767996659007526) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 1135043453861691416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222010417) (lf 134155384815624) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 882798990016725000) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 909834881834975280) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 945859282820808764) (lf 1409359877)) (node (lf 57728186064937) (lf 138549740404776) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832771269) (lf 936842187357421610) (lf 14832771269) (lf 14832771269)) (node (lf 2007157) (lf 765688905688498188) (lf 2007157) (lf 2007157))) (node (node (lf 1187981) (lf 6862945479326081286160) (lf 1187981) (lf 1187981)) (node (lf 33538661834773) (lf 16107044916) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852433491) (lf 122608163848252) (lf 7852433491) (lf 7852433491)) (node (lf 16846250171) (lf 828743702544842772) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670533) (lf 92362466721816) (lf 117108525670533) (lf 117108525670533)) (node (lf 94902964506261946789871642) (lf 138552827412566) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 120953527591004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 828755793683021866) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 864776894657495068) (lf 270351) (lf 270351)) (node (lf 614467) (lf 891817738975625228) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 7248150536) (lf 7584161833) (lf 7584161833)) (node (lf 3506487) (lf 115455969345584) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 9002956971651933814852) (lf 2617368583)) (node (lf 102816082649227) (lf 102266258800686) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 122609103093808) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205973) (lf 8117396131735627300876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 9150368766067990708240) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 7822284280641524072506) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045589) (lf 107764958199876) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719069) (lf 9002920916466635718676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 963870385950048390) (lf 105557411659800) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 122606686879752) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832803997) (lf 891789696731021320) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 882798992432857130) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 116558702215196) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 76973062479884) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750628) (lf 990893079265738760) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522881) (lf 7305793456577180106802) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 1080980466318344227) (lf 9002956978249003581520) (lf 1138699)) (node (lf 1071961176664260774) (lf 9298140893534214635566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948559) (lf 1004406082942500914) (lf 16174948559) (lf 16174948559)) (node (lf 16577880279) (lf 990868891083964428) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059469) (lf 7822257235954015617040) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 8855392024062220468288) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 936859779543466058) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007711) (lf 7674611237864660615206) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 1135009369000722456) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 122609103093768) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 81371108376584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 909828284765110320) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 9150368779262130241576) (lf 12953329809) (lf 12953329809)) (node (lf 860231) (lf 1004413777510744084) (lf 860231) (lf 860231)) (node (lf 16040714415) (lf 107759387836424) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 882806689014251576) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 882808888037507132) (lf 155659)) (node (lf 100617059360903) (lf 105564391079976) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698537163) (lf 122606687453222) (lf 14698537163) (lf 14698537163)) (node (lf 8255332435) (lf 134148204068872) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206973497100812292) (lf 702640710196887568) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816619585683) (lf 12885426228) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 909830485197799484) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615723) (lf 6789203541226405904404) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 136349106503696) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 117661971955796) (lf 66524279021593) (lf 66524279021593)) (node (lf 696345) (lf 114362027966544) (lf 696345) (lf 696345)) (node (lf 8658067569) (lf 909818391173873702) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 7084306414808068325404) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241712) (lf 1004393985764278284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274567) (lf 93465468026888) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 107759119401008) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3228021) (lf 9003002003250161090620) (lf 4630683653)) (node (lf 12416524455) (lf 819750793317351470) (lf 12416524455) (lf 12416524455)) (node (lf 120960239354052) (lf 1004423674591936554) (lf 120960239354052) (lf 120960239354052)) (node (lf 66528305913909) (lf 828739301008605196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973579) (lf 8855193839290336739344) (lf 1140973579) (lf 1140973579)) (node (lf 64325524332597) (lf 7822284278442500816950) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 1004411581708681284) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732019293) (lf 8117414150532183326740) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 116558232961156) (lf 1080956277062172696) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 9298239996915272777818) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 14966161512) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 990885382684278826) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 1134992876326256668) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 1004413776973873164) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 882803388063301640) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 1098999263142838320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 107759388131396) (lf 13355835527)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 114912858267791) (lf 122609640030256) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117027414004498644) (lf 7674692288364302270476) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1187857) (lf 864770297587728400) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 116560715481146) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 1098986069003329604) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153060609606975708) (lf 936830093601931284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3825410057) (lf 131948911951896) (lf 3825410057) (lf 3825410057)) (node (lf 35738221977629) (lf 105015306240008) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 76973061799944) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 936842187961401386) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 860280997248581652) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 882808885621522440) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 9002947954557074407474) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033385995) (lf 1135024762163740707) (lf 114356457898064) (lf 5033385995)) (node (lf 35737416622121) (lf 9150666020136072118318) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 909824987639660594) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 747678908983590932) (lf 16577650871) (lf 16577650871))) (node (node (lf 114358941237388) (lf 7896071233846752313360) (lf 114358941237388) (lf 114358941237388)) (node (lf 66524279136309) (lf 8855401031261475225664) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 990902975072010314) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105591) (lf 828753594659766310) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 1116998268757737496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 122609640030216) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 828753594659684360) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 101162317971504) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 864783491727261736) (lf 417827) (lf 417827)) (node (lf 7047094341) (lf 1004418175557320724) (lf 7047094341) (lf 7047094341)) (node (lf 62129722695729) (lf 108858631045128) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277139) (lf 8117477220718175928376) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 891816087292264508) (lf 1204357)) (node (lf 1035923583082487942) (lf 116559507521576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 1004406082405629994) (lf 14698504331) (lf 14698504331)) (node (lf 16443662547) (lf 7231790286609372577804) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940491) (lf 7822122127965194256400) (lf 9731940491) (lf 9731940491)) (node (lf 102266796662930) (lf 13825065012) (lf 102266796662930) (lf 102266796662930)) (node (lf 8929206034056162730178) (lf 1004417078730031164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255135803) (lf 801722104512135188) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 9298275985030361579536) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 131955623329876) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 1099000918584492112) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 936839988938145830) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 9150341751067296202780) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171361) (lf 122604942131212) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 103358119936008) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 108858631045168) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1220741) (lf 3252619) (lf 8117459212916736180292) (lf 1220741)) (node (lf 10994736874783047434250) (lf 11677368366) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120959836651660) (lf 122607492284464) (lf 120959836651660) (lf 120959836651660)) (node (lf 112434528969722038816768052) (lf 990868890009862156) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154239499) (lf 6715398548333900709904) (lf 3154239499) (lf 3154239499)) (node (lf 11363716799950966136882) (lf 113261912113206) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820741) (lf 936856481008582724) (lf 6241820741) (lf 6241820741)) (node (lf 68727329235005) (lf 7305793440084505690132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 819750793317302296) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 9298276037806919712880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567303803656110108) (lf 134148204101727) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3350935) (lf 7305739408983605051434) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 8855274910680699322396) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1004418175020449804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 97863783038984) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 6936804531906789441586) (lf 3178813) (lf 3178813)))) (node (node (node (lf 891803995751956615) (lf 783705504496336912) (lf 990900776652734534) (lf 891803995751956615)) (node (lf 1433647) (lf 8855364992568851546158) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 12818645040) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 882782499758440460) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175837705) (lf 1080943082922737680) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 131953878499386) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 936857586962661446) (lf 134705007206597) (lf 134705007206597)) (node (lf 1139548161054572732) (lf 9002956945263654748180) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107144219) (lf 954863182198259736) (lf 6107144219) (lf 6107144219)) (node (lf 11658630518499585720348) (lf 122608163454984) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1827031) (lf 801722100888010760) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 93465736970282) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 9150666010240467468316) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1004400583371014164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 945859281344233480) (lf 16175194347) (lf 16175194347)) (node (lf 3490121) (lf 7231970454783723536440) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11476770955) (lf 702640708586242064) (lf 9003002015344788996178) (lf 11476770955)) (node (lf 62126769446959) (lf 864791188308672564) (lf 62126769446959) (lf 62126769446959)) (node (lf 63228026216531) (lf 122607492726834) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131065) (lf 7231889370199221420052) (lf 8121131065) (lf 8121131065))) (node (node (lf 1204243) (lf 9150449830861283524624) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951430) (lf 111057922941002) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 990883183661023270) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 1117009263874179096) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 6980100104) (lf 516155) (lf 516155)) (node (lf 1089999768121016514) (lf 936839987327189000) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227943) (lf 909830483788398640) (lf 3227943) (lf 3227943))) (node (node (lf 15302197380) (lf 1134999473396023336) (lf 15302197380) (lf 15302197380)) (node (lf 7046995977) (lf 81370840555540) (lf 7046995977) (lf 7046995977)) (node (lf 111225344864161882050265136) (lf 111057922768904) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3178845) (lf 936849884811231288) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 8117504244514963456060) (lf 1597587)) (node (lf 26940786663433) (lf 117659019165736) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027415693) (lf 891817740988891178) (lf 14027415693) (lf 14027415693)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 9297861653864642740240) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322962) (lf 1135023662652096564) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929206034056095482002) (lf 1004423675799896124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 10469212184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 9298239993616737894484) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608357357895706) (lf 122609640243282) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 990883184466690086) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 95667980976156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 1004406080392364044) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584161895) (lf 114354578391048) (lf 7584161895) (lf 7584161895)) (node (lf 3506485) (lf 114356189265968) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 909834883848290372) (lf 1006706695)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 61028197556295) (lf 107758515421232) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320661) (lf 801717706465624076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 7895990169053459496976) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 136351656640566) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 990899676537126980) (lf 5704818709) (lf 5704818709)) (node (lf 114852675792886373586534460) (lf 882786897804951572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 1116988373152940056) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 122604941836296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 76969035268104) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 846770195413827626) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 105563585773596) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 105012756545548) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 891813885987192840) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408193) (lf 7231970451485188653106) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677860873) (lf 11677319203) (lf 990902975675990090) (lf 1677860873)) (node (lf 91277957943850287122137102) (lf 117659421818926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 134153237332016) (lf 7583965263) (lf 7583965263)) (node (lf 16712130803) (lf 936825695286984716) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429028706310520840) (lf 100065222246416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653869361651925158) (lf 9298239979323086733370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 108864469794886) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056879) (lf 81371109064724) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1135007169977434136) (lf 10537361547) (lf 10537361547)) (node (lf 12953559227) (lf 108864469516296) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 891794094777597960) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 990889780730806320) (lf 3490073) (lf 3490073))) (node (node (lf 4362346521) (lf 6715398561528040243240) (lf 4362346521) (lf 4362346521)) (node (lf 4765294601) (lf 882786897200971796) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 891820483057057800) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 846777892263657528) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 819734300642705424) (lf 1098999263142936668) (lf 13624369291)) (node (lf 62125695639569) (lf 12214255668) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438020455122562727954) (lf 1004411580903374904) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200477940) (lf 846758097833033748) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 9298239982621621616704) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 945870277333106768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 801732000116785190) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 16643981336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 7248535560) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 1098969576328445960) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 103361072824368) (lf 3424553) (lf 3424553))) (node (node (lf 88859811120682653817520134) (lf 8855256902879259574312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860169) (lf 1004403883113906214) (lf 860169) (lf 860169)) (node (lf 17181843694) (lf 114356457701384) (lf 17181843694) (lf 17181843694)) (node (lf 3318163) (lf 990893080339775544) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 7453367414664683094076) (lf 548869)) (node (lf 100616656707719) (lf 102265856147496) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328513094792527882) (lf 1004423674323501094) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 120953259130888) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559941) (lf 1116971880478343184) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439284441139) (lf 1080966172666970164) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361361107) (lf 882810542942093372) (lf 133605361361107) (lf 133605361361107)) (node (lf 140754200461496) (lf 81370840170516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 131955220676686) (lf 35737953443865) (lf 35737953443865)) (node (lf 712729) (lf 114362027933776) (lf 712729) (lf 712729)) (node (lf 9445859000902036996286) (lf 7305793449980110340134) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 6420223628153316507676) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221944865) (lf 860268902083624972) (lf 35738221944865) (lf 35738221944865)) (node (lf 2007269) (lf 891806189405683720) (lf 2007269) (lf 2007269)) (node (lf 3309867) (lf 936856480001851440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 945859283089244220) (lf 4630585349)) (node (lf 57727649128457) (lf 9150666016837537234984) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027366541) (lf 1004417077522071594) (lf 14027366541) (lf 14027366541)) (node (lf 68727329415221) (lf 765688909446594572) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246853) (lf 7084306408210998558736) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 16643981364) (lf 64325524299827) (lf 64325524299827)) (node (lf 5704933397) (lf 1099000917242314812) (lf 5704933397) (lf 5704933397)) (node (lf 16846119099) (lf 9002839851673342902292) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 819747494782369816) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 122610311331932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 846770192460939306) (lf 3195139) (lf 3195139))) (node (node (lf 778273) (lf 954848888547082268) (lf 778273) (lf 778273)) (node (lf 680003) (lf 1004411577950584844) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 134148203610120) (lf 8121032745) (lf 8121032745)) (node (lf 3522871) (lf 1098993765584617520) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 990899677141106756) (lf 2617434119)) (node (lf 129205167055019) (lf 8855274920576303972398) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300615) (lf 114362027737136) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461525) (lf 828739304229896204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 9297942718657935556624) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508503) (lf 105565599039546) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 107759388057668) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719037) (lf 7748569341049868779540) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 116553870114840) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 4228251656) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 936825693675814920) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 891806191687614506) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 8855392004271011168284) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 122604942622732) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868458) (lf 101162049536008) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3547567) (lf 7748515314347014651954) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 1135023662652096547) (lf 990906274210873424) (lf 1812045835)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448465) (lf 882810542271004722) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 76973062553612) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817677) (lf 102264245534736) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953558581) (lf 9150539929242110165056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 1004417079669555274) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 909407) (lf 765703203097755686) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 954868679756480536) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 114362027737096) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 1098959680723648520) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 936849882931986480) (lf 3522845) (lf 3522845))) (node (node (lf 105563922071696) (lf 9297942731852075089960) (lf 105563922071696) (lf 105563922071696)) (node (lf 581641) (lf 936830092729516052) (lf 581641) (lf 581641)) (node (lf 8855513644349823500462) (lf 1098986069003108360) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539279) (lf 9002893914660080746552) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 882808888305942588) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 9150449844055423057960) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 1099000915765919782) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 134148204101640) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930122) (lf 6715317483540607893520) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133603213631667) (lf 1080969471201902644) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 1004413780195098684) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 6936777493816350752788) (lf 8389615707) (lf 8389615707))) (node (node (lf 29138736029715) (lf 138548129792016) (lf 29138736029715) (lf 29138736029715)) (node (lf 94300641436780481642561560) (lf 8855401042256591503444) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120868889) (lf 114356457824336) (lf 8120868889) (lf 8120868889)) (node (lf 8658067521) (lf 909818391442309158) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 7822176177757792567324) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 860280996711710732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 93465736462344) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 107759387836464) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 103361341620284) (lf 10000375941)) (node (lf 12349415590) (lf 837765192095268910) (lf 12349415590) (lf 12349415590)) (node (lf 990906280788394124) (lf 122606955888682) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 68727329169461) (lf 846753699786522636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973575) (lf 9150341744470226436112) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 909834889686761540) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732019261) (lf 846758100785922068) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 954848892909928580) (lf 1116985074618007576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 136355548954736) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 134153237332072) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 93465468076074) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 8855256896282189807644) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 936825694683004940) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 891810587452260360) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 7248609328) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 1098986069003403332) (lf 11208417415)) (node (lf 1400973) (lf 9150449847353957941294) (lf 1400973) (lf 1400973)) (node (lf 131405532717255) (lf 120959097602096) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980628) (lf 846753702739410956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9346855575561) (lf 927820693310439440) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 9298113878533520130106) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1099000917779185732) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609606975676) (lf 9002947938064399990804) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84626873552489231146975240) (lf 136347495333912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311925) (lf 122607492284424) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 747678904554258440) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 936842188229836842) (lf 3522833) (lf 3522833))) (node (node (lf 1826959) (lf 131951865233436) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 105013292957716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 891816085010481160) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 945853785262669874) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033517067) (lf 1135026961187029027) (lf 1098992666073170000) (lf 5033517067)) (node (lf 26941189333009) (lf 9298239972726016966702) (lf 26941189333009) (lf 26941189333009)) (node (lf 50033618231379) (lf 936853737799548978) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 747678909252026388) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155233932) (lf 8043645186436697161744) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558569) (lf 119859653066816) (lf 35737953558569) (lf 35737953558569)) (node (lf 47834326425623) (lf 111063493050442) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105583) (lf 882796790993518630) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 1135012667535654936) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 120952655151112) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 846767993437601800) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1098979471933243440) (lf 3522847) (lf 3522847))) (node (node (lf 1384581) (lf 954855485616848936) (lf 1384581) (lf 1384581)) (node (lf 5436383241) (lf 990873288258060308) (lf 5436383241) (lf 5436383241)) (node (lf 62129722499121) (lf 108858899480584) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342675) (lf 909828287046959160) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 909830485801779260) (lf 1138823)) (node (lf 1035927981128999046) (lf 8855392010868080934952) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058124478159274122) (lf 882810541734133802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 8117234002149041668108) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 85771570872336) (lf 10537246859) (lf 10537246859)) (node (lf 133053390700723) (lf 963886874261880884) (lf 133053390700723) (lf 133053390700723)) (node (lf 8043744303020015894674) (lf 945860937725395004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599027) (lf 6936804515414115024916) (lf 16980599027) (lf 16980599027))) (node (node (lf 29138736029701) (lf 756690501989793816) (lf 29138736029701) (lf 29138736029701)) (node (lf 136902151184553) (lf 136353669906516) (lf 136902151184553) (lf 136902151184553)) (node (lf 67626072694859) (lf 990907373118521426) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050873) (lf 936839989206581286) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 9297915703657241051164) (lf 121508719730837) (lf 121508719730837)) (node (lf 141300197728441) (lf 1004400582834143244) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 107756703318024) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 111057654333488) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 891820485338775620) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 1080959575597154350) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960239304844) (lf 105015977410608) (lf 120960239304844) (lf 120960239304844)) (node (lf 112434676543674628493180980) (lf 76972793659404) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 6862972500923845558288) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 116560447045686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852499029) (lf 945863686705791044) (lf 7852499029) (lf 7852499029)) (node (lf 68726792364093) (lf 7674728321559367811092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 864786790262095896) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 122604942254092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846287667228) (lf 134155384815724) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3211529) (lf 8117396148228301717546) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 9150422815860589019164) (lf 1319063) (lf 1319063)) (node (lf 15369674949) (lf 990868890211549196) (lf 15369674949) (lf 15369674949)) (node (lf 16846250187) (lf 1098976173398310920) (lf 16846250187) (lf 16846250187)) (node (lf 3326269) (lf 7231952437086679138354) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13745036271623) (lf 85764256006168) (lf 108858899759174) (lf 13745036271623)) (node (lf 26941189349415) (lf 116559910174766) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 14966128688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896951) (lf 891789699013197836) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361882121) (lf 1134986279256490000) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 136351925076026) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 936857580520210502) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153060609204125884) (lf 990873288862040084) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3959644179) (lf 12214255640) (lf 3959644179) (lf 3959644179)) (node (lf 11658900736126696767516) (lf 107764957872136) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1827023) (lf 828743699054886920) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 828760191729549360) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 9298239962830412316700) (lf 2214830097) (lf 2214830097)) (node (lf 5436399685) (lf 860290892853379092) (lf 5436399685) (lf 5436399685)) (node (lf 16175194343) (lf 990895278289027080) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 7674692312553558081592) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476787339) (lf 756683904919994384) (lf 115455969525842) (lf 11476787339)) (node (lf 62125695688721) (lf 954863182198259764) (lf 62125695688721) (lf 62125695688721)) (node (lf 50033618214931) (lf 122607492759602) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121032761) (lf 765693307761541140) (lf 8121032761) (lf 8121032761))) (node (node (lf 3422724115) (lf 9298023783451228373008) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 136352327729216) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 122609103372362) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 91266444820518) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521685) (lf 14362001432) (lf 51129505521685) (lf 51129505521685)) (node (lf 516151) (lf 14966128648) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 990883183660941320) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 936852081955274800) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 860241) (lf 122605479460884) (lf 860241) (lf 860241)) (node (lf 111225898279995991730552880) (lf 945870276460675080) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244381) (lf 9002947957855609290808) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 873778601320824964) (lf 3408241) (lf 936852083566051388) (lf 873778601320824964)) (node (lf 57727649128487) (lf 119858042454056) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832722117) (lf 909820589593149482) (lf 14832722117) (lf 14832722117)) (node (lf 16846315699) (lf 747674507178983436) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 6420223621556246741008) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286643) (lf 14362001460) (lf 33538930286643) (lf 33538930286643)) (node (lf 1744981) (lf 105015977771068) (lf 1744981) (lf 1744981)) (node (lf 16846315739) (lf 7748461254658811691028) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840614172431630340) (lf 1080949679992307736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136352328261800) (lf 119861129461846) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956933029675210) (lf 1099000918718709842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 990883184735125542) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939724) (lf 8855220867485170778140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 882810539720867852) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032807) (lf 115454224236552) (lf 8121032807) (lf 8121032807)) (node (lf 3359031) (lf 114356457701424) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 936856481612562500) (lf 1543577607)) (node (lf 12550758539) (lf 8855256906177794457646) (lf 12550758539) (lf 12550758539)) (node (lf 43435743043599) (lf 122608700391472) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576213) (lf 6936804511016068513804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 8043564121643404345360) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796951) (lf 138550679928886) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852433429) (lf 107764958167108) (lf 7852433429) (lf 7852433429)) (node (lf 139105067245789) (lf 882786898073387028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 1135002771930857496) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 81370235961352) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 828739301008310280) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 846770195682263082) (lf 3195149) (lf 3195149))) (node (node (lf 1269911) (lf 8855301932278463594524) (lf 1269911) (lf 1269911)) (node (lf 5839118407) (lf 76972794044428) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930667) (lf 909828284765110280) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 7674692309255023198258) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751602697) (lf 11677491246) (lf 111057923014730) (lf 2751602697)) (node (lf 96218744414351) (lf 8855401021365870575662) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 134148203995184) (lf 5436465169) (lf 5436465169)) (node (lf 16712130791) (lf 936825695555420172) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072140) (lf 8855256889685120040976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 9298276008120105762874) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 122608834904134) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056863) (lf 1098959680724336660) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 864793387331960856) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 122608834625544) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 936830091722391560) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 97863514603568) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 6862972514117985091624) (lf 4362346513) (lf 4362346513)) (node (lf 663623) (lf 1004410478975811604) (lf 663623) (lf 663623)) (node (lf 16040943791) (lf 936856480001851400) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 9002857885863061717048) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624500363) (lf 864770297587499024) (lf 1098999263142969436) (lf 13624500363)) (node (lf 62126769446929) (lf 1080963973643681844) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438020456222074355730) (lf 1004423675531460664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284664) (lf 882786895388868628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 8855391997673941401616) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 116562057658446) (lf 66524816023605) (lf 66524816023605)) (node (lf 712789) (lf 1004418179583852624) (lf 712789) (lf 712789)) (node (lf 2023647) (lf 828753597881057318) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 16912449560) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 14966161416) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 93461709930504) (lf 7852630117) (lf 7852630117)) (node (lf 3506473) (lf 103361341259824) (lf 3506473) (lf 3506473))) (node (node (lf 88859811120685952352403462) (lf 9150404808059149271080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530699875680264) (lf 1004406082137194534) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 16175186128) (lf 1098992666072973320) (lf 16175186128) (lf 16175186128)) (node (lf 3514795) (lf 9003002001051137835064) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p29171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b2098c5530261453e1be914ea24f0ebc8ab51058b62449a87bc6212209433e1d090cea1e70dd487950a98aa643da2e5c3810b9515062a090a884cb0e04132426b870209aa22cc55708b1147e2a9851e882f0eb420b44538aae114a22bc55708ad0b761bf82dc85c30dfc17042e386fe0b8a24ac3af09290cf61be833c866f0df419b433586fa0cd224ec3af0939125e1d7849687a70eac1e944fd8aaa13f227dc55509f513e62aa84f885bf0dfc16f43d587560f521e8c3ab07a10f361d583cc879f0eac1e7449b875e126a27ac55509e913de2aa84f687370dec1cd439986f60e62293c5530a4d148e2a985228a43154c29045258aa614928bbc3ab22ed45561d79154a31f161c884436d83c60db2865c5552195434e1bf90d2a31b210441f86b88eb720dc3ad518b820604ba8c4c56f0c911df641b877c8f4720dc3d151878bb617f28c2c2390669460e0af8198a3030844109917f8022159c0fa517d8f9e20c28bdc1e3073945e63aa8830a2ef014c2cc83d4a2eb0314060801ea2e73a147bd81791c69424e0b39092a2e3129425f84bb1d7112661d78498a2df12cc82147678f8e1d9a8b6c69d066d1406287850112ed45ae2eb85d50ae90bce8b5916d12520bcc493516d86160be44fb516b861a0bdc184895295e32bc457251699bb2352c0bc8d6295e32bb42378af0a2cb45948b3d16702fa05fc69c51679ac205e46a451659ab235040bd8dd6a2c73b042539044a2c33b6c82584b120e9456637686f50d991266310849895672acc8ac515f9f223a2c2588fa68933042424c515d875a16ec2ba433986fa0ce28adc5af00d2159411a88090f131ee43c44ab395660c1c17889fe9567283c17a8ab2a2b3256c49782ef12d9421e843846f1645455e081849aa2ab154c2aa8494a2a7165c2c98706a2a308e419b4a4f84ee293a8a7c69d067145362d781eb0e6d452e1d784988e771ff439d51498162097219dc37d0675451e1be869d067545160af819ea2871c2c31586b884d30e04134513786f6078c1cc48ada26e44f2119c1eb00d208ca44fc89f114e09d4456514184ca44fe2f185df0ae944f60f58069046d44ee0a681491c2544e611682df0431112620b8449086d44de85d873c9ce739cc6c980d71c5939ce06c80db1a7d2a4673d81491b252a066c081491ce5253e851894f152229d41858a8095230bc417c8a90929f428c4a7894105e6251289ac035024d44ce37a86eb0d0944c6113821d1c4144be6bd8da5043e382a896c37d0c26185c19e50b7874a16c485b9126a25700ac891512986fa184c30b8336a24f07ac0378236a24b192c30a84dea24716041da47818b0216bc1d081eb00d200ac11b878107691f3e3fe87cea243162401c81f4a23f161c32447558ffa1d523abc7b90ead44762b6856f0d5142962cc90a4a237046c0c151198e361b4a88bc5d106f209dc058825a86db0db488ac71b0739444e387838ea22307941ce510f9c6209447b8480b8afe202a886c3ab0aae15541ea510b829212fc08f479580de08d2079c8390f2903b607981b901d9442601a81f4a20f02fc075510582121272166c3770599440e1d5804d01920f52880c01f21560a4416f478b90961e2a3b0c8410ec143fe34c86970ae943f62d985e6873f0dec38f8313073d43ee1bd839ea1f306ac06f44558aae032422a50f78d3e121c29150f586d61b3a879c69502b20ca2878c55306fa1a9c38350ef83ea00e401a84e6a1db18840848298a1d702f4872c1e501d1068e30885750cbe19320d0c1a1036a068a39bc56521ca1722343c83b0e6d1a0e34386ed0d0543a635885c8a1cf1594872c80f10722002871c5ed0b89438635884c50c6d437e2f590dd8b5a171286dc5af0b894366359855aa1af172486ac7cb102720d440950d18d6618da3c0d0d10f011cb6396882f0c6d434e336814305bd1f5e3eb90d190721f22867c583005a131c1da50cd896603e409050cb8cda050c27c475390361d4a864c7d710721cf2863c17b0125180623285d90c0143160dc81b704d21bf417045cb8bb609a2098c69b0a4504ae098801502550b5616a85c7809e085a2adc5cb0ab6171a302d0bf024d17fe2ff86ef0c09430e2d685c8a183053433a8886a17f03fc07e81d088ab179422a42678702099a36bc5570bca116236ac6d50dd61b5a3bcc55708a91cd639a8778a16342c43c050bd90721f5a000c0050002163c0fd50bb90721e02405c6b30b911ea639a87a88fdb1cb43f647298e52202a85cc7d9106a1faa85bc4070e631cc43c350b58b9242ce3eb90b19072203a3eec4271eed1dce41d877284c70e0413147318e621f72857c77310761e0a3b8c8390ee10eee1d483ba8f0b20d43c2474b904a1d2a856c13d0282007a855c13f0276007a1cec37b073942a634d81610a45429e058827301c14296029821687230dcc1c8465182020a62325c6510ad6192a851d0a3214a0c141768952a14b428c55982eb12d9428e17f82e705fa256a850c5f10bde400284fc101213b185c14c509b836e06fc0cf5099837207040cf5097859e0c6a84ac56f051e0862849c6f30dd608fc19d50918de61bac0af8338916f09d413f88b6a11f423c2f785eb1ef9423e7bf85f1205d4236025804f03a1422e13a827f1189422637886eb02d6148a843cb290a022c7a842c02f025d420e25184b51da1) (ReplayFast.packedGroup 6 0x49ae2c381f4a4d30df41bf8297052a15ac933c01503e949961a787e481bf1c540ef827f01bd498e2b783d1092213f2930c71d0bf946f630f91bca3eb007c8ba91f4a4bf18fc323913ea4bb099c134823d040a15d292dc5d108c609dc2fb52598dda1bf42fe5257814607840cf525582d61a9c29152538e2e190c3405251817202ec00f524fa2720e4a926c15324971a44194524986ca451a923c66b05c549161b4839ca487079491fc317247d49063d187aea47f1c7c87d523d8a5e14b458c523ba47225f42828976a473141c2888b22a46f16845155235828613f2919c1dd069e1c3c17e838ea463057c19d415b8a8a029c0ad801ea45f1174584522d965e24342308b08a40b17940648456a2c7030c8b1413982724812915c18f217d48a619592278f5a1ef2912c15f229d488e30b864ca443077c88b87150f161eec1c9521f82aa14b488d418583ae1d343b28184a43b105c21a50898272196c0d987a505991da6062820d04d11d8e375908881a7120427c40d182a60dd40eb80d30302034406a87690eb6053a069c7630ebe1d6c39980d3029d485e90b81650529486e02081fca40f17949035217a1da485c14b5219822607540c151fda3fa060a90bc61f0a45485605583632289056e0ad81230335484e0d58328a4230a1c879520f850e0ca23d3c1390f4d48360808294a417050c27d47a78a9e0dd432d8287059a1e9c4245209a2ea09a220ac41509021bd429143ad875e0eb42905207819209a2902c65b05991056240852109f2105485652038032049a900c24d220147fe18890fb23df1bb437791eea2b714e48ad51fd8eca1ec23c6c7ad0f1947ee3cd82b8a3f3085417051f78d2a1ae28fac23b04cd47ce1ba87ab0e660ca4099828505bd468e100826504c61bf48d151f18836149a8f7c20104d2468e0e382e0a11305ac8d19088a3db120486551eb8b32014c1e951a986ba46a28f4c2392203032488051e7811a47963a387d0a3c71cbc3c34151822205428f0c7d90e55441e0519106a3bf1a94120833aa37f0df48df51dd89b60eea8edc101025947662b485710c99473611f91cca3af1d943e151d5825e058c080914ea35346a411c839d036a06e48d351d38dee1d9a8e8c1b90739473e26b812aa39b0a3400f51a582a646928e5c15b02ba007a8d2c34b234947260f29114a1d3169402f90e8a38f1bb437a86d2a38b17248e1c747103147063328706a37f1a8419c91bd8c361c1a8ddc721073946e62e9825aa36f078c8a251b587e23dc28d9d191086946c62dc824aa35f1a9419d51ad8902148c37a84f8a3570d443878390a35308e437586ef067607043b351a78ece1bdc19d51a58d220caa8d1d0ed067146862c283ba8c071c84301519f80ba03828c2c1612309029e0538125033546763c58748a33742ac1705199816e11128cbc6a70a4d05460a88182a32b027c04a801ea32702cc22283e90bed037e1c8913901bd43e6350816305260cf2423c0bd0ecf08e413346958ece211a0acc1590d2a0caa0c2d0f9030914760aa852f0d1e14728c2c40d0a49458e2088080a2b710348a8c16b0d4e149236ec115030517e605280ee8beb17e436e85f4a29307648a0c715072144e63a687c2a24702f4133511382f63a1a885c8230bed1d3e3a780e0a203179413350e981c21d3c2fb50e18fda1f32863c68f0a3543163c4876e8f033db47928f630f0238b285bc72f0ed9209e0d988068e9f1d3c41350a7895e39fa843c5db04c92ace08486210535214e0f5915a88930eb42244851a2720852427c37f22012136280908690970e048a04841a2e2458a41fc025221520ee01490c6907315fc87048378afe43a241ac37d2309209603790b68fff0de48a447fd87024542179c2f315651f961b991128f8f0e8489147958b621e52205c1bb21890e4e1b9839284b70de412d423783d608da11ac1eb0469101e1d2840a86ef077c85341fd83d207f20fcc1e903f107ee0f481fa83ff07a40ff425d86f20972193c3a5080d0b2e1bb82ca85170dd419341ed83da0a2a1c7c373071d0e361b9838c87170dcc1c543b587420ed21e1c3a3078511e61d3847888ff0e9c23f447b874e11ea28ec54d0a39110e2a884428ed71f1c3b547c58f8e1f123d9c7c70f651e9e3e387a68f231f1c3c8474f8f8e1d3a0d9c7ff03651d963ff87648fab1ffc3f2474d8ffe1d323dcc7ff0fa91d763ff875c801f1ee400747b78f721eda3a3c7b90e8d1cbe3fe872e8ff71ff43fd47458ffa1d12411c82510451f8e41287e28f3720dc3cd482f908220fa3f9c8410fe51eb642087ac8f3321043cc480590962012399c84b0e651fc642587f08fc3212c3f047ab90961eaa3cfc84b0f3d206e40d882e8ff3206c3fc47f7906a1fda3ecc8350fb11d0641a87408f2720ec3c9480190722002392c8390e491fa641c87e88dd3213c374484990a61ba2404c84d0dd1201e42886e8900b21243744565900a1592401c8030ac9200640085648edf20242b2476d900e15920d9c76d03651dae3b781b28ed31dac0d947338ed206ca007c733001d1cbe397800e8e571cac00747278e4e003a392c725001d464620b916d888e10da192c37506490ca61ba832886570dd4195451b8a9a146a220c551088111162a88444880b0e942024409874a1022201c3a5080511f61d3847ca10712f4841515786fa)) (q (ReplayFast.packedGroup 6 0x338463a52998df21bc41b786d2a51f06f40e29277833609440ce51b98aaa25da05bc0b7237148d637c86f10c4a1b328aac0e908d51d0666e8d188e731d0439c50b5a16a0e4a885c7410e55434638a838ca16b442c3e04d338aaa34be282851112ed34362aa85530c0e18245da8d0782061272677c509153d125e2aa8553092d3386080913499bb18548aa44978206125a66ac3af21ed33465d39177171932a61fa8b3c993f1a9c0b5833a992f16b45d4c581175131be1a082a921e5318e38e868498974a6c4864c4790121eb41944c438ac611f2306c60d0c1e0ca2620c5e501920b3c1344c29a4ee170a611c06b01192d7603585ad064d1d561588b5d02f220c43aa90cc983b0b3c10b4bf38d3a1b3a5ebc58f24351c9e3b98726979f0b3c14c4bcd8b5a42da5e1c66d24692ef603585ad216a0c9a5c3c51113a11cce39987ba970303ec307847c83db00340f64b7b8b5e17225a9c81b10291ed60f680f30f692d4609087530f9a0ed259cc51508f91f3e3e788170b912a4e5b38a9316a22e041fa8d2e95270df41bf8295052e15c41c0801b04962dec5b38b4d08761bec38286f315262e1c5e682510d9e2f5c5e78bf30bfa1acc12b85ed14dd2a4e1be837f052a0a5c2b883810036092c07a8b7b16ce2f0c947843b0df61bcc5498b9f182e09443678c8716a630ea549c43b0df61bcc1c08b3904a21b3c5498c4b192e30a45a9c25705621acc51c4a938df61bcc3678a9316a60fd464f4a93898e00b41be837b05621acc5ae8a89152620c41a192a296f733145bd83f51a552ce659c83f517792f0e5e185830afe33125e1c37d06fe2d442c092811a652ea61da8ba5a1aa17123e7c7cf219d2d9e1be837f25012d862d785c9069644125aec4b30c1243425a8c285255d2d361be837f24192d0e2d7883691f701ac28a840891e7024429790c2913f01ac193443b91e610ec44f8bbd00462dca44fc8f308762d0c94c889f00462e9244fcb4325320f945ae443b91e62d0c94c843b004e4ada21dcb51113e07340dd8cbf084e03c421d8c54913f2d445a192990e0a073437981bb16c232a45ae84270bf62d340788c4111f6227a5b0cb4325324b0c1f483e1084e2d9a5a6c1cd037603c462388fb169a093c6114b5191e62d445b04b8f971e009c0118b9e971f2d5c0158b3896c32f0c0118b7a96a32d0c94c8b51084e343469583e119c12d465a8802716f52d465c78b4291e72d0c9678c6f16a22d8462c88f3171f4b1465f48f396861c140e686f30376109c2fd8d0d01e234ac5bd85f101b623ca5b0cb4325322d8494e8c5496c32d4463792cf16864a640e681bb11f603c421392c3197d23ee47d843b997e10ec2108cee91f72d0c38286f30bfa4a642f688f3258a109c1f28cd501b62d7221dc70516864a640e6840108b21bcc2fe8cbf19ba2dcc2138d070bde10ec06d88fa96a331bc9678b4325322d4466e83e716e52d4638286f30bfa07340dd80e9183a2d442d785ad171e2d8460892a918852d862f68b60971f2e3c9548ba896c32d0c47980d501b22d5c5b3841916c123ce116837f06f623cc46f92b3258e23541738c62983b2d0c94c8ce107d22dea5a8cb510af22d0c94c83e521c631025a8cb432532205c3a28ba516a24a741f28b4325322d7460e80d5255202340358cd096a3204439488170e8a203c85d8b43253201a411a808d16a24a7662083e916912d462bc822d04360dfc1bd85ed04e6035455892ab16a216a41768a8e9923324440b4d01a386430a5d2cb3907d22e92648c7452559227e06d889e98df2d0c1c0837f23012d365a1929d25321c1437980a504a217f46378b5d16ae2d345a9842708420c8c5b38b6108762092637cc9118ce30cc213889f01b631ba648c37d192230ec6628c87044e17b41918a0899231bec1be86f3084e10ac36992d325ae036c6868c911a0217b496a52d78de61bec369837d188e316461b8c4f0bd64b5619186b715b94b4e1be889f188e316461b85eb25a5227e1c0837b044e227a969c32311d14b3e5a19299259e4ada968c27704fe24da967cb4325320fd41ee8cdca59b1ac486152cb80d201ac60b92a9195d4b262d890c522094b1e1be837f11aa23a414388dea58b4a64961cca907d22d5a094c19702514b0613f8277149149b693689e8a57f19cc55352bd8d0a192295dc5710c91022606a87250e7a022295cc6150206134c8a552b796e60f6c5ae52b580220064096529d86fa0dfc1c082110426006494e52b386fa0dfc1c08297052a15bc958c01904314abe1be837f19964a0463352ad80d20232955d2990b1a2d72954c37d07024a9e2dd807f04954a962d78800a5471d5409052a18b620c9a94fc22d22114a762b7829c907f03dc154863522f220fa31ac57b055218d294dc509120518d63058634a5330dfc1c092978b32014c10c529580de16c4204529380d6024231ac671097e18d2948c19908560672947c37d06fe4a36084862105394a2e01c92898b120eea943c03907754a165478273146d4a0e2bc90e2a503185c14b527fa386024293ec069012149ee0ca812aa27b006c0964c098b5e44f25a1cb4307fa30228eec03723b942160ca9084934726944d18345135949e62e292778abe16a293ac4d324e7040c09651dd8b0a4772938c037077549be30a9126a4db49b417782f5128949b649282f113d9) (ReplayFast.packedGroup 6 0x154c48444739992135c94443c1909a2d045ef801d0e061bc437f83c108e6189462d85fd1a3a19f433884a507e2332426b8425163617c468844738e061bc42fe884d16820f045ef801d18b6347469b84d908e617c4688842519920fd45bf447398b6020c0e78555037a154c5bf80e917c90f065a0884d003a1c0c37885fd10e60f0424f84d709b233ec6308ccf0bda325a1e0cbdf180a11cc1e085eb0bda312421283f1187d11ce2d685790aae313487188170e8a308c06680d908d633fa1e0c5ad00d615e43788555037a154c1e08c6117d20e7461c8af10b8a203c40b90bd0e8a1024048834d153611bc55043c18b5a01ac1d285790aaa154c8718ba5101e205c40990bd0e8a2d742048c230122036406a816f0a921aac23983b510ca2c3c23a847707821cdc395858b180200ec886842519b111ce2bc855508de11cc238886b0e561cdc01d858b0b1a44345af4c0597be020c0e78555037a154c6758c450bda03a45b28be581aa2422439c7030de217f400e8579109a2d045ef887317ca33ac6028c45074e18242f68ce7084a32cc25783b510ca1f243e58801102616bc2ad8c210d6609346474ce7988a020c0e78555037a154c67380ef01b224225f2cbdf17ca33ce01b928897cb16b403583a50e061bc42fe801d0af215545fb8cbb180230fc30485ed21c6203c85e880108122194237886a974b16b403585530fa21f2c3a38cf290e700744268b4109ae21cc2d68be490e721345a084d7093e00742bc8bdf10e633ac6228cb3074e17b45d2912a90e71bfc31286f1109a2d0433e84d70e0617f400e8bdf074a0fc42bc8cbb180230fc304867121c617b44078873100133ce40980910b9205bc355854899bf163c020822103f5334e30486b32299242647f890908de2412661cce322ee30325f4c1970aa6136421e4bdf899a125a5a0c84d003a2d045f483f517bd2fa62128be8909b2134650c01d07fa2d025f4cbe907f62d02426c84d11e6330c6698cdf003a1bc437f867d0e82328428a83fd16d9337e479884d1986334c3a0801d0ce215542a98d1f0a2a141458f4c858ce219dc6424cd3803a0ff45b24c058aaa155c2c7858d180a45dc66943c188ee0f043924c018aaa155c2c7858d180245dc6564cc391e6213400e86f10aaa1bfc2ab867d17ee32cc66786711942145465d83e516e232b42b783cc9943154c5944c5787ca32b25fbc3f100392dc62aa85531a0d23ce00e83fd16e1213642688f297cb32cc1fa8b6491e7020c21a8585250d21364268bf117ca23cc5fd4b818a2a2e02479c06b093e00742bc85ad17ee2fb42678bdf00560ed43e487d10f9642f43a3881311e610225fbc5ad003a23ec85e880f0b5a15e48718bd0909b136c4264bc18c2e2dde080829a91e701ac479484d810610d2075d27d23ca1f1a00ed2ab109a03ac00e84db16ee2fda426c0eb24ee330c2c2884d003a2dde0a48b76963b18248bc90cc81d703ac93b8cc31a621be43788555178210ac58e4bc18a0e007258ecd231a5a1b343588b2481d72c74679927719861bc437f867d08322ddc5e0801d039e15540de8d0b01d6035c6254b1d96ee49dc6618c571942348c00e8b1d029214545fb87411a31328693b8ca098af2ddc5e092771986315c00e81cf037a342c07580d7256e46e469188fd09ae337a8dcc5152372346295bc553120d46e600e874119bf05245fb4c579a62315c25f8bf698eb1cac3ec8b5c98af34c43a084a51a312c7600e86f10dfe154c33e8b290aaa154c2848b1e94cb1f5c3e34a5b8b5a1454201472d8e5a1f32426d27117ed1d06268849689df09d453244ed95d22c7413a8a5a89d7154c2ab843f80fe16ec20b443d8d9615221d4c6170535064e27784ed087e10f4413401d803a0ea43a091b9003a064c23789728753007437886ff18ae19f45fb884d092e346200ec01d237215542ab92ab0752135c26a84c90856107c5fb8d31032634645e08d2d19e631d41d3847709d600a403585ad0afe337c8bb83cd079e302c2c5803b03d242da63ac5550aa611d43058d1921ee31d2955ccc324ef0fcc5bb4ca1884a330a426c5550aa621344b94c579a6212fc4b941938aa625e200ecc571a46154c00e8c81037a071493b8d231942154c00e8c8103264adc8dc89790a5625cc26984db1a3210d427592aa9943348c65086b71a594ade6918d3118ae1ac46964c57a56e348c2a9801d19021c0c0e786f118ae17f44c1824d06d2099c4b78275127d4ade691801d0aa63204959c1bd038a02ac0cf52a981aa21d200ec01d17ee48d469181bd038a09445e0819b25514abe2aa855319a94aae66f92a38aaa154c2ab9299879a0f3c2b68017082d007691a801d25324a6e09586f903961bc437f91350d9a04042c3864306d64a7c947c2e3063548d637c86f10da5047e08f9179a2f218da00ec01d251e48d4698528f8de21bfc00e867f1a6225fc4a5862b12f9007600e894a990324744bc852f12fd007669192a3003a072c37886ff0b0e4a3c64082df0c2e4af2640c01d19021bc437f909f18ea0a7c65083690d0a253a00ecc810de206f437f929b123a32841288bc102f62fdc89a80350d0a006c00e8019223e213c851d0fb21454a8e691929919024a6c650825117824a8c5fb92a982f62472951c1cb0de21bfc89a868502020dac94ec2df129d4a6e155829f17ee))) (q (q (ReplayFast.packedGroup 6 0x498a47cc8f908be118c58348f991f211744854bdf8b66105a5e8c5450a7e126a5e3c59107a12ee638286fd0aaa050427d8bad809a07425d3c20705c12e9658c850d12fd2e5e0f080bb03a12e4626084c71dad0f5e5d283d7172e0fa45c843d7974a0f5c6ef83e11bc52e965d38b97174a2e425d3c3d71bb92e965cb83fb20652e465c8903e972f0fbc5cb4b998b1e07ea5cbc3f507ba414a5c8c3fb07c640da1ebc3d71bf60f6c6f443d787da0f5c6f64b8d87ea0f747854b8ba37a0a6a5b8c557017e07424d2c1d903be077443a49678fee1faa48dc91b134a2a2c0898966934b046c08a89449237246c4d2811913752d161a0834313512d064be850316452ce62e780b30f861f043a687d51046464c0704b3786d64722596c5dd0ae92c7637786f70d992c6e38b867c8bf3119c05f81e50bf12c3e0f0910695e733ec2758c3095e303e459c4ab98c2a1272550c27d01c129ee30b864894f3264408989f094ab161c52a4a638b0e00c452ac22d03e921ce28a8c4311f521be29789ca90db0f942fd486b8ad607d2433c49f25151d0615887408b870abc95f454b80320a6228cc58f0b1a14642e18c010b16152c39b8c028e8305f435a8b1c8e6f08b489045c38b1a163c1fa85c28bf70ff42e1451983f216342c7851902961bfc37886850cee25f22e1c5550aae2d7c8bb8b448a9715542ab83cc8a3315542ab8c7d22ee2ff228bc5550aae334223bc1eb04ae1e5223accef12950e26167829683f332840c9c01d032607e41c485790afa10ac664438983f2064c0ca812b03f22f7c00e84d707120fc465d438983f2064c21484d7003a0e2423a8cd907da32b223ac3a70e061bc421485fb0dfe136433e81cf0aaa06f42ab83cd0b16094412780f11a6648b46888d15192a334c613438987ca00720c9c1f9000a00745c585c3032600743a08ba70b1a2f1c2bc838908df065c0954389978e2f2c4398d0d17be2ed41d386f90de215542a986cf229a2e442758bad0b5a1cdc437886d08de219a0c9c741174e11d45e38bdf176a2cdc00e8703039e1bc42aa81bd0a96154c2ab858709b22fa494f8b9d073a2e542fe826901d2094c2f68af108ee13ac1c3838904e62eb452a8a5f14c6146428b81928e832f1c5ef8bb5003a1c0c0e786f10aaa06f42a9855722ee170c3a08bcb17d20e745ca85fd04d203a42f68af108ee09cc52f8a5908de298a3a0c5570aaa45dc5c685c30af22f7c5da83a7006a34344358741105221cc484c6710c6121ce2a986ab0d6615240cb8b9c8e83163c0f48579121111d600e81cb0de21bfc5cc847505c22e343a0867f179619cc2e188729213200423985ad172213ac5d648738e822f2c5ef8bb5006a21ac55c82bd172e04040978aa7032e0ab45ce486b895e4a245d1474197be2ed42aa855309b22fa484f8b9d172e0a7c15e8a7b14f211bc53b45c389ae32a45d144758aae15548bb8ba70e820072239c1eb0af24a920fcc005003a1be43788555038a155c23984750d561b34369918f049a094410d924906de2e445e38b95178216bc2bc85ed172e170c407877125362e640fc8b8d22ee2e9c3a0c3e9167907e62c78257057a07e223ac473000a007438186f9039e1bc40e2847510d62a84128824f0bfa099c19d874110e6161c5e0929f1212303462d8ca5185e31dc555c25706462912484c1c50df20cec0e7870304ce24246298c73193a30b460385ed0646095c5234909839e1c0c13386b718722ffc4848c149543007438181cf0de22ee45e386b10d6e2f2c5ce8587049a4a7c1338b910bfa2e545c6890984ae17b453348c3815604aa439cd371a521adc653486b8de206f4435858721f6230c4398b99190631fc12886b718f5230e37886ff0d0921ce0e586ff0c92185c94e486b8e822f2c69b8d290d6e094465347418e821ac435a8bc704a232923a0cbb91a4e1acc1288c9c89df0a6419e447588e6001400e87030df21bc40de81c50bfa21ac27784751772349c128824f0bda0e7464e833b15fa2b741a08aaa89df1c0c0e786f1037a154c59685ed178e0944127839d04ce13bc579447590d615542a98b310bda17c45e384751a220944127841d194a30bc67b887303d60e941d790f70e822dc463b8cc90c0e0c8c2be92c890d72e5462d8c5304a2093c2bc8c391826230c622841d10d63122461c5af218601bc40790bb217a441420483230a2a30d49578c4c90e733dc28a8d1c90d717ac598447397e22fec0028b8b003a1c0c37c81cf0de206f4128824f014a2f643698bd104ce17f41ce86b70bda2bf45378273122503be2658cdc800b328423980ef00092196358863081df03bc00e83f12546315a077c4eb0106007438181cf0de206f437f858923ba19f40778c3110ca321494f82670bfa318460785ed04ae2e1407480d51185219620c801d0e061bc42fd8d150bd62cba077ccf30106007433886ff23ba1bc433e86f909ae1b3400e87030bfa10640e781bd0aae03bc9168d0518921ac42f68b3488e700742398004909b086c89044758aaa155c2c7858d198511ce95183e519c511c62d790e2878305bc04840078202049a002c84d16820f0400e87030de217f4011802b00422f7c2398b6d10ca15e40158007000600142aa8cb3187e30042d685ed21c6203c85e88010812182423a8471199e1364587486589ae008494444778aaa) (ReplayFast.packedGroup 6 0xbfc4435347954e2334185887a947728ec5585345a5c613f29a1c9bf14a309dc4cd48df95fa09dc52848b591b222d446f4a3b84ee28ea9a0c62b0c5a240299ec36b2231235e46b834f06a2223246bc89d069a235a942c273147d22d613a88b494bf297c4594aeda50a09fc13b8a3094bf235413a88cc949729a413b8b2e920b1bdc37790f491db231c13a8912917b241447688bc920b241413b827315d92416525827f14bd23b6476827512094cee4b4827312714b46534827315ed422e84592d115ea09cc53352d184fe4d0a845d33d1215293e9688a4f15f609cc5364a4fa116293a968d33b122121e69a092d110fe09d443c534384ee29329a0c96b110a09cc49d533f927225ec13b8882a67b230413a88f0a677422c47a4b178a222c5a99cc50914b94cde2a1864ca66b43ec0db82e0a667185488f533184ee29828dcc6f70dfa46e2997c2e519a6253a996c23f01014cae7ee85ed1fb54ca638a838e8e271c4c1c75327937a2b1c1a58af8859704d4165532584ea295a991d2e925fe142497253218b220f5298fd0210bda407a98ec27514d54c6e98d85f10bda37f298dcdfb0bde382a979d2f3151e2b241a389bea63333841b18b76a62f121427c4bb9a5f602945dc5315a62a0fc41fe8dcca62b40341f98dd8a62716d41254bb999c61bf45dc931189f648ea5dccca908d2164422583d1079a2ee40f2930fa5d2144497f52f5a5ea26f2986cc0324754c2e27c923aa61316441e64ce3836e338a983c0bb027e015297bc56725ed4c1600b8011040e42ac02a4fbb854a3eea981cafd137e0d2c56453019fbe3a5c1548fb4a5ff25ec4b482751271213e5d3884ea4430ebc91049b986820d341a789b8a5fb25a40ea89bca5cb4b9452e52fb814a03b297cc2530672092a2b9c1010ae511a60528468a5eb4bd44e752f78ad2179a97ac275133915ce2b99250963b191c58e45738ae60a6251cc99906a228e2979d2f313560d0c54352f3869a0d044da52efa5de09d4978c34d069e2682977c34d069e275a970c7050dee1c0c37792e0a5db0cf41b852eba0aa0f7482352e9965e2bdc13a8a68a5cf2a9413a8a34a5cb2c8413a8aea80e7185c88f407180e601c40e8432f820e0cbc14a52e3809a0f42970d15304314b7e48e92dd8236252a96dc4df09ce185432452d989ba040c0934b178a1a2c5a96bc14323fe0b8a96ac30513d94b4e29c851ea59f0ef427e52c995660b7a34ac68f0a5e055434a52c78f2e0ad295fc16b257d4b1629c9254945b0be451652c3822a27ba95fc53921514af630a922ca48b14ec922521f869a487a675c59119d54ade0ec834d071d4aae2b785710bcd4a9611682e28d2b060c34a9142a54706dc27c529d85be0b7409f8214a537028c076446988d203b2944c7b1065103461a380d0a50f120c27c5277836a0e728a6c531229949be243840d0a3d498e0178126a4bb15140d051fd98a60d2c0a991fca49b2f1c5e14b2d8bc22cb2922c48717f548e617e8aa6a45b13e427a814107a10ebe1d783ab09e947fe1d786210ae9102e18891ff0402102a910d0ad09f5482e30a864c8197032c0e84a1b8c5a18ac50d51b98a4e06fc27e51ab8232263a8c9c119022a26628c2c68f02aa453635c8695030544be3178aa6a25718ac31489ee85171a44145510d8802149a885c7a30599441e5c68f08a1ef442c04850e38f3e1eac16582570515437e0a182e2a1ab437c86a89aaa1bf044c08a8a9aa1ab04644e350cd862619fa850c511165d42260f08b70a0ef04d45ff5039a17e05127ffc6b70d663ffa819c16b02c6126a7fac0f920ed3c2e12b8f169dff050c1704ecd9c1641341ee90569a670f9c82947e583b20d443f247f38fe61ef2698cddb02923ac2697c113029d024e0498edc9a5b45dc88182629a530f440628262993b1e840298c9c91c32384694887b05da21f2694c2f9060a2322470c8e1154e0bac4434ac195822a9c53f82f912992b06560830505da2562560cac105d62602693d0a11fea17b47f94d239a46371c10f8d6c9a47089c10e8efe9a3b48e44bd4d1995660b8a686c53d0d99342e0b5833c8f43014c10a47998f321e8203ac0c100e933fe6f88e0d07b6379a3d3c6910f4d33ee67f8cfa9a0f14046978b169a0b3af45c88ede99ff17c42f78edc99f73b342f68eca99ef11ac1eb4cf3884e03c2677d0d50f8d33ae225805307a101d603a826299cf39a470c82a91c79338e0e380e899b30fa41fa903899a7079487d40939aca0fd475f408f844e44ba001c0930006023a668c3ef203d330e0f080a301d132ce791821d1c1932b605e8262995306d40e080e8994307840cc4c9d8bca2f1a64ac44b178d32160f080e88a970b3c2a58c1c990741041fa8dfe9673118c59c4c7fa27e49725a0c54f211111262d98448909f15cc4274741895a1d02432c57f10c91d562bf87548a0314045a04af1895a2bc263ec02b076931ee2bc90de98e709fc91040a78a8a029a62bc72121f52e9e09f8ba6961f119c5874bd784422f5a629c34b2499310e0ec91aa985b14fc8c24c27874244aa3cac1eb0f29064e08681929843134c93745418aa61502605c86d181530360348c078b5e08d2094c0350251301685f812e980719b49054c0183c649125ffc65505992ff611c8c9e97f705842914bf180a20f3a5f4c1bf036e066a5f2c019027a)) (q (ReplayFast.packedGroup 6 0x2d729bec1df00b609e4927d24f01c14dee13f8998a6f31c7c66953778e2e1b329bac55b2386000a9b9c63b16354dc633084faa6df124c29352c18ba202c487448bba58222ea591cb2307fa0fc46cb5309879a4c2450dc5950e0d286650d8a1895db005c1e74a5f95da297a9b6d1eb04d217949844a19954e28643178a2a9673283c457827f144d233e552846308ba233a55cc4e71572137a562c349069e2b121c8c1df07212c5e0ef871516720e42388c711162d4dae2b7864ca6d315bc97152efa5de3e2c7d684c71d094d9e1e683d3009a1de29b2cf8b07ea36829b1c36f0da94d7e37b86eb0bf94d762a186d49a33050c60190cb082a34629acc0ab03414d5e116831ea6ab423c7bb53478faa1e3a436c86d0039261e4c3899304ea263299fc17b02fe39f2889d1131c6d0eae1d5933ea6872634508834b14014c9e1a289d6a50f1f84993524595f214bc5774f87964e2cc429789ce9f073e1c7c145f58b4a17d23aac0290ea943f60ca90fca44b1994943507785f241da8ccc5d323312f963328be49dff1a7c92247a18cda3bfa20ac5990f410d9e1b39224875b0eb420a50e988c643a264ec59319394cfe2c88574a67719d433b8fb0a21b443425d84bd1d154b5e115877d0f7d45c696b90ca908321048b884bd09463b5297ec1bf0a45457e29990098fee1f2a482d009120a457a977d2ef1d16130473f52ef898a130c7c84a5984da09ec52c4eed9ed6364c77682211d0528160aa815314094b4605e80e8a59f164c1094f879f0e09b413d8a66a18b16c486287948a13142457b4f839f062832491c92d125209d449152bd8a062872950cd931ed60884776524d8b22112c2f3522f9ed63d8c1fa8d92a3fb288422e8a12a3f735141ed8d4aa38b0fd41ee9058a28701bc95049e193c2282c13a8a169ff33a6475384af1d3d3f8e7f184c709623fe27f1cfe709663f8a6d8c6090c1636c2886cf91097e39fa87ec02f099a462a853c1491d0940268af84b3098e3e2249bc271126d3e1e57a827114993e0e510827513c53b467688d9d1f3a0fd47c34ed19da20fb41fd8d969da3368c1f78f8c9447288c2828a1c9d0724ac2888a2299a33af41f78d62988f311c6ec8dcd07da374a623cc4707f60fd48044c4799a24032227c44f21f92ffe3109346977316bc03491c501192d065a08f9507b23e325a0c3e507e23e0a591cda307e63e32404c80925f92c5e2d085f6957f1bf42c8922d261128ee76884af1d75269658b89730a1625f24ccc71507251426575850912d124168538e8291bf0f7472b480983ba076448e47e18fc20d141a889b28fc32b641a189d28f5b042427147a78472057c1b1833a8a371a3c0aa852f0a35188e08186228f4b48bc59747138e164bbc1a9934283532ffc0d483288e174d5413f88de8b9b4cfc44c444388861bbc600870b0b9a4cea385cbb9110617365dc86ef088630042e64443947617642eb86f70dfa110c9ac890503e24d3432692bd1a0d195613989988b9b14449ae40d1826a034222fce4301aa3702222c8f706a62332221ca3b0bb22ee43778713088a25f4441891d12e225fc49c935f03ae15441bc845f06ba0e6c2e682e50885173622d85fe88bf252c4bf891d06a61bdc37785cd0dfa25840a9869108be255c18890fb23e606d40db883d05be450c55985290a46320222fc6910e16195414388090f5a314a221c3790aa2252c1a9870b0dee1bbc2e6839b073a0c440da81b712ae1954221897708be43b419c896102a61a441438c4688bf1bf427c444392ae252c37b85cd08860ce43d389608887255c37b85cd050a43b409c8b410f4a05543ea8979221a110a222ca3b0e2647ec55f85d926be14440ed85d913a22c243f0845f08891f8655381130dee1bbc37e82e505d60e6c87d8abd06ba06d40db8ad705be0a1455991fd0a5214bc2918b28888b176458485510dde2a9c1a9811303b61bf42228311073643ec1ae81b715ae0b7c0a9869101a20a145598329026e47f43d88b230a5e1f544d28b28888b17645848551154e044c37b86ef157a04d40688ad706ba0e740da81b706720a1487684450f2e0aca222c5cd0dfa1e7c3f08139088a4b3c5914abf8bb22ccc4e98aa916160c142a8924d1552044c18286f70dde1bf455f813501a22b641ae839d036a06dc19c90ed0a1213e4592524d961615444e986ef1552044c37e8311174e0e6c87d835d036e2b6416f80d1156604dc9268b24a3f72ee4288890ca3732acc5e1471397721c4c99d8bb90e26144496849a58b9a111422183bd080246e2389c88711e22434441890f11a6225c4d288d70e2618ac08991fb0f7d4a161a792848dbb14c436e533fa692224a525d35711260d2c4714a3b94762ee4288933e94772ee452548b5947622d29b0c347069227029afc0b30162294a9aed2d112191a561a98694a6b70d4c56c5359a6b24b449ad851112d14d6e9ac92d104e6144449c5359977224342888882a6af0d141a88890a5ef4aac97b864ca6a709dc52b52c1a5824d4c572535591be09cc537535384e6296245dc8bb11d53fde7f986711fed22ee47f82751175292e525890ca6a3057c1b1833891db23b447b534f8dee1bbc12886cea50b0d245644a3b947609fc942534d86d6150c88c534b946a09dc552534984ea222a9a3c1090935221e9a3888711ea0c1443f488785fa) (ReplayFast.packedGroup 6 0x1bd43758680a87719fca1cc6f50d9d50de1258252a1230d7c848543598021c7c18e4aa183b6016c550543383c648faa18c6fd04c950be84c8268a85b11ac216542b8dd60e7293bc71b06c249dc8a743af8cc20ebaa14c11b0c5e453281ac3e920691b5e06486d6a12342448bd542787522acc0838130a84b0c4c1cd439f8626198c16f81b7073d508e2b3856f0e4d50868529206a83f1c74390831ea83b1194846541b8d364f6c24d541984fe2832a0bd207178e09a2a0ac5111295504e30c849aa3070d8c8c140cb81962882996c16726595046a0889ec93ef0bf417589f6a82327cc13a89da875b14e41d640cb915609dc4f1407180e2032aa06c9ed114209cc4ed53f7a7ee0e728b8c66d22e12b96a068ae490ef21dc13e827b10fd503e30a864e95cb2a3c57288d493df27bc13e88d0a81b5034466827d13d9503613d827f11412bf6489827915f923ae13d88ea925b09e457a491fa1aa247c08d894c910b221449653278cc64c0e38b868495bb4c0c99389b506a22b72993c343264d4aee2b492baa8172264139899ea813437c08490caa7ff06e4377826694ff29fc9ff82f105d62a3a442c88504f225aa43bc877125209fc4965407827a296298bc661262d501637e86ef0d09500e31d86410ae950061b4913698cf1c7c633495f92de0d244af53ff929a0b9c4b553fd881e1de259cc40f07a92bee5528b2f15762cc40d48ad494830bac5204ae584f227ca47acb3915ca09f413d88f495cb244413c8afa942f429413448ff91fe2b9450b531fa63e3aa425d8eb2a63f12f425f901095cb09e45724a0b84fa09fc5054bf3a11e4c7a4f2c48509c522be4f28277115d2ac638d8bf294ff29fc4ac82fd15612e6676084b71d7508d612b85af1732002411a51e7984e00ac8f353e1a7c221e29fdc0d902f2000a9fcc54309cd296633084f894932964524827115c94fa62b893e8a7ef06e413452a38dda4a8a11bc5db088507b619181ed046d4fd68a187310f294fce55990d2a7e302f413453ef8e32461a86fc66d21bd4fb612086a506794fa611e884aa4230d241439211248204e25abcb5722ed4d863c182818f260a02965c44721194b1612b8512a05b002c08e500ba05a131c805528da166102289cd13901b942c62e490b1220946e68dc90d2a45315a42b8864e91ef23dc458827f142123de13d827d11ed44968928648a3cb136c09549b984ae30324d8c4d52515268e0be89a313724d844d851c1898231f266fc25719bd46761b5839c9f6b0a1c7da51498aaa4702895c48125890c960a98324a23305942448520a17f42fc09641a586ce0ce4350864e81c73c947ab83231ec1037606e81a501c540e61a1914902a648a2370c6e106513fe6390839a9fc71a7488c4ccb86d64e52662d08d180532fe38f8c00996f159c2b7864e995f028496841a9869206a2643c0b10ba21ffc8ce80e098cf0c4c331868498773f8c7fc4c17a25627d25edd03903a12e7e1d784f903a2040c9284b8fa3ca000a5b3c5810afa160c8404b57a1964292539cc03082a1e8251fc66305bd1c9e8b585fc8a271c9c0fd429f853e29ca1bfcb571526319c61d851327d233141be87050de60dfc1c08cbf0bfa17b45238a3f050e28da5abc513182e331461d93e9181a1e1c3a292cb01062d5c5c78b4d81aa0232289c24f173e30ec28980d516ad1d5601481790121144e1c0837d254e32bc662824f173e16b41268c870eaa319c5c785131846332c3a3881910151d561be837f251a2d9c5a68cb719961d545ed451387020df49538caf198a093c5cf92cb074a10ec0f48b57171e0104611873d217a1c9420480fb01ee144c65b8c2117b54fae00d8013024d4fa621d8257182d4f9e0ee81df11054cfe99f8e1102fa38ba9f2d1c324f94f8e0f580690e494f8617588b4a7bf0fd400e53dd8e061bc42fe53db8c862c6a23ec60908f94f660b2810aa7af24b44c9811313e506a617682870d2218ac0d492c6a7ab1c842fe41a98f3e1eac0d453d3882a032484653d186c2453a9e7c66109e94f0e322863d0ae905a60b493c2a79b07941cc53cb82262a629e4c4cf09f14f1e0dc8c56a78b05ac3538338a3ef14c48fb86dca787059400f53c18a1a25c2246c48d0cca48b2969c41325a54efe1fc83f716e94ef62068778a7772ca42888978a76f15349db53b9a3ae0e3a285c50b16514ede4bc850d1621465e0b59196a76b1a7c3518574a76715342a78b1ea76315442a7840d16054ebe01b84d107754eb69cf817b0fb61fe429a53ab80660eea9d4c1bf09f14e9e12a92968feb100c3fa93a2a74b1c749c0539f8aa215349cf53a38a9a4e824b3c54d0a9e182423c45338a9a153c30484ab0a66259c23c45338a9a1ac42558532a1c315342a784af0c1243843e353a18d6214ca870d0e108f1100e2a8854d0b5a100a9cfc06b08094e760bd939912ce14d29cdc17b0a694e662a6854f01f211ea9cbc4050feb42f43fa53638a8e4d8a9cac71b073510262d68408a18b07ac86253938c761904596538f86fe198c383508d80a64e3a7a0d08d043136167a08f4507d236129c8c8a100ba24929c7c59907a14e36030805f10f54e2e33484faa71346f414b512f8c5244ba30cc61d0c321c1a9c3c6130c221c1a9c2c5870c9d49be34f926ea707197c32e8574a49f077c92753818cc219f29bfcc232192)))) (q (q (q (ReplayFast.packedGroup 6 0x344643c8119117530c600e82a9050a2e14688821b045a303c6308251179603541268c311a6e345612b85ed26c1344600e82a919bb44840784ccf8022480a43fc5ed1a3921f643e82e710fd072e43682e50dfe072c0fb82e10de206f434290a296bf0f3c5af4005800a332637885550dfe1a1491d4873a17a1fa44394aaf85d62aba002c00503ee21b25f6c2cf06392ec61fe801c96d733242f68c3e8a2f0e7452f447d8812003423e419d8c6e158c40540f187ea333a002c1f9033a064c07880050a52139a078c01d039e06f42ab93dd0a2e03c4213915481e3073c0de855701e223e45b545178a521be40e786f1037a155c28b842701e21b3447c8d151892344435885ed122601744c145178a52073c0de81c50aae066c074846b11f22ec4624817b134506760fc81930a52073c0de81c50aa6155c0ce8251033603a428b93dd08d623e4640814916d52ed61f88b5a9347035444b4517800a190c2aa923a833b2ed428b81bd03261bc41ce8529038a06740fc80050e061be42aa85530aae32045f689a306720cec0398617062a0a641208019278632ee1e78e0497db05245aa4bb58a5248d24cac5a10b4a265255cc57d005a0ed228bc193000a14a42aa85532242139c55c858724cd125e05290e4800b125c54c80050a2e07e408989c48a2f125c4b941ed83da2bfa24bc4a1092e337400285171976130c0958bec8a2f125c66e8585097249c45f644978de21be429486cd000a145c24b8b188a2f154c54e85170a56274a28bc553153a273224bc005138a154c2978b10800b145c29481bd038a02ac0cd8497021a12840028bb48a2f154c58892b30a2e0dbc58c4517a5660cfc2948555037a071458680ab242a0da40cd8acd15322b8ca4a9211156e43cc0fb810d2466001428b52338aaa2c342ab83bf15fd43ce0e586ff05c60a1487987ab0f7648cc4b9549585fa25ca959c5292565524e2308afe9a6f31dc1548d368087010402185faa9232a8c554548f8dfa4982a46c5430c86456224dc49b0c2a1a5c368548b8c5e14c435c5489a27e48220f6c461162903ce305857f0d6616bc31b8829217603cc0f6472d8b061304358872d0f8d51dea3b813d09ed2a8e4d4852f1545343634d8d0ca90f1cf493e46818cc21a0290cc15524313aee8418ebaa90b103421954838a5e431aa40d0df07a942ce5bd90b32529517e17e945ea8ff1a7c2498bfa975b01445d6547d83c2028c2a291cb0335454e0fb886d22a551ee063801e813b027465054298d2250a2a3cc6cb0c2a40cc8a750c782aa431c3f987e4a8ef13d4601866505314d869b08c0ca8eb1a6c36754738e9e17f2a38d1b9211a1e823a7c6fd0dde19fa388c1db00ba1d3c388546f806e040c268812ca807185c2c383a9052e005410081f49437164450d43af875e500aa11c3af284548261d79208a7d30ebc9f453c3875e4f0a9dac3af27691c9e1d7872682d30ebc0b451cb875e472a9c1c3af2705466e1d7919aa7270ebc9c951cd875e4732982c3af26092cb61d78b2ca4bf0ebc92f51f5875e47d2928c3af24a131fe1d78c7e82b70ebc0ad513f875e44fa8cac3af232945ae1d7916a90970ebc42541a3875e068a87fc3af21fd42ae1d790aaa15b0ebc856401f875e007a2bac3af0ae934662a292148f47198c68c42cd8f7e1eec3d187ab059911d623a8aa6a8db1ac42ad483b90761ac43a187471036206431b946b8ac620da5a9c60910cb2d0c5a98864a8d30d8c093546782620dc2a12d46708612c5e13f8b1687231c3c1c85043896e410a42dc5d110b512362b7848ca6f71c7ca1251c18b0647029b9c1df26f54dbe0b2936e8cbb19749b9526f8a7249ba5f3d3bf17cd32d69df8cb496d34efc5b44d09a77e3422681d3bf1a0531c69df8c70984b4efc6124bafa77e2eba687d3bf1a1d33969df8ce499fb4efc67e4d13a77e344a66bd3bf19ad45d61d791749ddb08bc77651858a5e461236ec1d50db9213e333884ea43f076490f4d2da20234b2a33c4370a7e105aa32c0bf0ef14866297921899274efc6495441862e5102a14c1532851513e3ea9198a3a31bbc8e8537d8166493a1c8c34507211d86183937c87171d843de838aa85714bca2746e183b6016c0a742cd8dc20b3299fc335036a50ac19b46bd8cc60c6235dc6bd0db21aea8b9c6fd0dde19f2702c65f0b3536c66d88db70c1e3812821c4bb094a410a85ac4b7096a12848224a9d8a5a14c45954a0ba67e45ca4d3c1d903ae23c247fc8ff069e0d344e448ff953a0d444d348eb91fe282c47588a8910b1c5485a487790ee2212a31d4631b9a0fa4806546387ba0f6c6ec5461875e18f43228c7ea8bf01749275107862e332a783c767038220d25c6d107171a0fa47834fe19fc23f941f48dbaa8bb36f41ed8dc6a8b70f741fa8feaa8b342f48a14f4787ea3d1aa2bc71d230d515638f835d073537866f08deb07b6381aa29c7190bf932be0f08caea8a3150c216510b86020c3455350e984fa43a23d7d10b0f5d467638d919c90e3129c821486989423ae242dc71504ea17da1d7d45110d20ebc42d851110e1475e1a8921923ae48caa28c50710b5513e0ec815503055136347870f0d71489e9138c5285bb198c16e544b82be0cd223fc54f0a9a11faa24c00f0fbe101aa23c73d288b42f447d54438e3e4442a20c71f073550fe26c8434a87b) (ReplayFast.packedGroup 6 0x359266cd13b029634e2664c6c90325329e2a18434994b44ec69f4c99897a12fc25c904a991f18141e84c8b99163af46b183dd1d85322e64583f507b63572645cd5b07d23ad2333c66b0cce15d2625cc4b110531e62f185df278645ca63bc5b7032531ae1dc801e98cb10a42724c618cf219ec0c94c5b898e13148244c4d85d62af2624c3fd07ca3512622c10b22e9072e9a088d0828b072c0c781890289247e86a891f12e530fe8468c048e0b1bcc38285fc987345e40904c359d9a33646f283db1bdd30be6c28c2f1e8e361a617c3db07ba36321f1c3e31bb230d46e943e3985e40541f1901e985f30bc61ac3e107f6373a618cfdb1b720fec7eb4c05a8c630148024c2f87d2404a60dc4250bfd305672680d901aa374a609c2ad154d303e75284b91ff9302e38b86ce828b051409c4c05a02a0fd46e74293852615d25fbd0b917012f6e239857497b300545b54bd59c9635041fa8e4e979b040400f4bcb8d621adc7c04bb58b0a133ca07488191022ed443d811b10e92ed608a81191119220644088d1022622525d8cf0b1f3d22b645692ac945b2a9c516893284930a34124801e975b5054553407d80fa04e25d1c1690a45070e0e181bb03352e7e12085bc973b4ed428f4b9786422aca5cac17d0d6e26b25c5c16527b242a40e38c7e970b1adc35a907096ff09bc13c8a309343095c0be89a096db42f43f48409001a11ea22ec45d16152dae0e7829888bb11745984b65952a11745524b5f8a0e2c925adc5b7082d2d562d790b090074ed429245659566454466a447d8afe16b41d285150c12200c2b287d90fda11f25a7c1930d9a0df41b84b4d821649425a5c16702c6007a59ec02316992bce18a91a29477030c05c846a8c0717642328602943712049694245848a059c8d348f3865a2aca45ec44722ed21fe027804b027121b626c90848f3f13e409e812c8f2f1e5c3cf8ed509823ae23cfc4a909563b023cbca3b1db51db603d81388e0f198c86647038166173c87446ff83c6057c1af81988df304e48e581bc8de33ebc30ccf8f07ea3692002c005175918160028a1a8bf700149c44071800a01c22abc005282515560028bda8aa7001485f4519800a2e7a28bc005171513ae002861888e700149c3446f800a4c221c5c0051e810886002938e83f3001460241d1800a2e5a0e7c0052379072e002922a838b00148df41bd800a18120c9c0050e0d04e600281d081df07641a6838b243d010e49592bd142900ee0028bad07a100762f590da800b33245fb80ef0086007462d86f10e0617f401d800511e6109462485eb1549010e9ee81930272010c0e78703045a09a401d86f1037a093c12680e90a2d03c607c80f08327010c381822d1816095c0e78269007628d209cc01d0e061bc42fe8c2f0bda00ec55240f1874a07a403792c481df010c61f81cf0e0608b41348c0b003a00ec37880ef0bfa2dac51b8257049e306a077cb5b1746007401d8703039e1bc40de80e9187e17f45b580d511a90226304847280874484021403b999200ec69b86f10dfe007433e8c0b0bf608b418e82cf011100ee0778b4b01de07e40f48025008234dc63085530aaa30c461a8cd5189a182401d81f901f20e9c128824d172a316c609801d00d215e42d78519216d03be5d88d370e061bc42aa86ff0bfa2dfc00e867d10fd022661883e9169d012626b846e80872ed400e403b98620014479876d007603bc9578c788077064c618800511e61be437881bd038a00ec6328339169e00741fa8c6b252210942ff8c77073a30d42f692f280771be40e2803b06761db400288f3008610ac1294043803a010c0788b848087332438181cf0de2155430b858707520e2414b801504d607d41888315179a2c8a01dc1390eda064c0e786f1037a07141278199003a07e4044839d01d200ec5ca8b3d00860fd45d1404390da07dc0e7870304d207e400288f309aa10940e5403b90da073c0de824f01d207a40fc84eb0aaa155c014804316da2d941d380f900d61d5439e8725007601245af41cb8bfe3442021c86d03ee073c3818269003a07e427580430442072c622422183f205e438186f101aa222c44982750bfa22620e5c06b074a00a40f48c4d01f21c9439e87548113093c1188af317962e140bc802900d6347c07c83a71992010c66e822d181e31840f480888273064c64c8bd9074e03e45ea824f173a13ac647806b03262f643b68b55004a30c40e582b50f2e1e7c38181cf0de215540de801d10da1464021822103d2144c39782550eee486c09c85fd18720e7407488bc97ab1db465385870c2e332438186f9039e1bc42aa81c506760ea41c48297002a09ac0fa8311062a30e45e6c5fd26451db60fc82b10eda2e741278c1503d6154c2aa819317aa33540fc82b10eda2e7464c80f90c120e9c00e857b0a3232943b78b55004a010c1fa800f191601bc2108c8e8edb154c2aa819317aa33540fc82b1193203e430483a7003a15ec28c8029179a30540f58069194a1db4397804316a932962d78ca4979b154c2aa8cc903262f5466a81f900520ac464c80f90c120e9c00e857b0a3213ac647806b2146322c39b8c0b194a2d540f480411799428e0fc82b127be2d525eacc3118ca0ac45ea4c3198620a940fc4c3198622ec45aa4c31999207e46188d37803a34dc5dac3fd176934de00289b111e5)) (q (ReplayFast.packedGroup 6 0x50568cd896b8dda0e6a49dc29b2556145a49bce7d1f020aa47ac4923924624dc49d826d12d5504608294149bdf175c2cd4d8798f24fc23cbcd870f2e13146f7493784f624da494c92705ce24a24f9c9f328210c362da93c285ef0c3417b54af86d206824fbc30113ed29265248b14a95b1afc34d8b5b086952ae7438fb105523d7a90fd09d0c2e256e0838105243e0a5a174c2e912b527fe88582eb13fd529e73d8f6f05523d5aa51d2931d013c960758f249a0b2fec1b8495386020bec174895293e727cc13d8271146119fe38b867e94df341453794a2a943185c3274c77a55611ca2d9c5b318ed4b561588fb0a4730a44171518396b62f7c110483b898a20ea75ad4a7005a00ac7084a378b5e22b24f7c9ef153528ae8908430941f07848c149f3951e09b451b4309861228ac4f9830b247127ce96a8a0e93b7088475a47ad82021eb246ac8d513e6228413b89da91ab2354137827d146d235646a827111654cd638f8663266950863ad86e08b6b16e42da8c6097230c044b942f785ee2502537cd051722130c83e499ba84248124c3ca6f133609ec4c35375847a528259cc6b702fe4dd2335c66b0cda2ce43334a4992f6140c590499584fa26524f0ca4913c152960af807aa6771bd4375867c973b120c2ba4a6fa94a26fa536c5bb0869121e2438b9c932b09ec47848c5932a27542d38992915f23144574a27a6763dac3388f6e93bb09dc4ee4913922609c413e88c69227244c1378a6e918b289c138827d1189289e536826f122122be4578a26a95344fc13454a79c6200a473f54a5930e09b44cf499b930e09c44cd54a3a09e131482354a1841e15d2a4fc6672335522e20a85991a5951e63ca8731252950a693e809100d63caa99ac313266900762bc801c81e70a9c079541b869250a29f4c35329151a5e34b941a8997132ca3c52c58ad24fa2075c02b01d521ae01a886a9437187c96246a38d46286a122c0c104894c5e09e9316a6df1a7c9b7443b83ee10eaa24c3a52891144e0f48512a3ef07548fb541b8dea506a0d2c15f034943161d290c4a58309f49604edb803e0a4e0b18292993312d476d4b9999322e6276dc4bb1db5527621884170a7210da969c61725a51a560ea8694a8e751cca3bd477069e0d444d4549b86022a32a4cd49712d22a341808a0ca92f525c17e82fb1255525e4a5830713e1525685582dea08b342c1b8486b90d62dda6f7c4ad1bde4112a3bca8d06a626f2a39c9d315f20d3455449bb95d20d4c4dd48038a4e13244014ae7860a2b9a17fc2ff05fa25d2976c24d25d9518e11f833c955f2abca11d42312960b9c4ab542385e20bf453e429385260ceaa0ac1070271504e61191c321b9503e0b18f4097b32f640fa44ef8036059c27752a19fb63d841138db89a47348c9504b45a81e2d145468347158d2d165a2834d1509503e4de8b4513654fce18b8370a7bf095c9b053dd96322b341a28ae2a18f25fc48e89791902431a9edca6b147a29a451a81a914894f664f88a2506a626429d2c9690a0e2baa4e5c91d0a0e272a9c7c91d0a1a27129c4c64722d50a4e120829306714e1e85684f8a687093c8949384a2df45ac8bc51618e32508c2fe85d5075e45ca03dc07b0495361e8b08d8722de1e5a3f0c7e1268535766ae8192a7031c74a115341a7064f6a99cc7190da54c262118522a5a7185408552c586620a5a95ec87f04294ace37b86d29923324486d4dcf9bb20f946e7515383ee084c21dc43b22a54abe5f88415248e0f32948cf2907ea35fa933c28f063148d69c084cf14b105a60b48520a46706fc04090aaa2770cec0b18b6b066d36660e8913a92db0ff46cc4309a2160c2417d830312d90c261848aa6a45719a42cd5155827a4552184c30d06122512249c4930261487e1be813898b7130c62d521b8292320290ac0370776135c21951fb8e3a19f4380871d0cfa4e948fd5203a01e376c1fa902ea3f71bd423751bfa11a0f345f89246998b331486f51bda4764c3484690de9457249449482ff125d24c64fa8931060a28aa8dad1b51ef91d062bd8740a34f4e2c10c5193a4a2321285fc9690a222bda853d0a71b4133660ed8896994b199c16f4c5799b23292520d0bf154928b633382e2927b078c62b4935945a24d41828a40926b24d449e51798b7a15d28aac48509ed452649c933914d1258e5038691144924668c98919023624ca4acc959130626040d489629a3f0cf43508d1e9db7326476d513b8172056a881c1491b8943ce350833ca1ab1bd486a50e9a70619f249ac2ed126943562de8666a19b42844bd50bf92f6044c4e74d0b8d4e342a34ac1130d2942de86991ea882310443bc5013a0262daa858c71d28e5428e0dd81cd01d142169f990caa0ff11cc88f47078e3e1c1a838c87f042141260f0819aa0270b6c169822e9f3f1bd419882e28ae700d42b94f4782923722664c6c319913d0607380e502713c2e1c0826504ce012c75a4ed5a91a4f6a729d20707a1237e72991fb07ea237a766c005079d3b0e38b82209d73097c1714eb5a2a6085a729ce531caa0fa46a14e4ba1da51da62dcc5b20fd37be26187969b0f1e5c26391609b0b042c00f4aaf951a2abc4b44d5da29219a42ba4d4592960be453e4a8395060be44a848c9919a21ec17888c89a6f0ebc3a74d1f8d4a15d2688c3810c0a440a66ec14d0296) (ReplayFast.packedGroup 6 0x3462562cb711d992a5ea668e3094670df4a0749e799c213924b2cadd250d25361cb8722929309d451949339266141c2868ac5152d24ce4b9895f1291244e694929690f7253443d827712650f6e1ed8dae9163244c4f38a2904ee22c2476d0df255d0fbe641896507da0fbc706470b8e1623b2694d1011a514db69b680c501920f3aa76c84b21f23a4aa75c1e300f53b2e75b8ecb07ea357aa74c3c52475264e1a48353132622429b2d3651f514da6703821d1e3934a69b4908d0ace34a20c3c18d030d474613191d104c938be4d98474982b30547175481891631129adc54521353b6e953807f1db53efe6678b772901239e48688e711a53aae0bd817f1d5d122e425848b1d2745d41314e1784c247d256fce931d56408c1548fbe936f2b7c4ec8349136d26ce4d9834726b531366268b32932709f44c94d7d843e089c6be4d619ac23a124fed369082927764ee89fc933f2434473c90f11ba06a44734993933e09bc4c94d619ac2035470b514589ce1374389c1032269111652f8713088901ee0cf914500f5539e7c48f9109563e2a8c9cca92326328298eca8d04fe2a92931c6f722452b760179263000e03fc19a498ba3d6432c94b43418682262a525d31d16611f8656e87e111ee09f45255369a2024234425936904c5188e01a929f0c453f3601a91da9d27539c74982b11f99539e15282a71d9d404643892870c3a1e5a754c4c11d513ace75984c320215396206911ca9c7199ca70cce1226a03f417154df84320c5410a4a2da57628b418d4c4584c607040e38c44a86307040dc81989bbf50c46ef54dd89423e22a6dcc7904c9464e09181252325188e132884b04c61bf437b91750202188a91ccc7922ea099a81fd043025a42ac08082e29bbf212c13181c7247245d21f5c3eb207e0fc41fe8ddea07f0fac81f83f31bf553561a994d492cb379c1fd904e92bf257c1a0834f12c9084620a8211259e012c22c54d9a13e43b426f54d58692262aa5cc88312e211844bd547b818651ea91bd1572492058c84e4c83990641ba915c051244944f6377859aa16b0f14915494989fe14344a44b7386fe0fcc1f88b72a0eb481427c43eb87f20fac1fb8de2a09718142f35043802644f2819c0812159187e90686510c3e48c2805d0ab05c535760bc8e6295d348dc5144acfa16a402a562cac515d20d045674c9f993e52e41a7834115b125463768d5c928b432c6834943928625441a28944993f23fc546461d993e2ffc30e500ba086412c25190748c3b0cdc19a861d20653ab68058eac8a430584290452b93a614ac4e64d5d8dea1bf46ae543f97fe327c5595211852e4aac2fd49b393a60d244d949cf939e225c23089c286972aa44d4834b1509481637a86fd0e0235724adc95b0531471690290a504d540ee55b8b0d159a484458849eb93d626241a189ec971b2e346bc4cff99fe471481d83e9209d305e9da85269433286460b8aa69f8703549bf4e8f9f860abc1518e8e9f873acc1508fc2838b0714a1f94d4a9af00b40138d589eef001409c803b0186007a60acc1501b2036c6a04e2f9c5e3ddc06b8d9499df005414d476d99de156a03bc0770ed953560e289fea8bb19446854be58202145a0b6cbe500760f4400b816c90fb21f4464545ba8b6352c1f88d42a8b70fcc1fe8e549fc33f84a2d945ca9a727ec4f882eb125529d632f8a749fab3f546dccdb907ea3f6a69bc5d50bae34da801ca0d069e28927ffcfff20061ad47fe45b9866616e2a68cf811efe1ac47bd54cf80ba3202a66ce3707ea34f2a65cd7b04ae363a222c8d7088a224aa64d207087d531e06a93dea46700ac5d44e8d8b5e2ea2682c1c72465249e15382b11d19061e0918187000a007a17bc1d711050ba649382e905ed31362978b28925f08bc4974a73860a31324fbc1bf03820152497d4c324b2318c4fb923b14e6165c8c38721125e176c9e990a509e61d9c96449f7a4b2318ca63923b13ee3412a63d25918c6348c74154c58c7e191c2ba54c3a9863f941fe8dbaa9870fc41f98dc6a9830b74177449589d61252a1fc2410ae94f1e2328bf0924f249c17b4a918bb64822177c2ef152149b6553850f129548566e081491d392a46494926c8c7318e454845b98b721aa28d7c43b25792fc68468bf09bbb0ff46ee4f6789b650fa739c51528f1117e739845f1ecd2fc63d083cd17e21654170426b8bca09aa53ac66107a509ae064826a93ff46bc2ba49f78f42172c9e382f2933348542184953925625062838a1c8c7305340a58d528c6745445ff455d8c721574319492f98060bca400c1dd1331189e3138800924f250449782ed124d250618289fe925327dc49442ef92a629d44a282ef128129d618382f514e9526ea4b949b12d152fe2978906a97b165c8f545c780c2364a2cbd0cb214a13d427b85970b8d29ce5398211082a084c0a0938aa97737143588dc8a107504414d4ebb853243b4a034d05a4763a0c5d68a7305d3442c18182e895bf0d1c1a98ade937727145718343159923fe5428345155121c647f89bb151521a68418871097221a2438d08310e23aea64cd2551a092e6664c8b98a9732b1c1a48af8a96f2cc44878461161552d6996801ea643179499054b3a78a1522a58d3b50a4546262f58e88a1ab1c04379867c93d31bf486a42f98ace462217bcaa705ee2a9c4f482f91249))) (q (q (ReplayFast.packedGroup 6 0x16e45adc1e5247e0e7407486ed24a22d3ea82923a8b731eb42c48039091e122c8c980ed19c632a4116825326ba109420c85b9250e1384401c2410bce43b42b291cd23fe0f2c60145b981da1064212935d0b12464c6718ca9045a11a427085b910063204288949113a2361c97a9165022623361fe8eae900740a41fe8dd68b73200c24085250aca4cec46641cf839e16e40c949e5aa2639fa3d6c48b091e1eb40f2923f06220e74375935d09c643b498a8ca90672464c07481ef24a2279471747ad891e139c247853909164d74271919319c632a411681f103de094c98a9287047e09042f387ad19aa47fc00f83cb1c95179e19c86f526764a3a245c48f1952122c2a290488b5701ac0348f4a8917123c6718ca9045a122c01c824d195a16ac0f2923f06220e5c8728b5b24a2121491d45ab891e32a42d583150bce03b4212848a8bcf138499d90ed26ee4bb22d5c22d09160934656848f19c632a40768469019a0c6c2338425083254b417184e10aca2acc8f68c0306420d947cf87230c0a2d3c2f384430b564a649928e3b1c6a540471b5325a0e222b294cce711e5a486c6bf50b38a2a42ca838c0230052354a650c57f0af23ec2245c48f0916079407481e5247e07bc92889e524752d6e0f28b7108d207bc1ae92512422042a364cb5b194d122e24784e31952122c18a933b21da4fe4976448b891e138c2738ce3195208b4234831b0d924fe41b881f103de09347cf848b29de0cf2247cca9091e32841b4848f03c24b449458469164641c4874d325162941c623487638a1a4bfa247d07119c632a487481e5247e0c4487591c9073a03a45b886eb01da4a2c65481ef04a649442478435254e1d8c21f448f8a92106c293848f1a0d43a6838822d134a0c548b993f1251607c4129933b181603b4654929908ce10d4953843f0b761d8c87452998a92106c29390ed278a4a1c98a5071934a0c5492181f1049a4cec076928b19c632a4066952106e24bb419090ed14b247c42a48467086a4a648385521a2e64cec38b93772a4243a25adcd0d16b61b32a77d4ef08862c8aa96c6f505a645649765355a14a505a367c6ef0dee1b3a5f9cbf326a954ae34193030c9d41d62b69074a48f437c92383d48d931b244a65529845a093c13155278d3a302a8bfc3cf22fe0f32a92c5af0f9d2a6e2b692f892932a2c4a48a9aa64b4c94571552380a6007a5b3cb670af215fc8275521883616f29b5c56726d547c635391f124a9547e30b94f8aa3b0aa4818551b9c16087c6bd5507aa0e3692828cb6720a2413c2bf904ca0a315e42bd9050aa3303cc6d955179c1e0ac46b255159f5e382c10e8f20a46f48dc8948648aa273a1c1fa8d52aa230ac47d947cf8afe1f3aa87c64326b9523664a8b40a4a752349295509a4a24392851c6ed0dea471c26c86ce958b428c6548ac4a8cf40bc76e82b1210141c646f8c8b005230bc46f8a371869405692a9466921315ec4844f8f9b460f9c7ca4efb86f632a487590709b9f4654671483b8afe20ea679c17b0a6d2c9667980e890df373c1fe83e7202914164e88505164a21bc58f4eeba7ce54240ed88f09dc73e447948f5b01e63e3a4efceeb1df23bec0798ee285ef075417b48a19412277c13b88a484db2284136550d8ece0dc2a85c03103e954269f38968aa0f35fc6ca8da701e636429b4d369044e087c6bb5505803612149c34e4b9806392a957c201240d38ae7088e3b055238aa5b5d2af16d53e9e7428f5d05523eb2254c4c109523e9aa81c189024d34466888268aa0319c44e8462999020c144e841eda96e18a40f654ff84e64522a71c54f0aa22c0a896d12d06e10af67ab8f61054a39ea14fc2bd053d50361f28f72a687198ca7e51cb80360a4c125513d8dda44f26c2d1cb1b09400e80189f0a4d3376410e8f0296ff538c18d48cda48e0c6a450cb7f281909b645088cd04da22ca8dbcfa1095e3eb2514d03309ed124e1468a28846b087c11a416582ca124a1afc35f236d42d62f090b4941f02845074ab186c22ac2809c6ed20252f669348bd890074ed44014c4d84a24d0a23ec4ab08f91c4623187108a5714ac4e241ed83da23f24e8cc4d13a14ffe1cd93ff073140ce0df81c720651886084862122e93a5e49a817f02fa384a71fd1cb033d2b060928123003d24d674b8fd902f638fa470c935158209dc47054fd9a0a0b7a6afc14b029a357aa7cc299052e041c8a35175a2ea44fc13347698ed2083437e919aa40b09dc4714ff78dda481233bc6771fed4c06093801b292919de33a867720dd39f673e94f89d1f3a3c98041f9806a07e27b7cf611ede0a9c7ab54fb84120b8273ece7d1d160aac7c04e7d855a0abc73e4a4f949e0c1443c54f99ec23dbc1588e7aa843504414a47618e2a0e4c3b087bf035e5082832c3f707f237620aec15d010118ce3198ab29d8f419426284ab1d8d294613f8a508423429436b8210a90751ec5968778a0c311b4a414afd829234f2514d093003d23de47b8afd145112ce832906109663b22832cecf20ca12b483554f78636432c91d4e178406385aa7ac20323e953ce8468455131553c68fa8218983b00545e7856f18393aa62628ea8a9df0b4c1988192a99b51ec22b540f954a118c46952af86fa0a52766c23b1d2538c691283d28823007ca3d84109b5f452462582771a39320e906800703c6) (ReplayFast.packedGroup 6 0x7260e482d5aa0e3b8c1fa8c10839323544c994d4812f542c2bb9121231e01c41278251057630cc9bd81c923a2025c670812b15ba127c9ae82d505ae235445788b129aa18ac65942d7aa0e3b8c4ef8027076a1f243b88bd718210b5612891212629025e1278251005e025c8bd90ab0dda1bac171923110d5072605582511866093c9bd950b0ace31645f682d705aa15a48908071039200bc89a93eb199e040c42891011b620e740dc82670dee32526d8c24f03920944619937b2a16159c62c8bed05ae0b5466788510dd6440489a810327d615a48908071005e325664a842916ae0f5a64ad1211746105ca164c59a8020e6c9ff8ce10dda4a72619d121231e093c128802f186631641848c95015633849804c95a0b202ac62ec9651fa931666198c4fa31e1a0a619d18f04a20c7c4618c4f26ba30ca627c31f0cc602aca704c33a242093c12880ab226a259498b948b180930467af8faf1e5e03cc7d84b5b81564a1a038c0ab04a22d6c7fc8701049e072489a8ccf01fa03fc6088c33210e30dc0f38070986f11942ff4c33a26a03f4127925905be244c9884c11a26a03fc07e8ccf04a22d6c7fc81c90e3a18040f3945700e12d6e38085e9049e09440e485ff24b202ac2328427226a04ac66780fd020603fc24f8b5b27aa175c2ea8c95262219bc18b93c3221215dc6028c2f19fe30d435980f321b2205440d86310c1236c47e383f51f9d2d6e12781e700e2421ca2b935695270c6c18f822d207d1c0608086f3815644d2368c9bf14a2224a1bfd135063603f45ad41c984a21b443828fdf03921c041c0837b06fe43f427c90d526450dfe7ff837f1fbe1bcc25d8c5c8de7020c7ff8a93049e1bcc6198c37182203cc62c46f39fbe3172368c0831ffe2a4c3828fdf07020dec1278251014a422c37986fb0da20df462e8c33189e304461b86b506462b627ffcfff1fbe43527ffc9a503921c04268930a9fbf47745b94fdda8464e927eccfff1fbe3f643588fdca01708ec13086fd03de466a04fd00b05c6027c67141f986fa06d40e0815f03f12d460be84c3005a2d4293fc4bd096a3a12939cf5b1cfe0aa47c8526981565092921d0dd00d649fa30fc15f0c3e0cd2906c0ff2a05474e0cf831ea3574b649fc50e78b5e439c86d5083820251a4906407da82201f4a5a908280fb504416c807d003d451e5a591469313474c8d58988a3a7044c9614e3f86d2078c0928ac1012e38fa485c99512151ff68e987fc84474a8411282231bb13d2e03081dd0e2a169496b8f4a92a3254427a4d059a0a27a41705227814a094a89cc43914b51e363c687fea09f198c33f4fd3884e17fa39cc73900c5379e26b928a9b6f3f4c1fe8db69afb35f470683f11bcd35f61f983fd209d27b66be835306a227b26bec989069e2632659cd7d1965341e0558d069f7709fc89c93729a0f4d8c1b78547238e426c0d093031a0e134c9854d079a0e13e4753c03524e52b9e7478927924e3eec753430b8f4210548dc42ff92e60c2c17f8ae686172a9c1858a8aa42f02ac8c98cc4a36f44fc9895193a3ba4d8a8aac88312d224e4639897aa0eb1b3ca29429d803e081c14e4393a7ce0e4a82cc6ed287133161b78cc4a01318ec3934bdba6d6161c5ed4f6d86364c1418f4f25a0120ed2254d4e7095246da716cf6d1c5a3c947b1503ba87a1b327d9d27d23862dea7cfc721230d36ae6da8dab0d6636da2a5c56b0ace152a7c7d0ed24aa485a044c3a7011130e630580f718713d2e13d830707251c4605885d104ee1c42763c615157d3abea218e829c7753041844df1a44e310a6ccd30d129d361e37792b29adf4f8452f4d1da40e11aa662c547034132ee1e284fa96d70fcc1ec8dec926724cc1f283fd1be12c3e82683f31c15023e0479514959f49a4113821f1add2b162348a23229209c468e4933a0b20f9c70648ed8b4a2cd22b9c41511d9122e0808b6a833f02940768acf09da02945878ca9091600d4562919324e6321492883150ae6338c1169243033e179ca038932833f2b3c0f084ed014a32a40cf842526292c3e2a386d4959f02940768467158a122c0958ccf226a4c5c1e780a519c208b4276924319c632a4095935d0bce4a1c4374949a3324d1c05b44ed958a122c65d8197014a07849688b0f062a490c1728cc326c60d8c5a780b9017600d4945801f24e6501c23483cf26762b3c5fd8b41129240ec2764cbb958a122c0958ed5158a490c245812b25f6119c0528ca9199e0dc411681f1226a338412692ed262e347c37b8cba969f338c65481e11b323212562c48b198a2b140958c01006a1bb4939879f1a0d2b160528cc519c632a42458d87006a44d456291110dda2d3a562c48b014a33140f28ca919c6361c0f89135072e040c562915524752b1607480bf19c62b1483a92e2998b029424580ed08ce00d418d8e3b23b633146834e3b89160c6c05280ed08ce338c6548d8719c246f26c3c1d1198602e45604b5b93d20b8a2c8c9131681113e2c8844e89673b1c2594a4b859e256a24bc0bd092d25b67c783e512d9200e3308b1a8f5b320428889d08b73138421284e2891f292c57c448b814a123c245919319c632a407687ad007216e49ae84251b0e2d6c270822d10052f2e35a8bcb1f6538be7d586b31f59361e7be83fd1b29200e2c48039250e094c20c88028b731eb401c848f0916)) (q (ReplayFast.packedGroup 6 0x1cdc01c858929da0b940488faf1c723cc477c802303d601a40b8877717ae0aec906908302560c6c19e84db267508ce26d864a82e3250c7d283a70e6e3be4020872f01ea44d206dc5b1220a1cc447d4091864202447908e231dd2008c64a4091821a0c840488e671c52337c12b8775008e1e1406d91050832396a048c10d01aa011c12b83fd1ea9011e44588b91166231c3f287bf0f861e6c3b282b3050a342ca1588be808b11dc12983630e6e00e42c494ed064221540228d651cee3a247378e1b04ae337c8578232808b11dc129836506c60d7439b80390b1253b4190912104360b941fe8b7d16f2363c6d28d7b299635342c7823300d200a43c387830e8a1dcc0fd8045008e05c406c8dfd084a02440bac17b1c1105c644588b9118e05d40b887330fc9144e39b8ef90082163c03481eb004a448410d83a701f2144c3958785220a3e6420c83fb1761325606a83fb115a3c5c2d884191e1d215676e8e0b1f5e3c847aa8e67004a010406a81e904ae01a444588b310aa08cc08891e288ef162439b91210072094412794ed01562b7464a8edd1c163ebc7908f55004a01040f480a508423f4c82f908b074a01bc23b8311267e1e1c8768ff50e5d325639b8589049e09448908039014a3254a208311267e48dc876842b09c24a2a668cb4b13ff43e44ff4cbb9e9e416c5d890691ce6418a078c0250082163c0784c95a9da3f4c8458c9187fa3692641d26b002a0ea262ed50b04a5316604b80a119c130ce0528070986341341fe8de4985b1ad44d640db81aa036c72f45978b2e522a5a8c58116a1047e25f8149004a047a608c5ad00d6202c8e1875497e72fcc0be81791cc92fce728817b20552fb62c7851297bf17b45e5c0d528252e2e5c5817d02f6393a5c5cd5d20512d6e81984fb27161bd48b747b580521ed258dc437086a119421f47b5804a00b46a143558f6a0d520cec6b30afe067231bc6370ac61f3a1f6cecb19a23b2c1fd83ec8c6f15fc31b917d184d0c8e1918b54865f301467f82b1191504162348295065e48440828b70951344d467080fd147d09762e8825c9507044c1a682b8945f15fca094a2da2b22c6a305d0ff0da5047e07b860b023d28ae00a9504890f15bc243436186c23f8a334c6691975059e0b39462942329ec51649f5867e40420b6c56f02d912262448b8a93db320c8ed476184f61d824efc6fd2025277635589b2830f00bc0c3499786fa44ea243c56b090d257e10d949a8a77058429d845b12be23e4616840d0dee44649de81b9014e51ea4afc45b25350a3e0f78241239a0a3c4af49938c864dda4b5cbf1180525960ee834d05fa4ee488d495f83e215d41e493048d9b4d7c38c86cd0c7e1c9a4a1c03709a2462a49ac19f063124a64f68a1113ea0d344cb48d5a12a15d4104829891973a5c49a8e4502f23a82461c0bd295122c605e8c7e915f13e427b859507a1035e6d180d71f390fb66b183ed1ab520960bd89ca8d3f01ac8a188250fbe0c843a383c127e511569d291550a0e29744818c7316410f1634f85ff0bc21de422983c528ca115484581b9247e48ea34fc5672a1628aa019c40d185a10b4219869f00664eac88c9482914744cca0285bc8de7228c6b38e8b1dbe1bcc70e83fb084e3b3a379cedf1dc217b42bc80d50046504c76284190de5228e6b383f31d8122862c08c9090d709544c547dd88725162380d445101d1bce1fd8ece8c530f149e74623868a28bc13988ca89bb257c4a1437f9d4600a472342d5838206e40cd4099805e006c04c8126853f0e64951839a84334a5c8d34075a9a22f2c71740718156230c038809704a201d4a2081f1049e00bc89a842101c648ea038c21900e2040c379421988520faa071d5050dea1bf42de8ff680e302ac1288075049e00bc04b861f09ba510446181f100e244d407e80ff01c608b48e88b231b5e03f4a8292252146447a071cccf213e4cfc9ff939505f2192416a8219244a36bc0718f7b1ec218a423a40e381c63da47ae8ef506fe0a7a071c9d101c626cc55140e399022b6407183051505187e188913727d633842bbc31112d6525226ec4dd1185149e9a98b1480eb01d4461437f9ef63d741918f2c839312d4a6e4075812e072411681f100e2093c0178527211654a488086231bbe212c13280750156070426c909f0c7a42a45ef837e8a4f0b5c04b81c9049e0944293831b0156543c4b24527845a093c12880ab29c2428c4b242d784a236541288f7d01060fd41fd87dd221d07260e482d7015604ac26d8b2285af09440e482d70e023d641288f811ec20a8c33a8683154d0b5e380824f04a20b5ca258adc85af094416b935d16b50b5e5ad825124f61b5216ad3b52612149a0e4c071211602ac1279101012e07c4128802f226a04ac0e482d521464d7431f84db109654148bb8fe085ab0724127825112ca31742138c308393025c095824f234601c4128894f2a1e468c53f910112ca11ac5f94097a31e01c412782512a1615ac04b86510392065430f86d505aa0c641778fd911ee3dbc0718a8885ab50d489b41c9aa1615ac04b86510ace44848c78071049e094456e812b199e085c9ae81c9236a2b3c16a82d723a223544508577050e36ac7e083f51f7915de4ee88a285af0c641778c5c85ab22c48e889f512520c6462e41c982564d7424f8add12ca47440e488b105a9) (ReplayFast.packedGroup 6 0x168e359880b0ab6158c2d186308b9b086c2dbd121164516c611f801e8b5708b42a581f4866b4734103833482030404436453ba3d64c5ca914521a17a44e2282c8cd1ab113b626786f2846b42ec3b88234891715d412586a12395122626086f282c708e413386f702c511de11c94ec88ab09fc6214335848208fca4f424584720cd40e087fc82c708e4122833b02c607bc00f83ab84063a4a1c0c317233a447a04fd44322220c74376809e86f702440cf822e86ab25cc119c917023624920e6c6730de506ee5c3891c81e30e940358c7481b3106422c409196e602440e681bb0e0a0e041bd8b25211502465a483fd18a9011604880450c7e4a2a022c091008a0364128824f244d0366945863d09b6162439b80391952338c96995091421011604880450c7a4a2a022c0f101b226c40228233250e0dc41aa8dda846708cc2c4873717d22842078c0910c2a185c890873700720dec18b823301e209341cb8c4520fe110c02340f181b2024430a86130c2226c402287370072094c078851f0a462e8c03f92a7037e070402a938726d90df611b93d481e326c4890831704660364a5780f10b5601144e981c313ba2a8a0e1ce0907fa41ea06cc0910c2a184c3088617136201148908737007209441278071188a0364a2080470156108428f80f103861414199c09b270d070e78f8f5315563f42078d02b1a62320206cc24f00e209440488615008a448410d8737008e02ac94384211bb63c1481790271d623cfc078901881230ccc2138091066616241be86490cf61c9c89083170c9e136c06c89b1008a0eac0e18c61165a11aa1d5d28706e2376c6988e51008e16ac9544091866616241be8649008a448418a9281062e193c26d8bb501b226c42138ca919c641249768a59250e0242199d2fb0b120df4324867b0e4e036419988f9165a31841fb8d2a86fb26c406c933d06bf4a2c267864329ed036602285890e6e1bd437b80d90d8243fc34c859b06be4fc405292fb2516489c6718467099e092c27c8aec86bf4a2c39b858901b21b044d884cf008e1a649a086f70dea43fc2cd869b26be01141af837d049e108465d83c511f10df6129843329924a9a1afd4e908d503664d88bb50b12193c32484db06be0114890831525020c5c9af873706fa02ac0d0824d10960eac35485b7086611ac21c908b01b10eae290853b08320cca1bed121062e01142c4873700724a1c9f98f7f205634c443c8c81091252221afd121062e1bec37a8045014a338c5a784f9250e4fcc048c0911d61036671c8f311f3241c434f404581b226c4022428f8c9a0eac630404586fa44840cf828f01b2011411c823f048208c42c4803905ca10942ff928b0992036c22a43339bfa0ff4836428f81b211dc01c828f0dfe424426b91da851f011412680d922420c442c4944106662ac41af8241183608fc01c80db051d0d7e26490ed29650cce26a864b244649da147c0d92242473c022824d288208e41be819f1b5e11d474495111efd036e7fb938681b3011411c823f049a11dc890803901b2036c276946f24aa0a3ca20835f19c244d407f83390dea4d7c9c385051b5e3eaa147c045049a036c23b828f047208fc120833309150a3e23b8045049a036ca37823f06fa1cdc01c815f2132426c14785ff24b24d7c9c38339179a0154232846f0e3a48ea245c7370b122dfa147c04501b208e411f82410b1200e4172828f27064e1c1188454866704ac670913509b603fc99d92f8851f4954022824d01b613b406c823904821624391828f0dea1bf43338ff709160ce40af85b0851f036c022824d09da08cc391925501b208e411f847700724e1c94585b11582057c126909b213208e4120837d0e6e44847b685e706360ccc0e7828f209516c6282902b088a3eaa276c03923261b5426d91d481b703640228239047e093423b837d0b1200e406d869d06c2471c6c386d52672318428984ed270e4c8c6d24513899e482a276c5ab0342011c27680d50b99036e23b8045049a16ac06c851301b516ae5f98eb11c3605fc76c45138342144c74489a31c35144e0d084ed0a2603540234513829221d2276c3fd1ccd0d561fe902e82e30ac461640db88ee011412681a101b2376c6b28e0922ca036c7018bb51c1e545c61640db88ee35340148045049a376c70580f9095a036c3a08e0e81b716246d28045049a376c11c83212242036c18b867b088a21c431e872681b701cc3248db50c0e0a941aa8655111903668908045049a11dc945837d033e133c0238ce308d208e406c8361238e190c27c932281b30df4890819f08ee4a2c26784db19c632a4022824d00720364a2090e500e62d3206cc7370b124484022824d08ee4a2c1be819f09b6133c654925719c6284452c809128e63ac2048cbf31395011e6488fae808b11dc1be83212242086c2c4873704a60d741b18365008a13b40768ce3176a2844945867b09b6135491a9255008e03640488faf1d123cc42898fa481b3386c90d8e648123008c0488ed91e3e41cc7a9907b00820e9c07c825700d22fb2048cc81083216ac59e873d0ee2052476e8e7719be39ba023cd651a9a2094704404588ee094c1b2836306ba0cfc39b80390b1253b419082e5008a04344a18de7012238246c78da529963534701804701b603646fa84191bf9024623b8253008a0d941b1835d067e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a2c2688bef0052304464d855116ba42f440787df0f1216b4126937f0b8a314461582770f29263e46d849f12be263c25d928b1979263e20288db131e12ec4d18425020626ec4e3c41b196126ee24f85510b5a2d7485e880f0252202c64449a3897612fc2128bdc931f109425d84a51971257e25b88da880b257c66388670809251e03585510a9a4e5c4a3440592be331c20c8cf50b1201ac4af8cc711b615442a684050fb61fb43fc89671a364ebc5fc8947084a34924afc3f316f9255620d8cbc928f15349cd48eb8a9a2d8c9d68b6e898315348e084c122bd1f5e9cf87d718f90d6e1c2835a91cb2fc416548db9a6a344c2a88b8311b633342138419179233e40118fc318bd236e1f98b8291534de41744799a30243ac18c42cb85960fc45b542cb85960f9c1f28de28597377481b421d93c223ac12a816281a3058c52b80d128ae23aa068c16314ae1c7c0688895131e09f48c389c681a304ac4b9816314ae46a4068821d073e4cd4a018706843b044c47e821d1aae0c0417589f8843b016c50a40d192e6044c09582e50626034402e88a911ca236c10e8347050e0acc3cc82ca81a30b940898b3f128e03444544947928e023a068c113140603444fc4947a14a4484645449785ca50021c1c13d2329058e0b1849708d2023c0fb8383162a25cc4af827b1e950b9e4b993cb1389058e0b18a1484c7268c4aa82e7128d058e52b849702c6098a4d8c6831349058e1c1833f02c632bc4dd426394ae32bc13149a385fa0bc453b42638256295c13189a5092e0e0c11686830bce029405e81f118fe185c30981ef19c632a496992ed1c2e094a131ca57017a098c126928b2629125e52b849715c525468e3859b0c1505d66b281751a9904de09b8a1c9287044c2824935a51a156a048c09112690a3e048828e820b0244082493b8122422203ec09100f9249604891d2922f02445ed48cd812225420cfc091033d231e0488b4e839f02440e7430d81220c3245fc091284122e604892bc9167024490841878122061a446c09117c91256048849482db02440b6488b81223dda43fc091235d16d604885b490db024449d45b3812216ca42ac09118ed214604889da904b024466447fd812241fa3c2c09113bd051604881448f0702447a047778122323a3bac09118c11dce048887e8df3024437c403b812200ea002c0910009181604886048bf702442fd45578122155a2aac0910aa9154e04885528a33024428c45178122145a239c09108e511be048846e871702441c5474181222dc20e8c09103a11cce0488850837b02440de41938122064a09cc091027113fe27f850d0a0e2c3227fc97709fe25ca398c3fd1a651cbe1b8850481a7034c24092fc8a5714ac91e8a9d16211cae1508db68913130c24444eb81224aac2754705823618b43794165803647643268165082d1bfe1a385048df7071c9a24077812201dc125469f83b6467a34cc8ab08c62882339d4f922ad199e89f91228cab19446db82b11d2235541fa8e948ca30a9415386f28b47004c2d14637845a07c40f784768bcf190431d88b082c702f40b145cda346080480593f08b47006c766457da11a0f5a2afd4f52411131e33080d288e3093411142718622332a137d3e3290d087e00a828d292907fe21d822e833b28e45184121848a4a1a079d2a7083a094a04fc4bb097a1bca04bc2bb21d902560d489d4811f173404f80950056025c0798121043e067404785ed1d1a09346b4419d8b9a048410f809f0afa03cc04b80950056086c567808f0bda309c64b87d10f9a1f2c6b987471036204c2d1855b19661adc8c793691a9e4fec20d8d74824303cc04b8095013e1734238951b159e35e401580830436309c3e487d10ee21d5c3a3819d1966463c9358d6322d200543aa800300120034137827d024248cc152855f1b6607fc15d909c833b309c3e588130f9a206c3e887470f921dc4015821b033a131c86c880b054e358c13e82710abe36cc884808d0ad6002432882bb03fd11c62e680f31af2025c04a809f011e309c3e490bb137209346c640f3812e027c04a802b0b9a089c06a821d08e2089c10e80d501e639b456781791e422e3c61344c785621acc31b44719e42309c3e88747255a093477340f38056086c8c78f211966309c3e887cb0e8e204c956800318463b9c786824d159e43640bf85ef26d2106c78a4097813e173410d80f3044e087425e80971cd903ce04f85cd01e611c425e8d6288e3086c04b40f3813e173410d821f097a353c04bd18f097632ca04ac09f0b9a086c04b80f308e2087c04a8d3b098e00c49358cb288e303cc04f80970b9a086c6a5803124d632cc61984c71ac503ce04f80970b9a086c8988227043a00c49358cb31866131c736409f8b9a086c04f8227043a4484784409f8b9a086c04f821f224235c204fc21b2242378a04bc5cd043603cc2f38acf08e202546a58d63231e023c659824f18b254646c640958b9a179c567821b044a087c6918d3b1a9e025c62c824f011e11a404a80a1013e17b456e92f28bcf17342f3821f04a234ea2f3c2511a9511c607985cd043611c46a58031011e49ac659824f0d6654946c6447181e617342be821f157234ec3e58813049e023c2388d6881e7173410d9131044e087401882511e063c84935824f19663b9c35980f30b5e3bf462c87cf1cd9) (ReplayFast.packedGroup 6 0x69c0d886df026214a420d85390a7a13dc8cb847f09622bfc58c8533159a119c232817911fa2c5435c8845107a210c3a687ab10460cac118910114ae149c92d83f501c112c627b81bf0b8a12c42518bea896311fc08a92dc88ff13dc09885390fae106c25e81290b8a00ac4e2850b08fe12c46744533837e04a42e2802b17c610145fc44f7826200cc30a853d0a724e140194131826217a425e81bf0fae171409485510a9a153c23289c309ee1fd42998c2724661f242b187e908f22fac0bd8d168a671fd42a884bd02621f5c23289c309ee14cc2f481bf0b8a00cc31286e5035a069c36f88151616453429884b11a2d205692a855100661aac2ad8a95284e203c08d8bd30fd203ec5f547f58b8a04c42a887d708ca12f44e181bf138e2a5408d86a397ea0fd459f41318d461f5c2a8846712e2205458587f5195204c240ac551097a270c29981bf0b8a0ec401986250dca06b436f91f7138e137c57f46a38b8a0ec43eb846b081a10d2299c1bf025205e40bf8bee89ef06fc0948bf902f6349225ec7d702de17142a684f7083614fc2a28b11097a142e0df81290b8a00ac23f8be289ef1f5c27b81bf0b8a0ec42a68be9086a111c20688db26e24eea27bc4f70a9a154458294e3037e1f5c2e283b10836142c24084de8a1715440df84f70fae106c2e28aff0a1612d45f7450b8aa22bfc4b88119152913de2a68551160a17141d88532837f13dc0df85c50762142c09585338a7e10d2285c1bf1ece00ca27bc1bf00663d9c9db42f1a17203ea0dfc1bf0aa20bc457f8551278106fe01981bf081a30820dfc7d7088e205446d82f10a9a13d49e784f70dea06fc291850b16210bc640a87d70066153426988db05e2111c9e784f509ee1bd40df852327750bc640a803309a6236c86585510a9a2ad458292550d462b2c41c88cd1fee14cc3eb803309a6219c46d8551160e153458290cb156a17149658abf08d60bc457081e5073a00d490683ac85e315444b882f111d609d49f88a5291d74efc37381a707e22212433c86711b74ec49d948678aa21f5c232803309a620542a68b0524aa2b2c35190cb156a20e47fb935f01a520e601985510c8a191c54a8b0903522c2a40ac41b0fad07e65e08617213e161c8c78035270a07e49118315066a49223fac50d138d1f5e4aa85c48c1f0fc42e2c129006613048ee85c517ce4a2c019854d093e13542678d03273a33f22e2c4250832171421288670c1d171601991dd1a422fd42e28cf08c1f00cc8ee83fd167e106447545c590ce251a260c4c11981160e1f38b588a671bac06944c5895a4e62260c3fd16b111fe9cf90c925250ed68ee803281f7183c07d847e82532cec1fe8bbe806700cc1da8129098213142128bb6898b00cc260853317122f1409483b511b613143fa8419175514ce26080330b062ecc5e28129076a236c2128533176d160e09484d1251604a2260c129084e0ed2094c03311b604a426085c50b062e8465e84c500e22f72201c403196117162e2858387e6160a2e2c129076a00cc46d8ba1198e1f5c65e458382520ed401988db0b062e846638cbd0b8a1f5e3fa87cd883a32c22e2c5830252257c65e458391b612ec3e684c10252160c2e2807117dd17160948d25076a00b420285c48b07236c3eb802d0b062df23ebc7cd098201c459f44c1898202943e6c0331675130626083b500660fcc5d08bdd01ce03940178cc30379171620e8cec8b07160c79293a28983043409483b50aa22e64273846715fd12be234816304aa43a2202ca65080504a61da803311b610a420d8bc517422eac2d684030fb642f43f687c9101e433c5c4840512ce2ecc2668128880b00cc5e288db093e12bc5d98129820604a44058b9a876b0ed40198baf080a10ac65a440580662ebc1da88db1a1e10145f390cf0f9242f4201842319c910160198c33175d0ed646d8d0f0afe340c4af8405196a4e8c3fc87cd076a009c5b4440580662ebc681895f1a1e236c21087f519c900ce46d84050fae340c25b840511b6343c2e28cfd0fae340c35884c1196a20e45f384d10b1215442a693a30ff220545a18c25049a324c36a817f16022c4c01989c890731ac42628cf30ff220545a18c2510720ac41268c92907313143588cf30ff220543fd883128d620e23ebc40511b6343c3eb8cb512ab0fcc5b447d78b8a33f4264928a8c6b040c09445c58b8a32d431a8ce50a66107c68146358b8a32d42a88b5d0fb61fb443389668b8b00ac870440591b610144c785c5005615fc1da87cd0ff24e8c31a841b07e62dba31ac57f0fae0fcc5b145c5931e101446d85c512aa268c20c842519da1ac49d187f90ff620544188b43183e26ec67886710c6a157463682b111e632324ddc5c512aa10644d1946f17c5268e4aa85c5131e101446d89a319d2259c3f587f72746109467649a3883225562e288db080a32c44aa85c51962263c20288db134632f49d187f9102a2d0c60c89bb081a271e2a894e309022bfa4ddc54d087e119c483897900ba2d624d1c5c5138d255665c853312a917164c788db080a15445ae87db0ff24e8c2e28cbd0802020c2a689a3194e14e45958b050d6611942338c89164e241c1268c3d22024cc24d1c5510a9a2bfc588846508ce14f447e8b190d6632241268c3d2202149a2e2c4250aa22d743ed87f927461fb44b3857f1a2e)) (q (ReplayFast.packedGroup 6 0x14cc38e9259270242c48c385fd05de175429ad29d278612e2299c2e5127a0c22285d0690d6641aa27bc6bf0d8a064a279d453163a1b32262c57f0b522034409946c825f00d49c28055025d0e0e05188c68283338c0a083828983496463144bd8c2a4e12250c42709420b2a25cc617270912c693f84b91cfd128625880e50e3a12849c2871d0942191439344b188ca47ea253cc3107e60fc4705407ba8b601ec23f44a188e61854250407b80f61c74a4791610cfa2ed42c2872708e612862ec8abe88ff312472b83e71a9511ee2ca83cb089328ac00f443d9c6e090e1fe8d3c80f701ec7419121011e0b2ca2d859900a6085464e93d3049e099a03dc1f1134a48ec121935f0bfe119403d87210eee48ac393407b848617fc232908d045e53dc234807b134a48ec24187270e321c2412184f3090242fc2ff8465211a4964515935f05ca284418d8bad237a0a14559843d25b645140389319163648c221ed23b134a1204241846d17a206ec1a68449256d090e165807b807216244d2923b24b24d7c2ff8a2b08ca106421286cd00f610f4241916b27aa11ec2ba916f04864234117831b04820a6c8de4243a476090c910447b8b12269491d92590bfe119421286cd00f610f4241916b27aa1c9c2678419084e00e423d8b5b227a08b4986923b175a392c4a7824d15cd11ee2348589134a48ec92c85ff08ca1094366807b087a120c8b593d51dd642fc393870908da4d7c0698a2b00720f2c846822f003e0b945d6831b237a0a145599093067e0d8c1c781bb08931efc3cd82b30226431a21ec4e105f248b203dc5ff084a1064213846524b200e426884f909ea48b40db81c7028240cc846856d282e093403d81bc880f4b14a4f44058afe2f2a201c16514f50f660a58f46878721cc39e9292876b09346c043b3912e52fc487435f89fa113437d434195ee09cc48642d18f161eac909825c852f29449a4424993d609244c68347140109261a6834080ef161c0b2861700ee06d40db82490d3a0a6c1c4801b118646c497d878304a5092612492fa851f044c1a685048493059430b82d1052e0924369933705a2185c32185b525160a3c165424982ca472438b86ef0dda01dc0dc824902ca472438b81ef063d092618d828d212e185c2d88249048215d41e5923a852f0b4430b8ab305360a5c1c4801b0032230c8db824b1d8615b41af940907a50d7e5e1923a85a301dc0da81b70f060594129407780ee487c1688139014a32a203bc0a501760d7c30b81652392094c03b869d048215d41d987170c0a0b2a1d9c31b063e07bc8e6407782ca094c0e3835f0c2e0ecc03b92a70b6a329c32643b3918602f4525435f82ca47241af41658d961b041da89932516190412886170d8e0ecc1108b2d06ca059421a43b5876648ec86583651565059636586c70c2e0a6ca13816487670d94940436f88d610ca1b6c43b0429059600d8417230615a40b242499eda166c1248574800f001c4134367800e47ca0d9c00703650bc6003876a83f3001c37441bf800e21220d8c007100d069e003880483471b1c3608192826309446c34055834e341c9b185870346485c1b78131006a01c494f927504a6150403f85bb0a8e105c2249191238e426c84c92070b36015487f8eda8347341c9b1813106da069c0d680711ece00d42c391d903462a4a0d6d3631a0e069c320929f034e4d8c6838643208618ec320836f026207e4038836704a646dc2da877504961afca1741a7815633120cacbcd292906368bb8d10830f0fd46c8417995662412098c0a30a8e32141b7909882533aa475941018b1a3bc207dce5d0bda397a073c8af079d039638e8641201102662518f7880670b3c8a9402f845e002e85b8912800f001c00583f316e900363a887f70a69002e1f880078982001c0948427025210ac6818551084200346878ce514b642e426240078252039409880e5001604a40c680070065002e0728129013200cc0058007a3ba32d4094802f006649d40038cb918d20bc407d400b801604a401780330aa206540c392750aa60ed465c8cb5197a11342508afe8017002c0948cab084e335a072c6a307e23424094802f00e2039c07280a10379002e00583d90b0503ee094841d0806331a005c00b001b00cc2c281292756109c2678cfc80170f64094800b0942129c0bc800d01f6040421384291979002e005800d8fd61f641ec81290aa2160c213842b1a1e340c2108a5b19c9002e1ec8129006615442a6854f273211ec23c800d0016158c2b083c30fa61f64203817923ba1f3465a4179825204c65ee842717cd0406094803318e204046814129837e171409480330aa2153425e8131139a069c1d9849f035a06c421e85490d5610140bc8be3177a2fe2202c55119462ef464641b1835a17141d88434835b04c42a681a7097a27340d6811512f106b6098854d0b8a1f5c0df8551160a111c0d841a78a9a04c425e89cd0aa22c140df87d70b8a04a40d38447035a05ec0d8cbe107ba2cfa0d3c1a70a6506b63eb854d0aa204c458284470b8a106c1ec8cda834f153425e8131139a04a40bc817b162217141d880330c4a1b9436f860f194e069c595918d103d069e2a681310aa22c143eb81290b8a00ac9df86e70dbe119c2328907164e17cc92d840514c2480464641318fae171409480330c4a4efc3728551035a) (ReplayFast.packedGroup 6 0x109420c811f1cc201b471e8e631cb214542d6849f0e6e388402081e92242477470c8025029203e405a843914b651243ef806f0eae389c08e824d171502d630b83cf00320a6418a923a80db39742128e630832396428a928b093e0a6c7238d4b0e6e388402081e91c6e448410d8bbb064e2e0421c87ef0fd60f341e787350f6e1f642b6858b002e102494a81fb03fa11f405a806d1c4e46641648e69049a092c3f391dd1c9e0c841788e190d6e05f41c38356823f398c26784d10aca39a470c8ce71c7a15fc358811e864f2fdc52d407b9cce16246a583f91cba106472c85ad084a398c23f928b093e13a403d86ed0dea1bf433086651fee13c42de8e61049a145472786d316da1924407880b1cd101ee01c829b1c8e352c1fc8e5d083239642128e6308fe01ec945849f0e6e38dc8908a2b0d9a422c1888317175a11ac21c947b078e007c032932d064e0a543ed8e3d0fda2e041b78e608d9b0dec67193c886df133c2688ce685432a44515936c8537352c14d83f91cb90a6e2c4803922420b94117928b029a215420c842505ca38dc1b7829b28020a3443c846b0402440411d86d70a76253a14dce631296320488c848722a2049c14d8e19054238f21b7c419084a0b9466586cd06de3b5443c92af129d21560768467211a11fa351c6250cea1a8a2d5c5ab00223072424cd6301aa3862422cd45154d18d631a8e8e8913122476c4843a7061a121aac98906a920f648c8a568fe708dca29451da4be068a22ac4550fe6147211ac5af250608d44074839872a06f2403d285100d13162629022861b381418640a3814601c2413c32b02b21a44595481f856239e240ac651126d203640686f30a0a0a9c74a480d901a3f041588db6901b0a94a8e4807951e0d14543442f888e10d2101c01f04064822183c307085d1b9e1a386e68d4b1a945cf480586a648623b4c0110ed120060118fc2875700441d547f78056228231ac583124d13362668634843f006c10f412f89a604ba3fac543235501f603e895a8faf07ac87340e3802a038a311c34f0c45187e01a861e82d705ac8f8476183ca3bea217c1dd0ec110b61728e3a87670ecc2318f868153116c47c840d01520edc21640a9881a44649379483077202a421747d38d9e18fc9c447cd8042334a3ccd26721e51e0e03885048eef17440ee8801110a1f0c1f2944e89470fe46d141c983923e842518f8a8ed711ac47c85f285bb42dc16e4751a91a3b4238cc8a5140209fc5044707838e3ae237dd1eb05951bbe94b82ca8d532c5413f8ae28c272bac13f8b20887f119c21f43db87b636ca198c71f26f60e7c1108331111917e60958055245115ce2b3856f0cbe54aa06cc0d908d513ae0109378875f16d41d7439782121392169c691050e0d241944105a79a00860f280a50bf2439465490eb017602e43098021073a510c375831d020a023c10a82cf1535041605290e50bf232a487580b90c263abc010cca921d6439405c86130176338c0f28469019a09341ae839706d20084275810505a621b4189801503ea159c01d9310804344842b68569042a00ec88481f5011e00845a08c8b11be30bc61a93d7255a17b439e90bb13722e32275d0e5017643ac6718573072e0d7459b84690dde19849b88a5907a21ddc275867d196e131c35446efa2421ba68bf82ca8ae7448418e85730595184e59b8469062e067c03992bb223e184c42a839725f1041608280bd117d1b9e0a9920e8dcb27a4a7e46dfa80a381206cd47b01b11b1e30b81650c9d0f0601187250e7a0f0409546a38d06304a0d8c7d50361183e26b92708a271614289412f8206185409746018b0e542a2f9cf9d07fa36722f0cd5f242912a624f92ef224e12a22e2c12b1236115a2c6c64b225e1bca2c1c2ad05561bca2bec4cf25150626440891b04fe247a09cc189031e04e22b0c98100ba24422abd38d2721039e22680e686db0db404745518612413c177453d8032452a09dc13b1b9d13b601480251a81131681086b12039126e9f290da88e3163c26243c3805205ec1e1445788e2115c74e849b084a3a62238ce7b08e2384c75084571d3a14f475284191d3601ac2d6928b1aae2cf439e8747217a206447d883709da3a7a2a7c02317bd11c6238853d9d32126e1f98d5688e3115c2138e9c88af0fe46ab443ba3fe329210bc62f0de5084e33c81a30c76190489f40d184360344383839f26f60d7464140d18a7a086c0478211042603441b5871f08760d74a7240d18a7a023c10d90a50426178438f839d0372115c888843b0ace0844600854f0832106c2068bd903ea44248c08f07002a095488e86d50c86126c43480d08427086c047853d04221c7c600854f042e084c0088019199e09542f29101133611c423384190836103452a84e70aae1e5c068447187360cfc238454f8a7a1c7c300454d8426023a068c0d113dd14f638f821b0a7a4e0404785fd230e084c2ea8707073e161c1d793c3294114f610d853d011e1534846912119ed1536189944304a21e622a3c265049a4fda29ec21b0e3e14cc890857d011d14ce669846a851b151c29e82e5127a4d7c4a7828d0a6646e41b1823f246114ce172893d0a7a253c9e385fe851b0b94299853d0a8e24f44a790d324b22e9c0f785ff003e0a3423294708a8f14f491d4541a81a3df229ec2e5098114ce172893d00aa))) (q (q (ReplayFast.packedGroup 6 0xbba174c2e90cc6119c5f8930322422e9c1c7868323ba50149bc8419251600e4a3e93c30d4a4a1c1b8886e85d3119c2a7408b88ce022c172852f05d2253c2a7cbf126190ba6297808b05ca109c233846903ca14cc8758ce301d21bb405d854f09f62fc410cc2e5043208bc174454fa47614be04582e50d06477466e9133084a109c20c8ca90a4a41240e18c810a173b5494543d993961f64640852f0a0e2c7a045d121084a109c20c850b008a477410d80cd1b923fbc7248ffd08ae01ac011817b01161d0c39f87530d0e303c1ec902d00c5142e0cf8dc907fa4002252c1e1198602840e0819a86b71694741413d803204f445740eda6ea4fc2004c0ed07d6153c8ee835b00121a0c238c22f1d050d6e00491dd2516127c26b84d1018e0c3c1ad8f191e2e3c5478886710afe1824484882b105a1ca440985f30bda30a21add1dd2516135c063830f224247740cf928b09ae134406380370b1217fc0388253133216ec03f80db0daa17cc1ad8dff1bf637e46fe931b0ce211c21adc5f307fa0f9c8338e5d20a605fc06a936d113a53ac385430f970a142a004c7372516477461980091bfe0ff4837400989ae002483383fd1bf100268ee867709a2135c24f80090d6a1ac481040098be60c3c6e98fd72036393460a814d0c12008c1ad88310e761d14031800916790d6e484901e861f17cc1878e431fe2117c0bf860900061d0c40d89091fe50c3e15683850aba20cc3d487b7061e0d6c0a686d081db0fac25280ed0e6e477433b40ed81da1cdc36c40ed8e6e1b6c26884d7093e477412682510bfe1aa42f980ed07fa158407d906f21823fca36dd1dd13611b668ee8682894b0fac8ee824d04a251bc2f985ff094a1b646fd806d20da3d344dc80690f0e1d1459e46d98be61b6411a83fd1bf91b661fe8d88894b3c5478c8f111e2e3b9433885ed094a18244328b1509ae3c4a354cdc11bfa37fc6fc8df71b1219d45a9454f909a0faa27cc035179911de943847708890ece73e83b2897f15e42a742a3a94e0abc1518e78897b38547358ebf1cea345475e43c3937a044c54643c1a22606ea1d9c075141626b21c7c31504121b7a079c6bf0d3a1b040798434869711a497f43078c5e12f4379427384e6290c90282731591085e08c8216813f027c82084bf1d6d09b64f9846904d90b4e45980bf117d02a605483b2856b00dca3793870f3e13e49ad93ea856704ac39a428b8be6178443c425d8d6e270209cc1b30f1e0972028c13900a22b02137c9b30695045696f8115023226a2114c14908ad076646789cf296e1994a5c415788ce105a099c0eb1b01043e2678dc301bf03e41e14067814a11aa02bc05700aa076202bc973021e0604571838f27ba2c640ec816f159a23f43548b1508c6043454c83910f761eac4308863060e285402b81ab016202cc1698a5715fe4abc55b405787221eec3d587c30e9a1a440ef80df01c2008c02b813305120f041378067065504ce925828b02ae09ba087ca9903022b8c47e86a9071e2b3458c83910f761eac3e1874d27ba07640b781df10c62c540558133022e043c1148c6f05522c44925828b0a7e06ac15980df01c2015c13742b388b65214a49422985fa0e443de882f0f7e1e6c3be86910e2a1ae42948be9056a0a141438ab70cc608a451f413385fa0e443df879b0efa1d6c22b82b3050e1b6455b8133062a1b8450a46d9850a0a1c55b866304530c541718a1503ee016c11441d9962a23f40c08ae3071e2b344e28a9903b22adc4b9812b05fa044c22b8315142a118c18341d983b225ca293d39303450e3e58a818115c623f4354838f14ae2a6405884630e2a517c4b9438f91fa060435491e90ed506061c784fe819f033c0c0438f997e04ac47e897305ee2c544e28a9902260e3c22b8b9105d6285455b87a1081607dc52b852700ba118c643438f82260c5c50a87eb00b6354a166c12b123e115a0ecc15305fa07641a68135050e0b341c786d90db61ebc37345f78db21b8c2fb47eb81a20872258cd2907ad031e83284b08187031c16a80c315811f665af897e8eaf4254879473594320d5437946d19a8e05fc6fc46cd99c629622c6c6ab0b190bd64a582f514f919961a9894285ef0bdc66c45e38e2e50ea258cdd307fa407a228c71f10850f7693f84b11f150f6e1ed83dd07ea3f2a1eaccad1a390016002845107a9114e210842708a5177e495850d142916561f88d5a8b170dac83a456580221d4229ec5df0e9e178c9e1452183661ec2204c1e1038202e405d8ac1033503ee98d80d501f508360088017041a466a14bc6d1052e502a139c8b7148e09cc4744407a1fe1c6c87a43c79106118c4bd409981323dc21c3c1530d22001a1b7c8e727b609dc57d4357a34608ec20343278d063a0a178c4691246261c08989f28467262411942c98272333a14dc3cd079e15bc29e411f8a8616548ac8647023e119c1e8908d002208bc0fa411fa2b21654a6286fd023e02fc9fe411f823e02d4693908d1dd9047e91d86ed0cda4cba05ac469219901ee7fb80db1456120ca44406da516162414d8e470e6e00e423f806d258a168c9b680db08f62e72036ce670536391c6a583f91cba106472c85ad084a398c23f928b0e6e38840f4807b023e39840368e690afe1ac423e85c90b16203c29083cc80db0a6c723847f1a960f9c1fc928b1cba) (ReplayFast.packedGroup 6 0x504184807b134a047c7f0406781c600840a0830900f648bc03380bd01c600840a083091a0e03bc03d81790c7e191c28e925f2952317407690a51fc107965108249265505e6010846902560b342e2821d08ae09ec119406781de019c0d1814101de269432380e32212038c01081410612341c052854305d1019e0a080e31a0e03bc0bc806700420c24178845709a64fac01a93871589019e0a080e300420c240fc80ef028205e403d846900ce329c2278b4082f311a423392f68283341c077864301c6008403d84692606198c33082ef059a1714021827b245d04fe0a084fa81c7119c03d80e3045d03be07782e5027e04ec0bc805500f6150c9ae81e522b213941b292c8827f05e40778055004204fc4a7417981de0b9401081790432178c4a7421982f2416407782e50cfe05e482c80ef00aa04ac172802100f60c2417f813b05be2104559849917fe0864a3a417981de015409582e5004201ec1b282d1129e0bfc09d817922b24b243cb417981de0084168894f05ca0c242e6813b05fe0d9402a812b00f605e4336850082f3209416f844302f10b4616886c301de0b94010874f1d8620943308fdc85a31c5c07782e5207508665d390d303de124a077c07b00aa03bc0e993f903cb01ec01a87f481df00844928717033e01542348d0d027e079448e8969129625ec495897301de25e20f2c02100aa24940f28b45033e04fc0d3812b0a0a1c5c686846904320b42077c27b01dd0b465108a0d13e228544c88a1f140a1c54296896484331bcc05286ab00f603340308d391aca356c015857f177209346a8413f8e2e01ec23380a50a861b249f584e6827704fc09d41f980f6112c7f041e586ca549a0e9c12b08ae069e08a82e681d314e45934021814a0084074813380f60b2a074c1e519c632a43a080e909d64234238410597e24a5a074c08f0436079401081050f9a1bb41288ce3195243ac3b082df1172159c2b7835d19de07d2071d08d059502de8468fe0811737246dd81331a7d020651d808080f74a2c0718425084e01ec6a483fd1cc501ee1c180e3011601ec0108425084e106405b84cf0c8603a48a8928706e2393c1fe8d4081d3109c36683d881c70e0c045807b004210942138419016e477433d864301d2038c4e583d902fe05ec8a8872e81d3022c05b863d099e01ec33d80210c4a0edc1728425084e1064233845b08d203a407193a513961c3c1a887e50f7a20bca2686b90d121dd428f913f160a25e4593832b14c103a604580b70c8601ec33d84270fb2038e6719234816f01ec0cf9120816b16b4a238c22811701ec045802129ed022e01084cf124901ee213846708d201ec0f2853326f203a4376923b134a02e405d8a2b18d501ee045821908ce02d44b58bf1261a4a2c9d2845b08d2141c5818b21065601ec2208a5c8117086423380b512d64e945f8930d2516494c3ec870f076e0ee40458425084e106423480cd12e225ec4bb85bf077e02dc7208fe91e6a36f49a18d050882008c45686b70d5a0a140fb834b12720e3416887ba816b4a2c05a90bf03a64e9205ac3b7077201ec10c84270832119c05a8971034e48ec4be80e32066489492881f90cce24e20fcc46912f616842e7845b04ea22146618808834f11a44bd871508ce25c42e7895706e601ec10c808b08b6494c0e9897f12ee0efc32d8441069624e48cc87e70fc61f140fc86af21a102d62348507034e02d40e98b20834f08642888507071e077403d808b084a109c20c845b04061f0c3dd87d5065614941a185cf034e494c0e987d886870edc1dc8219084e1064233845b24760d0c81992250ccd149651e8abd088314f4891438f88ce2c240e98b02834f170438a837306560e3c0d386570cb21494358852f218a36fc1f384408a5f3ce48ee8a808a4b39147f68f37074a214a1c7c6ad0d1e3fb4a3c8f3684074ca419f825283a701ec2138419077240cc52c84cf0d0501ee10c846708b611a405b81d300f6143457f816306562c5203dc219016e01ec0e9846704620e3c2838425084e116c23483b9076e32a4671838324a6080c97a848f0fca1eec3d58525234a09d456a8b21047e09049b8922508f615d2292ca5d235a29648308a60840718e410184d114b10e3e233845b016a0d0e2888b0914d20cae13a87768407141c5818a5d0eee2c820e9c0b7043242fc2868ae324a64e9421284271952338c1c191ad14b226f426892452206115a03dc0b7084e119c12a8ce300f6074c85f93a526e2143484681630a7a4fc203dc25508d202d42868507047a08ec0b18b2107720edc9b8908d00f5074e21380bd01d2074c6548cc304aa02dc10c842508321444286850702c60ee411c832b04061eac3dd8b4526510cae13d85c6840708ec11c82310a5e0cac0dd89cb04062642195c34302a60564195838f0d121492297cad7140e2b44101c53d262e080a1c7cad31652054c9298826816f08c410c8425084e1064233846912d225c44bd80b725a208e46578ca903a6258448e834302a64ca43dd87ab06560564344852512f102de234897b12d2116c1a58939016e1e3c3c587d5103a46641f2885a85d3232c0dd4219871e0ba4213846719c608bc846821926f24dc47ee4219871e08bc297842719c632a4174894f03ca1dcc10c923a8a5f109c875838f05d2253c05e868328c24a2a1c7c2e91152)) (q (ReplayFast.packedGroup 6 0x744661807b01ce0b2a046c065014a01dc0f085451952338c0c98093141e1a8401a8519011a48ea049c07700ca029429f8ca919c6074449d806700f644741e882ca80ef019420d80bd0042019c066807701da024c234811f25ce02f4033809308d20084066807701da047c24792f506963e0ca39850508ce019429491d70a1a055407180e9095d047e03d82391a52322a05ec06500f6033403b811f0a7202f4010880900ce11a4577947315ea2a344de8af9100a1c343af91850fe2189428d846d09c5047e03280cd00ee008403380ed0a9205ac5718a8d060e2be2076c371250e141205ec02112d101de0498021017a01dc076827b14f224aa076c469148102f623480ed017a2902076c02100ed02f60108067017a024c13a80ed08ce047c071c07b059642341bd822f049a189417280e2823f01ec98a40eda5e20672071c27500422024052846904061efc3cd92f5146a2a0c1a540bd81c6029467180bd03e231fc912936d0265038e0498065014a32a4033802100f611a42a4891b123e119c13d8275107a058c05e823303e231fc2b7848d182e0a6c16540cd88ce04ac01a81271456333c03d83cf0595024e03d8b2280cb029403d843501c602946548ce300ce008403281e1198624ec0cd925703a202e42048417006a007c753947f19322694046c067270a4cea032c0e3014a32a46718067004201942b3856b011a07c4049825306e203b408f874f287a448c19e8ce1027e055c7c780cd05c104fe00b91f909dd047e05280e300ca159c04681f10126094c076802100ce0dc40f9809108ce04fc00b83d1023e0b3c10a926302cd047e9f585a3023d04fe010809100ce094c1b885671952338c03d8469082e342c80a8ce10212152c00f9307079a2c8c263813b97320872076c021124a01ec184806704a60dc42b3923b134a119c8958417002e0f447f0409380ca02340f8856b0ace0294671807b087e024c91d89a50902139492a84fd06be333c95392cb26aa111c7df4093849a10fc033802100f6024c37b86a7254e4a1c09d4093849a10fc04680a51952338c033802100f6148c0498bfd250e2acc076813ba7e203be9658c0481db0084130874f05c60242049c0a51952093403f806503e2038c033802100f64be40498ce1019b105408f4093811e03ba046c58700cb038c0528067004211a4076806500fe10fc0468093019a04ec7c782ef027e0dc494381419ec24a840f2413f9952019c010813e8277038c0528ce3194a0b84670820f0b32047a066c0670ade192421f807f004201ec33d8319019a023c12680ef92524c52066c593041e43c412540938ade019c32480e3014a32a467180211162024c077408d80ca10fc03f80ed0ade038c0528ca919c6019c01080cd11620234077c24b1f1e04fa066c0ed00f603342cc82ca819b0084076806500fe10fc06680910ade038c0528ce300f6230ca7082e3049603bc92a40cd8ade038c0528ca900ce00840668f8f0276230c125813f8d4e4bb49e2413b80f6008417780670b264604423837101e74a1c7ea40cd81c602946718067004211a465282e119c2083c125832d076609b44c382f11196160c282406581da15bc0528ce300ce0084129866706e2019492a8d0b1f1e4c6423380cd011a03cc5f8811f804201ec64582f1168103ce98c807b01df04245e790ef173203ca066c46701da15bc05282530042019c1b880651a163e3c671807b0c9e192426386e901270c54a7d408d833e53ea032c0e302ae004c0fa8065033e01ec8a289b080cb02940718157002607d410d93eb00360194010806704a60dc419080ed0ade199c03d80cd0c9e127c077849d027e4b2c591945b011a12f48f38092811b01eca2d802108d203343da808d0e8e1f4408f817b25e9047e0e187c7146e3d0a077c07b09bd03b607180a51952019c010857501da1854a58843f225a094a076c0e3014a15d46548067004201ec07690a9087e094c1b88d1f23fe279a076c0e3014a04ac2ba8ca900ce008403d80ef0276094c1b88d1f23fe05ac3cb852b153203b408f8f68827715d4077812b1952019c010824d07660504943813a828304ac350833923fe05ac07640ef9952019c010819f01de093409d92870d42499c19c413b8256069c28240ef84a61e641b840e3814a019c010807b08d215b42b4857101c603bc2d985bb0e4619ec333819f21de07d488480111732537c079c08f142903be03d843481c7029403d8435014a15c40718321048232a49f691df06c64c642b8806700f6119c20980ef01e612a43c084e70a562a6408fcfad055e3a12079d22909be53644b58cd481df019c03d80ef24522394a6c40ef80f6139c076c02100f62ffc3cb84ae81c715c42b480e3116215b40528ca919c6019c01080ed04a60dc40f08cc3033607442048b77270a1ccc1bd40ed814a01ec53640e38ad244242b480a500ce008403d84a503ea038c1b884350b76094a071c015002215c42b4856d014a32a4671824127da199c8fc829880ef0f0c4b4406780ce03bc03b807b01c60b2c23480ed249a113c2da80a5086a1b2c12940ed80ce03bc03b807b01c61dd405280f281c703bc03b863b0c82019c01085e70cce44fc076831880ef0084033831f063603bc03b80e302764a92071c02100ce03bc18d807700f619b41658467237d019e03380e30042) (ReplayFast.packedGroup 6 0x23604682d286f70dec183892c868714441a14095935e275c4d58095136905e60b584b0811b02340bc40a5811a02921dfc08d10f902a604680a884e7023413943b3811a11da145c08d0515076604681d885ef023417b4057811a015a0c0c08d03010ebe04683c686df02341b743ad811a1daa049c08d01250e4e046871881b3023406c438f811a155a0c4c08d03110d060468340871b023468e438b811a188a1c1c08d11ed0dee046890a86e702341c9436d811a35ba0f6c08d03d90d7e04688e086af0234a07434b811a293a1a1c08d10f50cf6046899e867302346d740cb811a032a196c08d0d310cae04687e0864f0234222430f811a27ba183c08d13290bee0468c4a85e3023446441cb811a072a174c08d134d0b9e04688f485c7023443b42e1811a2b9216fc08d11690b6e04688d685a7023452f42d1811a221a167c08d21150b3604688f88587023486041e7811a079a14dc08d11a10a6604688d2852f02344444293811a229a13ac08d11c5098e04688c0849702344864249811a240a119c08d1129088e0468900843302344554215811a23f2107c08d1105080e046891483ff023446c41f9811a224a0f9c08d11310796046889083c3023444741d1811a226a0e2c08d112d070e04688f0833f0234487419d811a23ba01dc3750075066e38e872682f30a5c45d827302361bfa010cddb1b2a038c2f6857902f237340108d41018e109420c8dd71ba216b486e880f102e42f43a288fb1baa51bc282916509da4a4a0bcc3b1262901c62618ba88043031c6ed802100e2038c1278d951b0617b428280c70852109c6eb8dcd0986535c746416b804211aa0aacccb0b1604c47cf836b237606d49af94530bfe094c99e85d70fa6161c21283af24460554009801703ea0df43a84167a6be0db20b1c2fb1d0504c609884290bfd04c6098945282c30f6c7e48fc507d236b20abc54309e505568ec864b229e092a0a0c41f1b7d04fe7d78fb10d623ea2099c26312e62ab41758a8a81ff340461140f38bd649e2077c3fd01c74c540718083205e031c0468dd9084a40a407f81a11d5603bc81886d50d6203cc44e40ef81de3f6c07180c7084a40a420c901701fe141408f9025099e144c5da867b0da61a5c00a91a0823f12b406f40ff9efa031c20c9017084a40a40718dd9004640bc06a813281c7031c727841d018e038c213900c81c7093c063808d08521e0c8148f3d1efa03bc7ed902f005a130c3e387cb10261f2485d8581202e031c07187952062095c5318f0281df4c5407785051bb2051c01280c7011a40bc213928b1c9e109420c925d20522e2c80b885710b221d42d6805901fe409426790310daa1ac449040ff80d603e48f088fa81df0b9407f902f1bb202340388e4f0046031c7be822f01aa047c8148133202e10640774133811a01c472785ad184602d43a39025103204bc41b9030823f02340388e4f018e047c212900c823f376406383b10836405c4008439187d03fe17280ff04463df207fd18f05ca0c9a079c0d51ef903a62dc928a81c710a420e9029202e4b3481740cd8866132421840bf861e131205ec585080502ee8ec8916817308b42d540a782c2131c1d681b7014d0296903876a800f02c40df80070f220b0c3ff40a19bc24bac1fa9034813b1cc46f483e51bf5024e46e84631575024600c931707a5023601092fa80f742d491d4077806a0652033cccb06d6445412981b904ce00c452a934e80cb07bc0f8820106ad00ee0a981b2804300ec37e86f500ce008403b809300f6024404680a500ca211c0b38035024e442407f80fd146615a497692f8811b0234048c07700761bf437a86ed00ce1ff42c3866103ea0044428808f12a501ee03b803b0dfa1bb4033807b0ffa161c3318bd880f7024c670807700761bf4376802100f60194331809105de17ec22b884705e248ba032c06500f6138c4d2409380761bb423481e1198632bc05c80bb013a024c27c8a0f017a0b4a049c0770076008404986bd1249027666180bb0172028465481e10076019c308815b2709024e0f08077195e00ec37686f5014232a443f8021085a11a466180bf017602e4671816f00ca01ec0498035013a30ec1268e2d02b60872049c1f51b0a15a497c819717f6487203bc03b0dea1bb403d8077033e0dec0ff80cd03c202846578ca901260e2a066c11f007601dc0cf837b00f6033407180e908ae03cc7f38fe51f6e20fc6dd411f80761bd43768077033e07fc1bd81f10c360b6c3c288b1256103ce01d86f50dda01dc0cf81ff03e21bf4033802101e60cfc94381c5066e093c65440f3807601dc1bd819f019a038c07982511b7103ce01d86f500ce008465492ed1b7103a601d81ef03e201dc1bd86f50dda067c0ff80cd01c6019c010807b19c2049c07f92ed052603ca071c02100f6024c4a740cd80ee067c341407783e200ec37e86ed00ce01ec30887fd00ee22c433186ef045d02f6331866d247502960108067250e0dc4234892506120502049c66d0df5023601d80210cc6024434140778cf2447a032c03b0dea1bb403d82cb08ce13c4237403b814a32a4671807703a224ec03d803b178e0b2a01dc07700ca14fc2a28067004211a4046872301262ffc03b8065014a07842a28ca919c6074449d8067004204cc846803b248e32dc0488572812701dc0528ca919c6)))) (q (q (q (ReplayFast.packedGroup 6 0x36a41908dc302120ea2147c45b009208846198432844300840248dc507e236ec6e4845b084234fc6e385eb0441060625b8536828300846e582b11b9201246e2845b1a7e117c41d404987e236ec0a083f11b7610ac69f804908ae00a46e48dc70bd615e422d845f282501261f88dbb03020124010418187e236ec6e3842b1a7e06046e4408b8b0e34fc6e2812f0c2a115c0bd828f1b76130c045843522ba16647f0428f9a7e04bc22b817b005215e46c985ed2486126c6df8d8108320934063822188be2ce2087cdc12516109424f8d3f0442115c2c781e90af2371420c8dbf051e043c6e5428f9b8a05ec01494bb182211f41098fb30042370c6d488f31b0108862c781e9084a371494584db09a2372c6e1847d034710646df41818b12107c6df806b18f6205c3a287550c1e115a0b0d1eb011e08bc51141338bba16f208ac0551daa04ac08a80110e2e343428580110e2e200c8b98495108225ca08ad1611daa143402b40e5831204ea021cda70562354a009c0112676302a008c6432516190400881f5220e039402181330e2e004c0c08d870da644cc52a811502c2093c13240138c86015409586410022093412886c103ea441c0728043026618ec00981a3227e0452009c6fd0cc24e0c33c85bd045e10dc45e82ca8023004401c80130cbe19841e982ca8027004c293803100720394021815582d610da009c039002600c402187170da610dc21a94ad088e0b2a08ac76307b9010e02186cb0c86015409585050266015408a4043826614344a58155069a010c4b4850d0265055602a8643271d010e31d864102aa1bf432180552a560c5c02189910c7619040aa8c67227e1bf4321952b062e4b3c0474043868e0554633863b0c8244fc37e86432a560c5c96780431d7608840478a068443132c9d493d080870554633863b0c8244fc37e86432a560c5c967808f0085055636586bf0eea055438b839a832701545a2418180aa190c09541558c821afc38b86cb00aa064c5a2413383021c5c147864302aa08840998181051e1dd402a864303a50a3e321863b0c8245ac02b41938442064c4cb8241270506063218a990d82190c0aa8055051d05560aa8180851f2b8c4e2812b051e25ca178c3ad0a8a10ba177d31d0531013e183804e85cf0fe439842e3893e1632002c1c1000905960b2951e85ab0b94351404d838e0132162c0170ed10a4e00c83aa84eb00cc173426da3de461a124c4430195006e00d848a84270aa461c41d58c260922073c1d51a5d013602680e6841b0ec462d417182fa05c20ffc16b084e106416a8458832b0fbc1f682b1188d063618a806482730de416282c7027105e6169848f0c564ba20b4c463038504a60948eac82cf10340b4415b8bca4b820a5c2f1077e0bf417581fe827733ec1e68e86824346a48e8838927fd0466065910102f1034606a8e4681970304890808f018b105416540c19d0600ce01980c11f06034406540c182320934128819500660b8409d812100aa0e0c890917304ca099c0e081b901820314165859705c6056c10e8ea7042d0466019819502420464170813b224245cc0a5825318ba0994051854b07a1052e0198195024201541c1818d0296059a0c6c13b02424cec3d3413b806606540908055070644843008587059604ec0a5818d049a34a20c6c16704a5052e170880706920d3c1c9827d04e904ee11c836318b904860ca9121023200cc090813b02c20b2c0a58d2882c319e432e82130c8244fc129877509ee08ec11e82cb0d3646ca09dc13b267645cc0c687171d8605820c6d173267604ec0ca811906e209343b38265038202e4976413b8242094c11c8033032a4cec605826c8243065408c813b067e1804127950b267645cc60582650a96048209dc601032a00cc0c691210276094498f821d09c6093c018923929b644042429177041904ee273813a831b1c4c8c79121059606540199173052606345ab871702960992149d1732676448416581950066481c88090a504723b0c136420d88520f5a0cac11906261c7c89082cb214a151c08c912105960c4c8529207006603445108cbf18f20d54095816b19f5063633e933b22e619840c6414b847209b208cd12122661a0c08c864502961c7c633840882971a0c08c863d0c8a44fc01982e305c2104c18082ef05fa198c1068293032a542c62b80d502961654424441380660b8c6278457029236ec1f8c3f11b8d046616486830066104c17182e1043a046420b8457006a476c09592b5025a015407e8cb7147e429472944178066104c17082e306020bf4506441385921c7c87d81b9280a319c50b4409a80a1a14785823d27050cae20c86d702d50b2689082ca852f0b3404e404b80962882136c32b06e2059e1ed840882c30934785404fa8320862025c29704fe2632019c71d0bfa45cc9c0871d0bfa17549e185df0e3a515c0b3801124d617fc250945726be1c740b385fd0baa023c027804b082600cc16480d104da105489081608593006400b80110592049c12994a525f1058667f81610552322a209c71d0bfa17549c09457082649648588d370a69104e9c094570a9910265109121049a038c2f6900f07ea00821edc021044e038a0e6c1cd08ad0f664b4827f041d065601a91f5003606521e8c65526290f368c485f2878f046c282425f84be31fa1e1cd8712a1) (ReplayFast.packedGroup 6 0xc6c14887068003018c000810f1b49000606a80d300ee018c01580010b1e01241168e1e809300ac024822d01e90126015858f0af217fc2f4859f045a16249458d6b1de611940388023282601744be40018202018c03b80d301aa000402483bd0282008c118802b0af24d7c2ff85e90b124a2c1298465084a055c86d849b101e05bc85d8c0906420dc4390839508de1c9c243816c828316bc01585790bfe116c10d85e9168e366c1d290dd0fae203c4088607045a162485d90bd0e521c9c6b59105181a227c2d4870904b21a4c8cc865303610126118802b0af249649af85e902820e8c0244141846200ac2bc925926be17a47c983a500931f5c303822d0b1237bc8b7400180c625b4080802b0af20354069807700c617fc22d821b0bd20ef40878d9b1afe08b46b5824d084a43740108da1101e1adc59c817f0ee22ef4059924300920002087c3fd005504060318243005503d62c7810081ab17fc20c80d380c62c8a03bc22f00c617fca0e896c80c701dc2ff82cb01a60df411b806301aa08bc94b820903e242140a190cb08764b2c35240d581a60df40318077005603546be867100d503561be831b219608dca29933281a701dc165926122e617642c3810e816b093482240778bfe00ac03b822f08ca4234260837d1b3202861fe801c80ef49642ff807724c24e04232916122e617545da93c3245a13fa03bc2370bfa269492c923b14561fcc1be802b26be17fc212841907720edc069923b07fa08b418d94f721be4c34a378ab30d4a45c41e585b109260d8c0dd87ad02ea362c11a8d7680e3066c31e91fa80d70d04534406982f61ac410940638a1253fc17d40498ba646649a3825a808b0ff41f28dea805730dc2ff8049008a00ac117908d00c63f8446f81311866094421480ab1916038c05082ab1729018e213806c809300ac117908d0bfe011401582cb08321094945925912da055c631837d00c600746f98e07051a01a4024893306e219d48a889d080c703541f382d11fd5012601580e31ff205fc1c2825c808b00ac1178e0b07ce17fca0e9056805700ac7e9802b00da0114705804500c601ac024802b0bd208b46d18e071af201a470686b128da24d44078515217638044dc946f1b1a358c1268c1101c501a694591dd099e358c08f8e0080c700ac2ff84191be50116024802b043617a411685890bfe00e420c83bb00d201148ee84cf00c63c347cb807720b9018e038806301aa3ea4743811f1f45018e0118c230e7e1a1c03181491dae02d47694071804601640208f1d016a3c6a034c5e9005617fc20c822d004601a402c80411e1a3c845178f2280d301a401585ff083208b402480f51e1a01c478e40698056162401c83bb02ae01247d7806920f6420406a824d01c61ad40cf40f5805617fc20c8023009217a407a905d1f52101483e40f5805617fc20c821b0bd201c47cb807781aa4f7c59c80771e9101c601585ff0b1200e41dd81570bd210649af80230092086c038851f01ea490ca09816f299d03d6011857f194241e406a80b480e301ac011946f00e215fc65086f3167a03540a4873880e3008c921941301aa444a024cc1b00574d7c2f4802b0bfe128420e8429015604c41168c33049e094484380e30092022c1be86f11f2e368c74393650b5a009c038408ba50e0cdc03984e713e901268268f8d208e3c2475e8f450d6e2682015c21b0bd20124015904d1caa40f41d2806b045a378c9af8f8d1e12008c06a8b3d03d20104a0993df0e7a1cfc3a3855916ce3d143b887250f2620640fd81fd049a03d4141855b04aa0aec07186ab071642749a882da805701240f885e908621194a2d8b0f0056050464b808a82830b2c591849f028212ec6be4141821e1fcc325410fa4c23b1c0cd408b87e637ca024c0491646129c2ff841b28b6022c2f4802b049a038c1f98e070d6e12d43b6408b8bd2378c72a904701aa2ce403bc24d01c5012659184a70bd217fc20d821b045a01dc7848de30092395203bc0771cc63d4470380d50fed01dea2d802b00ee12d4746407787e63632034ce671f5e086c2f48f55045a01a47058f21167a035412b82810e7d0126a638f4480530f9c703401d9b92000e0018dc107e236ec03b814108ae0fc46dd80031b8201246df80291b86047c00e402980060fc46dd80830052372c6e3810f1ada3704212808a805301246df814108ae00a40018dc107e236ec2bf8c11004210946e294bb02f63ecc1da414187e236ec0018dc103460fc46dd80031b8210946e28c331a7e16b40a08dcb030236a47e684d11b861c0441b418187e236ec2c480031b8210946e281411b9612dc2d68c331a7e4ebc6e18bf711f505061f891dd1b7501de2138d3e8093000c6e083f1083236ea00ec4251b89000e001824d0281000e1f88dbb1b923604024845b0b12060422b8c331a7e44846c9845f043617bc9ef9361086635b412a8dc7003a0f8440b8dbd0e8a4a5c02980030cd605bc9f58076830301246e283f11b7606046df8221102e1d1414784211a7d0a3e0bd802924f908866e4801d1b8d06060a0804908b610041288432828301246e28dc900421adc1108dcb0afe0a3c0a084571b0205f45bd88170ff606020a0c221051e115c127814084430884024845b08660c041278d80860337240248dc5004208846df8dc70af21adc1918b552166)) (q (ReplayFast.packedGroup 6 0x10ac85340b780020eba057c001075901ce000802d03e200ac127803104a230cc05784cf016e4404166816b00e618f48ba884b280e0814696809c80e7019c0f88073048a520411682010bc2253c26e8fd6816f02bc01584cf005a00c412880b72882092488f82f90c22039419980010842071c213877926ce0a5a072c001005a0944057802b016e510488f9225067102de0008c3301c902be00080af005a094461980b728820396169848f25fe199405592f481ab0d2413940b7800210ac0158c3309c202bc19c84850906120405b40bf80024d2c14c40b7800210ac01681f10062094461980ab0842109ca4182cd175a1eb48358ec905624072057c251049e00b488081f1005600c461980af290208b431a842b0002109c5548b65017d02be000802d049e0a4c128806703e200c4213809b0156007c694810707c60ecc943820513fd00b6890802d049e01260008118805b000430080af005a30cc1288e7d0172023c51080b70be64484015842909cd00b6890860105ae011c015849f049e30cc01686f30d66009e73885af1cfe03940138d52805b180405782d7008e00ac24f824f04a203540248f331f2216040168e8d0f8e1f243e590bb217a204c0558429084617cc7cd914308c22d840e240e58b020392024c00104a2093c0158601015e0b5c06a80470d66012479485af0852108c40585f31f0a203c3ee845c8093011c30080af05ae1acc128824f005603543e785af0b5a012206ac04701aa158c2d78f291e663cb4016872c81ab30cc2728075008e127c06a8f9101ef160401680e5a1ae1f1a06ac0470afe1f3c7c5817d0b9220643db8b9706b102be3008251186602bc062c937102a207c6db40af8c020944015849f049e0e3ca83408d811a3da204fc40f075902367b084571eae3d8c07b8b50809700041e483ac805702ac000804b0056161c127803104a230cc0578505018a004c04f864d0c2a185c06a8a55188a023206ac001272a0622062c02b006249ac000802b04a230cc05785050096192ca208188815f00ac0188251015e49ac3258c4d28824a1a057c02b006249ac0008251049e00ac04f8013009630cc057808d8492023438d80ba815f0004128802b0026093c04f804b1866019c979810f1b0e10a4072409f8026161c057404ba5162c8a015c2510056012c04f80c500ea2c62062c2510056012c61984290be6000458a80b71531027e00989a480974a2c619910d00570004127803104a230cc055804b0202048401594410312035407682930c6e2d2ca1e833a805704846198251049e02ac0258101018a0004619809f084e10a43cb812914de1874a1f81310bda2a9401589b6826330c41068488813f30cc04f8421085612cc3198adf24d904866198251049e02ac0258101018a1b542158429013d043e000806704ca06241168201129e115a080c1010026000408086cf021e019c132818905fe08b422b410f80022c5452b8277042904060008973162a04040338a5704ee08cc111866505350406000818910e21412033d1d1045a4ffa025c0010156093c1288c33019600cca85804b0ad647448d4812100ce0acc1ed8101162a0c3c13e89b70ca2072c6db410198664484062809f186644842148b988097000413a821d05c218b4379811b0096000408089bf04f207ca080c27d04f607e2025c0010095034e00092f521d24ba438282d2818b02ac00082510202034ca20824f18660314124934f22020762062c00104a2034c0f8845b049e00c4619810f03b204c494580c518662e62098c54908464ef41e2947b276a4dbc0998574821f0004128810101a607c422d86d5080e108c1e282cc8203000406282511866040402a8013021e0b4c97a870525d1043e000824f22020b32080c00101a603141278251186602ac06a910116ca035407a850501da160c31b845681eb00040c440d580020b4c19383c725e9034e6198251049e03140698001049e032c880837b23f9034e00080cb220200cc8e893ff00ce47f422e87a503da02e41718db716ca0a941ed40c584a230cc0008b150be217bca338a98816f011c22d85eb211e4b5409d40afa252193203bc1e7037900060698077000202dc7cf8309015d02de0009121018a02da069c001016e01dc18f860327aa3e7c846824912d902de00080b72242093484380cb164502de05b85ff08ca000406980d5283e2fc206ac0010591034e0009187019616da05bc07700020c747fc82f3015f17fc2329121016e24ba03bc71d00ee17f2045c011145901de03b858722e501de0009121006615940fa404588e602ec009938480530114014905480e302bc070404988463caa01ccd29019500ae31686511b6d000600080ab0bfe00042138429094204c49af8251049e30cc015837d01164c52015c001026200ac30c89e526ca09448da817d0d6e274a000c0010092515c31b8f9f24b208b484385cb06361c1c559894500020124a2b80710bfe18dc92c822d0b96421c7cf831b0e0e2acc0f785db0abe09340e081b900ee53849f781f1038e28449438021007200ac272841b17aa480c1fa84bf200d01de0cc831b024640fa038c0391645018e7c283f51b3500e601c8049800209b4a2b8f9f0056253c05040398092000492c822d00720a8494540498002515c7cf9259045a162401c90871522172c6f7823d0aea) (ReplayFast.packedGroup 6 0x5e0958005800a028c7b38001007e463c2c38005024a295426984d909b6028c02b867b0cf218f418a85b30aea005c56083c902a9005e000801700fe01e412981450c52055202bc00109b2136c02a911f25763bfc8c880170b4638fc22787230ff900fe002802589b60b2a00dd16d1ecd001602a864b197e006c0c780550c9600fc33c867b196e00d49c280570aa611cc002896c8037009401f80550c9619e433d85f9196e4ad405180350b0e12e40228057025a0694129801b27ba4c842a0402580aa192c33c802500af00d4097879e804b463c000803f0bf2015432592b52086028c18a8057032e06440c58555004a01bc16680c9286d01be0cb92b900aa17cc64f84250131015e95c803f23ba072201fc0550c9619e40198035286649d43cf803d0002292400081d50a060f6201ec00100ad009602a858729420692006c09b1c6a38cc04b810d15fa0034505817302ee05f428a8b93004a03e41d3824d1c4a07ac03792950fbe1f6c3c4800f0fda441401e803f15e21484306400d8a2a12b401280f9001a047204dc09b012e0ff47d4409b812e047c1fe8f96812f368469e811f1b3502367d48e871f46037c7cb407b98fe262a033d071004615ec0238fb307fa35fa011c02b008e32847d88e371b46008c0338e8700f63ea40bd8fb31e5e09340d086d502e2038a03dcda3005638dc03d842501ad01ee0158e370046011c650807a80cf368c0158e370046011c6508067084a035c03dc41f01fe3e5a033cfb128de3e8c7d484ab008e00ac71b8da300f63e5c1f38f950832019c06b821480e701cc050928b011a019c4b6408d8d060ff46d385c31aa502266d386b11b4101ce6d18073084e0222039cda300e6109404440739f623dac3418a271c6e01cc7cb80471b46053409f8fa9096e01ec7d18975130a134402a83c080e7368c20c80d70585019e619843d00e6011c26b84d1093e019c7d48da31f4601ec7cb841901130fe42f9407b8b5a145447d87db0ff24e82033c073008e135c26883fd1b42019c6cf407389b600c2033c49f0ce2136c65086b10c1218c4416881310561ca443280670e6e023c07990c30be610641fe8d9a80cf127c33884db19421ac4304863110521fa434183f70be610640b084e908f21454795824d1eea0b547b24043808e0cfc018857f0d660ac47088e870082010c033907107f617cc03985c9102e10643a294a280e716b420c8e8080cf00c4505804305623a1c1fd85f3084a0102031c001088e05aa025c001089605aa020c0010062279476882af056248bc8da804720a2094475a8a970096093405c80671b2e3ca47c68eef008207ac039873d101e2d0c9b283ad0872106c023942900c6044407840738b1e1dc40448bd7012e3e22033ca970742433c3e487d10e8e019c6d18ef71e5e010493e811127c5019e86787c90742011c1fa92911ad607aca9285af0b1e189a025c03113ca0aa4a55818724e500c66d383fd1f6100ae0168251006200ac00c854324d61b52013d101015d00660f8806704a200b4009802b049e4d742a1863f1b0e00642108427015e114c267807329e601ea00cc01904a200c401680670056150c9ae863f0136007c01391c703e2011c009824f1866012c5d38673052a0232025c0010a86471c6c3935d0c7e08b40258073013e5312025c04b0b35009e0f88ccb0e3608b4305804b07850066128824f0056127c01686ab00ce011c619802701ca150c6c38013006200648a380f71996445438d8311036a06dc2fd810b090a11d41528f5b07e6364207bc02d04a200c41278019228e00ac24f86ab00ce011c6198027032603967938f710b5e03da046c94f057a0232033c00104a200b4009802b049e00c404d935d0a86361c8e3806701ca09940809451099e4e1c19c410180ce10841f540e58c7e161c072842107ae16642ba840f21190396000863f00e60f142cc829680cf000401682510056150c6c3803126ba49ac31f858700260154127841d00e6019c1058209045a08148a38165272a09cc16992f5129e0b7c1a38fb480cf150c6c3826500ce02ae00082ce815300040b54073a1fe45e2033c5431b0e09949ae858700261c6c305800102d642d419c402d800200ac127803104a230cc01681f100e602a404d80ab01ca04040338327020a51041cc839b085206d4375833b045e0004193810f252e0d7c7f04067800207c4033829307664a1c00f820519a10416000810101ca02ac04d80a900e600b40f8802b049e00c41288c33064e51041cc839b036a1bac19d8107045e00041938105021f213c2bb8649072e0a72083c001064e0e640da839b0dd60cec12484230b7a04144279415041215d2082c00106be26cc6938aa4820303940548073005a093c12880e3045e008490185ed0af20fd41f58f3b083a436c803880f00de42ec85e8c0722860fa412a8439020a4012072c0a900e600b41278251045a040401080e301ca0fd479d82351e01040600082510062093c01681f1015202ac11683b300ce510408089b3005a0c44128944100e607c4015824f18664cfc91b90ed18ca0652080c00106862a9a072c3f51861035600082d301aa123a054c073015210a476840a980e609448da80ab00e600b40f8802b04a230cc96d944128e501ce0008073084e17cc01580e50a5202ac05440e580e6109c2f980b71866))) (q (q (ReplayFast.packedGroup 6 0x45400392f122821f0441187bd105e1f0c3a6876502221c5442f885d133a118c0a48a57023618bc9f485310d761a3434585f7030a05440c185c10b3a021404381ab0ede038402c800e829305245228115000e4bc4131806f162e294c4ce827f03be45043e187650222456c5308805127105264ce806f04c609fc0ef8115000e4bc48a087bb0f56044402f89e30d221b9c6f88a3d050a0c548698a5d0a0e24e2088c11514d5043649c810d14d604340888a4500be278c534827106d628f402a800702fa0a1c4ce823120ee0d1c92083248223017c4f1910714d50436355805f13c604340f19401247e0442086c2f7133a043408cc51114d1044602f89e306224f6a086ca4500de1c3402f89e3247e001c0db941b0226295c38f805f13c60c5c2838a5d14b21a042639085184205cc22b405f8436098c03789e300be16940658da281df095495340b7829a08a2049c01d08ae052422f820e81070a8c018406b816e0bac049406581b2533200bc007002e0c0c1768305041e01ac498895d004a019413b893e80d7001c66585510106044200bc017199601ac2a84017800e005c101898504ee0bac08c8a7100ca2b0a075c3fd22cd0326077802080c3017c030820e812f1c6c1b5809681070b940ba40418082001a03cc31918060c7c1b187a30106043202dd0bf0386045457c805b02de51dc50682e900f21c343818ae1258229342f280c900be5434010405b80f242fc4de81ad15f21c340e1896903b6283402d803302d24e942d28703258214345708a4d007a061c1728319180647b41de8aef02be0cfc1b19207158e07dc115877f0ef61df43dc874d0f5620841ff80dd02b203ac2fa415f8042327c0af8180830f25a40e18a0d00b6526400e4181988220d20b4c16900f101a622b837f1ff63ee40349000827319bc09c417f885e02a20b6c2af0e55059e31a800682a702a41eb405782da015a09fc8a3278504668858e828217028c00440bf8d3a4d3204bc54326ba191c3054015843e05f40f785b0800f042c172813f0312060454a810b012e0a644a58015000e2a9c422840b0e2228d2003c09702160b946658aa90e1a062c4d48189053248fca20871f03720d74542869102a602fc53e8007146a440411891a50f621d940c38a9928c21a042838a9e817f025c14c840b073e4cd451a80bf050a07dc2e8878d18a500564a5810b05ca27c488594551296042c4f8910b02fe2aa417a86630e3e0a6402d809704fa062c4d4818903022a541728119150a09bc3488153031e02c451a85e522020b141cf83310a2e2acc0e78d53002a059c29c81a6831f063c550418b892e042a0c4c29903b6252a0c0c2990166025c2e7843902160b940c58a85032250044d48ccb155209bc386818114fa102c0c441818d22054c1ba8181058e0b040d9928883031a441ba81bf03021ecc15f8c5283230a6404b843913e209f4057418f86ce1d220c5c4392352062605f80ae82170624085809713e2169414c827d1b45042e0c58191031e042a0c8c1890316025c08c829903222a3438a937d249e2a540588a35045a481a0c8c18b031f0c5c5d6413f827e252a0c5c01d03130a6402e894a827f0a6402e813f155e007209fca8d0312042c0c5813f1469062e14c809702322a340858511154e045402e81db06ee1d243a5878b0f82445c8a08231067e51cc47f91332461062614c89f1292e016c00e418786421aac4d4826f02a61b720c0c1d7070d05fe1b5801282fb00ac12941398b4e0252003c5d1016209dc1bc8139000d05e69768b4b06e105de5538a7312f901ae035817580ca253a0b9ca3d146a0bac49c413186ca0d740b240698afe01a2080c1010b4e04c2067c76502a6033c01d4161881a02a209fd2af015d04362f980a50e6e0582053c05500362ccc65f8af9014e0bf4554401b833e118c00d40a780aa067c02a801b00aa029c38a8cbf15f1029e02e81db0be602bc02a8cbf15f20dcc9278fbb0f7e1eec0d780b101062e943ec875b0f56053c5358545014e04348808b2b03422fa4118833f26e219a4912815902c22b641db82470ae9045e08b90f6804704fc01141718be60fdc251416d88c6092a04ac35b02650006000809482d700040ff4165800205e20b0c00105e1055e000832a8103000404040a5800202920aac00104e5051600083b282870004145414180024c3a09dc00107a904ce0008a2082630004476412d80020dba049c0010125036600080d8825300044ac412780020e32092c00125e904860008f86823f00041b6411d8002231208cc00106ad0446000834a821f0004247410b80020bba083c0011299041600083388203000457440ff80020cb207ec001147503e60008a7e81ef000413a40f380020b7a078c00121d1039600092e481bf000497f40d780024282051c0010599027e00087228137000456d40998002260204bc001154901e60008af480df0004533405780022cba01fc00113a90096000898280370004598401780022cd2002cc33002e0014012812a802f005c8c7812f006a00148f2812b199e049c26c80fd007e006c17c831703ce1be41e7844d086d00fe9129407223d006e002812b006a333c09380fd002e0244718911e802f005c01f84d909b6006a01fc005199e005c26c8011025e161c01a8005079e432c01f90ff267a0c6a01fd3eb08f5) (ReplayFast.packedGroup 6 0x114126830d24ba03dc08b80c30cca0432022c08112da04cc0618507019d00ae945896d01024cec8b985b921da00ac0a28153019100ae212816a804f00440078007062e0c5400c81f103de4a2c1168ed5004e15f426a800d0056012a006d28b093e05c420c800d07fa0234036400d9aa600346cf402780224a2c0078ed5045a07bc0f88019000e0c5c18a8027008a012e92e8145019101160078317062a001c00880190042009e9458ed5008e05c401880e9084a43b47d38e2b018a1ac4126806702de05ec05a8d53017e3202008c2cb001e001c18b831516460fac00c81f103de08b4013867b002200ac98a81450342151402580448057004431282e5067e093408780c301be043409a802b00b20d8c0a08691050e438c9634059821a030c19f8809022e02d408982b90f3a1e6c3b2875d0f7e20140a7926500ba0672016c0ab164500ae33d909d0d8e286c3028090804f2c8c01584e321da0f44010c24d003f02ac087400f801e007c34191dd2985007e007801d003202dc1fe820f01a23daa007c00f247e51040dc801f049a501402d401f83e2003ca20824d000e016463393a700d61144165809d0832228a00ac0e102fa02b405880a5015249a4a4e812b01e9003e007800703de07c4009802d02fa016400a8149016602c40a880ad0216052c07c806b003e4a2c9e1853b00fa01ca00fc059059647ac856849114b100560078013005a007c9458021002a1b6492e402180b204549d3896c802b003c0f781f1002605f402c8663040e2a240138015250e03b401080e3028e0fa40618f72804f47ac16e83352109007e00781ef0026016400f8663040e4c541658b230d0a0b7424980d4803f04549d38b40801f0934128801f01e6052c07c8463021e003c013807d828603ea00fc24d00b2007c1b1807d25161a0c2be80a310d604544b640a38d060824842813f23d61064040407d803e0d8c126805901b2421437d401f84a2093402c807d2516494c1b8801f022a244c4b6401f83de198c5448207043e2d2c00f91630152028c09d407d83ce07bc0f88251049a016406c807d264e0dc206cc1150b2101f6331821f0412081c00f8b4b1a3e04b416c807d111603f41eb40bf80ba067a041c33d010605b40bb81cd1091017e000811304ee017a000c12902260002015c03303de07c40159173017e093400980d901eb03d40a2850481b350c406080d90186085c08640bfa2e602ac05f4153a5da27dc0bc4059845e013a007c059001d04c612a8130804f009c00740d384aa034a06ac25501a9032e12a80ca82a3097c007414d84aa05920a4c18d001d050e0ab800e814b0294007414184aa055209dc255028504de12a8140826704ec007412d84aa1d5a093c255025904962af800e824718dc007411f824e003a08dc5a3001d046612a88d4822f0954092411584aa047a088c621001d043e694800e821b0954087410b9c2e003a082c255020903fe9ba800e81ef31e400740f395e6003a078d403001d039e962800e81cb4db400740e1a40e003a06fc25501e5037612a824881b3095407840cf84aa0392061c25501bd02ae12a80aa818309a400740bf84ca003a059c205001d02c611e800e815b08ec007409984c2003a02dc267001d015e0b1805a806f410c95a9271006e51bc53a8567270e0f4a01fc099022600fa00dc0570c56006a012c20f004a31cc4b74095859605fc1f5406180c200ea040c2e7013a0f7c1fb8dec80cb106409180a9010201940618050810f0f9c7f54065806e0364032810a810b4c546be86b3094d01e6019809480e304e407b406f9782473484f4059a20234a40a9404f811e00ea01ed1a9001d00ee0608e831256086402e803d007601c44c8804f05ca0c4c00393d913f6008409a835d01ce258c50387590f561b9a027c92b0432017400e803d132200ec38f8071000e4f64a69811300420d7402780a5004e0e7c6a982611119013e495805d003a534c1858952807b01bc01dce83009e01c44958059144a016c4c88c430f861d941a8821903ba001ca4b8113100a287c01d89fb007a281c1b880ed004204ac06791ed026d00f63dd878b0f7e1e6c10c8133010a342c14282b70c5e00f48958940807724ac0388059009e2644512805b18861f0c3b28007100a287c08994970f761e2c10c81dd02660aec09a83190076074c22b8085257e517201dca2518861f0c10c813312c6281c81c803b046202c4059800f27ea284c22a91c504d608440b08a1e809f013c09940598266013c038900301fe01642ef805b125604cc4a9821900ba008400e80791f750166495805900b502161188239222e003a038c1151d0501be65f8e8280bf067c0e881e103520792007c07100de295c0078a4d00be278ca2089390a1e29a2038c00f149a0d74086406f801e2934086806f1a32003c526810d06ba017c4f1806f073a1bb48ce8a6b000e51040be823f127226743328ccf006a11248a4406f801e293408680bf001e29340f1899d00be278c086835d288229a449c800714d61a54530912b2291003e00781191271003e037826308c6003c131811110be217449c805d00e229141b18007069e0082038c05d02de01bc13f81df0d220d141c887bf0f861eec3ad874d0f561a7c06e8071035606bc0568329000e0bf41448117029d016617e8006801f01bc131827f03be)) (q (ReplayFast.packedGroup 6 0xa002c00b000204e4007835b019601c401e809b00f2023c1128227000e002400e8005063a161c006817d07b6026407f8349068e11cc080811d0d8a4d62006c001000e44840048587001601e41138225003a0014007808f02720d6c038824d06d227f401f8c8a801700042db40098002002c0be9121001200d41658b23019602b4006808f297a040ca91400d800200ea004c00100124484005800707a202e4027400b8002448412682cb00722c8a004c001002e032c0039121003600341654001800200248ee82cb001605f40008009000a08bc01a91eb211a014c2cc806f21a6056ca78810303e2009a004c00900161b5400882cb084a0202008c00900aa000400c81f10c1e0044095400b80120054165800b06d6004c0404015801600241b5802080230fac0318ca6801725b400480af06d601540008035002205c2004c00b02fa07c40008035001e00248ee8005025e4aec11780250595002600581f100320004015822d006651bc307802301920024040893300521ad40168142801300ac116800100160064003803328de07c430780230192007c00a8009005e0fe41fb82a71b65005600c8001001607c4a37800f0832013400a80dd026e187c08282b51fee1a94093401f803e002c0008035001e00c409b402382fa08c44b68171008e01d401183bd08b610640268579002a0ff44a48d3d177a366a019c02b045a002c59183eb010a047c016c00f005900c630f89ec8057002c003817d03e20004117801b28de03240138933055a00740508086804f00d443580b10049006e98a8d7d055a530a00bc0731645002e000803500160064126801705960204a3784191452050c0078104802f25b4005c001002e002c00d81f1253e0934015810f28de21aa00dc0170002003c00380270012006c017c3f907ee3832013c001002e002c00c824d021e009c04a946f251608bc20c804d005e0574028402f801e000401a8839026d009e007822f049a043c0f880170016000401a8197099a183c1f58d7d009a20e40a640178002003c002864b045e134c435800d849a043a005c001008e0934650800b164651bc01183f70be610641fe8d7f0112367c6cd90b31b41002e0f880010c1e2c8a000c00f0002005c94584d5001a002c01780810832009c31f8d87028602a409b8459272a06e41c0402f8032005c945800b001a000426784d503de07c4013863f006210cc026807b005d00c60be800f0b7601fc06d80e501de0d8409b402f8002005c9458027001a133c007804d0152005409b8097216a0412013c001002e4a2c003800b0032497400684d50192009c1a980eb171621240cf402590d647ac05680da8017000400780172516133c1268019001607bc0068081083228a408281428017005c0078001017a0934006810f005e0374005836b0155003600b928b0002133c26a80190019005e0008019001e0fac1658017012a02a42a186c5089602ea00bcb230002009416583eb002e4c54003822d03e2003c32591252666013400a8545004e0d4c016c97f033e09dc06b4027801e06ea012c01700020064007822f07d60b2c8f58ceb259610d401286c5194e02ea012c00f26661ff414f809e802f00040f88019001e09342018b230596043c06e802f012a1b2c005c1070ff9000600381ef03e20064007800102fa002c00b8025251649749ae80270102031c4d98123048208fc08280db090611ec8ae80cc804f001c012800125164d7400c925d002e08b400581ef03e2003c21285b90192051418890ed101a03ac0dd4025802e002c0008007001e0f441978195003e00b418890ed0b72269200fc22d03de07c4091811b01ce039455980da802f002c003800102fa00640b380172516007c2dc80930b06031a00fc1ef03e22acc19a90ec802f003c0428d7d262a005c012400b8002001c00c804301910006007824d004e002c0008081021e007c1b5831106ba049a00fc24d004e000400f8080800300c4945800b045a009c12680070032003c21285b9026602ac1b5831106d20d74000833d247609dc6b08481024100c60058027049a003c1658d7d021e04c4016836b0622049a016cd7d001e053402a93f901a5002e013824d03de003c016928b045e002c040805323d64234489810f0cda28ac06e8410801700b4945849f045e009c126800703de07c400c800f083210942dc803700161b94019847f12660dac1ae8083006100de0f781f1001e43b40888ab30212081c06e86a5023100ce007800b0dca11fc499894f00630284034402d804e00ae126800f045e0b2c6be91eb1226043c0989084804f001c00c804102e21094011928b0b72011c018800f004e10f4154802b15660d941b183fd0ce23684044817b13b100ae1fe8d90804f0ff46a940018002017c13b820e804b0ac422b401581c22afc060400f801e00cc2db4011889a01da007c00f062e00444b680810596004e05581428023003c008800522e600d418b82e50cde004c01b84d709a2022c00c822d002a02ac07080e5027a049200ac4d109ae00d40b880a5009a01dc00a817d00ea08c40538024802b135c01a824d241a0192009c00f0022001401a831703e22c8c94f8019004e004c042810d0029009e0078317049a00b40874011801e001c18b83150022009c4b6801903e207bc945822d1daa00ac33c857d09ea) (ReplayFast.packedGroup 1 0xa000400580cb000e002401d8061011e463c8908d63000600f40788db3054a038c12680488007001c002800f00020184705831f00ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29171 : (runProg 6 (evenMask 217) (s29171,get4 s29171 0) p29171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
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
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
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
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h68 h76 h82 h86 h88 h90 h100 h102 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R (R Z7685 u116 116) u118 118),(R u1 Z3 1)⟩,⟨Z948,Z5247,Z948,Z948⟩,⟨Z1871,Z6256,Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6871 u68 68) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z244,(R Z4744 u76 76),(R (R Z7852 u116 116) u118 118),Z244⟩,⟨(R Z1205 u22 22),(R Z5519 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2110,(R Z6484 u116 116),Z2110,Z2110⟩,⟨(R Z3120 u108 108),(R Z7087 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4888,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5822,Z1408,Z1408⟩,⟨(R u44 Z2245 44),Z6638,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3259 127),Z7343,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,(R Z5054 u76 76),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6026 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6781 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R Z7521 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7716 u118 118),Z35⟩,⟨Z980,(R (R Z5307 u48 48) u112 112),Z980,Z980⟩,⟨(R u102 Z1957 102),Z6320,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2958 113),(R Z6929 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4770 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1291,(R Z5574 u90 90),Z1291,Z1291⟩,⟨(R u44 Z2137 44),(R Z6524 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3163 127),Z7114,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,(R Z4920 u76 76),Z484,Z484⟩,⟨Z1447,(R (R Z5857 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2343,(R Z6691 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3299 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z722,Z5101,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6063,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2664 36),(R (R Z6802 u68 68) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3574,(R Z7553 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7753,(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),Z5441,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1998,(R Z6366 u88 88),Z1998,Z1998⟩,⟨Z3002,Z6973,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4809 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,Z5650,Z1345,Z1345⟩,⟨Z2153,(R Z6559 u116 116),Z2153,Z2153⟩,⟨Z3210,Z7136,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4966 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R Z5960 u68 68),Z1501,Z1501⟩,⟨Z2384,(R Z6720 u68 68),Z2384,Z2384⟩,⟨Z3375,Z7444,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),Z5147,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z6092 u116 116),Z1783,Z1783⟩,⟨Z2764,(R Z6822 u68 68),Z2764,Z2764⟩,⟨Z3617,(R Z7585 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4657 u48 48) u112 112),Z7819,(R u36 Z161 36)⟩,⟨Z1168,(R (R Z5499 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2040,(R Z6400 u88 88),Z2040,Z2040⟩,⟨(R u127 Z3050 127),(R Z7024 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z378,Z4836,Z378,Z378⟩,⟨Z1392,(R (R Z5728 u48 48) u112 112),Z1392,Z1392⟩,⟨(R Z2185 u108 108),(R Z6594 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7172 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,(R Z5998 u68 68),Z1530,Z1530⟩,⟨(R u49 Z2515 49),(R Z6744 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R Z7501 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),Z5215,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1824 36),Z6135,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2849 127),(R Z6844 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,Z7643,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7690,(R u1 Z8 1)⟩,⟨Z952,Z5255,Z952,Z952⟩,⟨(R Z1896 u38 38),(R Z6282 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z6879 u68 68) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4751,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1241,(R Z5531 u90 90),Z1241,Z1241⟩,⟨Z2116,Z6495,Z2116,Z2116⟩,⟨Z3124,(R (R Z7093 u88 88) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4895,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R (R Z5833 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u44 Z2252 44),(R Z6643 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3264,(R Z7359 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z5059 u90 90),Z703,Z703⟩,⟨Z1621,Z6031,Z1621,Z1621⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6786 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3525,(R Z7525 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R Z7727 u116 116),(R u1 Z40 1)⟩,⟨(R Z991 u18 18),Z5311,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u102 Z1965 102),Z6326,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2977,(R Z6944 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4777,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1298,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1298,Z1298⟩,⟨Z2141,Z6534,Z2141,Z2141⟩,⟨Z3175,Z7118,Z3175,Z3175⟩⟩,⟨⟨(R Z507 u76 76),(R Z4926 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1470,(R (R Z5864 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2348,Z6700,Z2348,Z2348⟩,⟨Z3320,(R Z7401 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6070,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,(R Z6806 u68 68),Z2669,Z2669⟩,⟨Z3587,(R (R Z7561 u88 88) u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7764 u118 118),(R u1 Z104 1)⟩,⟨Z1069,Z5457,Z1069,Z1069⟩,⟨Z2006,(R Z6376 u88 88),Z2006,Z2006⟩,⟨(R Z3013 u90 90),(R Z6980 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4813 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,Z5660,Z1355,Z1355⟩,⟨Z2167,(R Z6564 u118 118),Z2167,Z2167⟩,⟨Z3219,Z7154,Z3219,Z3219⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4973 u76 76) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1507,(R (R Z5974 u68 68) u88 88),Z1507,Z1507⟩,⟨(R Z2397 u112 112),(R Z6727 u68 68),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3392,(R Z7465 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),Z5177,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,Z6099,Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6827 u68 68) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3632,(R Z7594 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4680 u48 48) u112 112),(R Z7828 u118 118),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R (R Z5504 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2072 102),Z6411,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3061 127),(R Z7035 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4846,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1396,Z5737,Z1396,Z1396⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,⟨(R u63 Z3247 63),(R Z7305 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),(R Z6003 u68 68),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2526 113),(R Z6764 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R Z7508 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1828 36),Z6144,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2859,(R Z6849 u68 68),Z2859,Z2859⟩,⟨Z3697,Z7656,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7696,(R u65 Z19 65)⟩,⟨(R Z964 u81 81),Z5267,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1901 102),(R Z6294 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2940 113),(R Z6887 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4756,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1277,(R Z5540 u90 90),Z1277,Z1277⟩,⟨Z2125,Z6506,Z2125,Z2125⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,Z4901,Z465,Z465⟩,⟨Z1425,(R (R Z5843 u48 48) u112 112),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6648 u118 118),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3269 63),Z7377,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R (R Z5069 u48 48) u112 112),Z710,Z710⟩,⟨Z1630,Z6044,Z1630,Z1630⟩,⟨(R u113 Z2632 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,(R Z7530 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3848,(R Z7731 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1023,(R Z5420 u90 90),Z1023,Z1023⟩,⟨(R (R u102 Z1973 102) u118 118),Z6348,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2986,(R Z6949 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),Z4783,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,Z5605,Z1307,Z1307⟩,⟨Z2145,Z6539,Z2145,Z2145⟩,⟨Z3194,(R Z7126 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4936 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R (R Z5870 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2367,(R Z6708 u116 116),Z2367,Z2367⟩,⟨Z3326,(R (R Z7409 u88 88) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),Z5127,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z6812 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z7565 u88 88) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7768 u118 118),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5463,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2022,(R Z6387 u88 88),Z2022,Z2022⟩,⟨(R Z3017 u90 90),(R Z6990 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z356,(R Z4819 u90 90),Z356,Z356⟩,⟨Z1370,(R (R Z5694 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2171,Z6570,Z2171,Z2171⟩,⟨Z3226,Z7159,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4978 u76 76) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,(R Z5982 u68 68),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6733 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3415,(R Z7483 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5188 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R Z6116 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6831 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z7628 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4716 u48 48) u112 112),(R Z7832 u118 118),(R u65 Z221 65)⟩,⟨Z1189,Z5508,Z1189,Z1189⟩,⟨Z2089,Z6423,Z2089,Z2089⟩,⟨(R u44 Z3085 44),(R Z7068 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4855 u48 48) u112 112),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1400,Z5744,Z1400,Z1400⟩,⟨Z2229,(R Z6619 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3251 127),(R Z7311 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,(R (R (R Z5032 u48 48) u76 76) u112 112),Z676,Z676⟩,⟨(R Z1549 u90 90),(R Z6016 u68 68),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6769 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7512 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R (R Z5231 u48 48) u90 90) u112 112),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6156,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2878,(R Z6855 u68 68),Z2878,Z2878⟩,⟨Z3733,Z7667,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7710 u118 118),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),Z5296,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1951 102),Z6311,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2952 113),(R Z6898 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4765,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5568 u48 48) u90 90) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2133,Z6512,Z2133,Z2133⟩,⟨(R u127 Z3152 127),Z7108,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z475,(R Z4906 u76 76),Z475,Z475⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5849 u48 48) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2313,(R Z6664 u116 116),Z2313,Z2313⟩,⟨(R u127 Z3292 127),Z7382,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z718,(R Z5088 u90 90),Z718,Z718⟩,⟨(R Z1653 u88 88),Z6056,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),(R (R Z6797 u68 68) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3564,(R (R Z7544 u88 88) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3866,(R Z7739 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 Z1051 86),(R Z5430 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1977,(R Z6360 u88 88),Z1977,Z1977⟩,⟨Z2991,(R (R Z6957 u88 88) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z328 79),Z4802,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1314 u18 18),Z5636,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 Z2149 44),Z6547,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3200,Z7131,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z5954 u68 68),Z1496,Z1496⟩,⟨(R u102 Z2379 102),(R Z6713 u68 68),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3353,Z7433,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),Z5137,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1756 102),Z6088,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2744 113),(R Z6818 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R Z7575 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4051 u76 76),(R Z7795 u116 116),(R u36 Z148 36)⟩,⟨Z1142,Z5491,Z1142,Z1142⟩,⟨Z2029,(R (R Z6394 u88 88) u118 118),Z2029,Z2029⟩,⟨(R u63 Z3036 63),(R Z7013 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z369,Z4827,Z369,Z369⟩,⟨Z1381,(R (R Z5704 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2181,Z6576,Z2181,Z2181⟩,⟨(R u63 Z3232 63),(R Z7168 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4988 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1525 u22 22),(R Z5991 u68 68),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2509 49),(R Z6737 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7490 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),Z5192,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6128,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u127 Z2840 127),(R (R Z6836 u68 68) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,Z7639,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4736 u76 76),(R Z7841 u116 116),(R u65 Z233 65)⟩,⟨Z1199,(R Z5515 u90 90),Z1199,Z1199⟩,⟨Z2104,Z6448,Z2104,Z2104⟩,⟨Z3101,(R Z7082 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4879 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R (R Z5749 u48 48) u112 112),Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z6627,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R (R (R Z5047 u48 48) u76 76) u112 112),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6021 u68 68) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6776 u68 68) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R Z7516 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z939,Z5240,Z939,Z939⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6163 u118 118),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2885,(R Z6865 u68 68),Z2885,Z2885⟩,⟨Z3746,Z7677,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R Z7687 u118 118),(R u1 Z4 1)⟩,⟨Z949,Z5251,Z949,Z949⟩,⟨(R Z1892 u38 38),Z6260,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6872 u68 68) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z247,(R (R (R Z4747 u48 48) u76 76) u112 112),Z247,Z247⟩,⟨(R Z1208 u22 22),(R Z5520 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2112,(R Z6488 u118 118),Z2112,Z2112⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7089 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4890 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5824 u48 48) u112 112),Z1409,Z1409⟩,⟨(R u44 Z2246 44),Z6639,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3260 127),(R Z7350 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R Z5055 u76 76),Z694,Z694⟩,⟨Z1606,(R Z6027 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6782 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,(R Z7522 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7717,(R u1 Z36 1)⟩,⟨Z987,(R (R Z5308 u48 48) u112 112),Z987,Z987⟩,⟨(R u102 Z1959 102),Z6322,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,(R Z6930 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z288 102),Z4771,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1292,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1292,Z1292⟩,⟨(R u44 Z2138 44),(R Z6527 u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3164 127),(R Z7115 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,(R Z4922 u76 76),Z492,Z492⟩,⟨Z1452,(R (R Z5858 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2344,(R Z6692 u116 116),Z2344,Z2344⟩,⟨(R Z3316 u112 112),(R Z7396 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z723,(R Z5103 u90 90),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6064,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2665,Z2665⟩,⟨Z3575,(R (R Z7554 u88 88) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,Z7755,(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),Z5443,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2001,(R Z6370 u88 88),Z2001,Z2001⟩,⟨Z3003,Z6975,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),Z4810,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,Z5652,Z1349,Z1349⟩,⟨Z2154,(R Z6560 u116 116),Z2154,Z2154⟩,⟨Z3213,(R Z7142 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4967 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R Z5966 u68 68),Z1503,Z1503⟩,⟨(R u102 Z2391 102),(R Z6721 u68 68),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3376,Z7449,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5168 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z6094 u118 118),Z1791,Z1791⟩,⟨(R Z2775 u22 22),(R Z6823 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3618,Z7587,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4659 u48 48) u112 112),(R Z7821 u118 118),Z162⟩,⟨(R Z1176 u88 88),Z5500,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2049 36),Z6402,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3051 127),(R Z7031 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z379,Z4838,Z379,Z379⟩,⟨Z1393,(R (R Z5734 u48 48) u112 112),Z1393,Z1393⟩,⟨(R Z2186 u108 108),(R Z6596 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7293 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4999 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),(R Z5999 u68 68),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2518 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,(R Z7502 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5218 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1825 36),Z6139,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2850 127),(R (R Z6845 u68 68) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,Z7646,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,Z7693,(R u1 Z9 1)⟩,⟨Z953,Z5261,Z953,Z953⟩,⟨Z1897,(R Z6284 u116 116),Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4753,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1260,(R Z5535 u90 90),Z1260,Z1260⟩,⟨Z2119,Z6496,Z2119,Z2119⟩,⟨(R u63 Z3125 63),(R Z7094 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,(R (R Z4898 u48 48) u112 112),Z455,Z455⟩,⟨Z1413,(R (R Z5834 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6644 u116 116),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3265 63),(R Z7367 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z5061,Z704,Z704⟩,⟨Z1627,Z6032,Z1627,Z1627⟩,⟨Z2594,(R Z6789 u68 68),Z2594,Z2594⟩,⟨Z3536,(R Z7527 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R Z7728 u118 118),(R u1 Z42 1)⟩,⟨Z995,Z5312,Z995,Z995⟩,⟨(R u102 Z1968 102),Z6335,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2978,(R Z6946 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4780 u48 48) u112 112),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1300,(R Z5585 u90 90),Z1300,Z1300⟩,⟨Z2142,Z6535,Z2142,Z2142⟩,⟨Z3177,Z7121,Z3177,Z3177⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4933 u48 48) u76 76) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,(R (R Z5865 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2354,(R (R Z6702 u116 116) u118 118),Z2354,Z2354⟩,⟨Z3321,(R Z7403 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R Z5112 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6071,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6807 u68 68),Z2700,Z2700⟩,⟨Z3589,(R (R Z7562 u88 88) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7765,(R u65 Z126 65)⟩,⟨(R Z1075 u81 81),Z5458,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2009,(R Z6378 u88 88),Z2009,Z2009⟩,⟨(R Z3014 u90 90),Z6982,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z349,(R Z4814 u90 90),Z349,Z349⟩,⟨Z1362,(R (R Z5683 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2168,Z6566,Z2168,Z2168⟩,⟨Z3222,(R Z7155 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1510,(R (R Z5976 u68 68) u88 88),Z1510,Z1510⟩,⟨Z2401,(R (R Z6728 u68 68) u116 116),Z2401,Z2401⟩,⟨Z3395,(R Z7466 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5179 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1811,Z6100,Z1811,Z1811⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6828 u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3635,(R Z7602 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4681,Z7829,(R u1 Z201 1)⟩,⟨Z1181,(R (R Z5505 u48 48) u112 112),Z1181,Z1181⟩,⟨(R (R Z2081 u100 100) u112 112),Z6412,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3062 127),Z7058,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z401 u68 68),Z4852,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1397,(R (R Z5739 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u44 Z2191 44),Z6608,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3248 127),(R Z7307 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5009 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1541 86),(R Z6004 u68 68),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2527 113),(R (R Z6765 u68 68) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R (R Z7509 u88 88) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6147,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2871,(R Z6852 u68 68),Z2871,Z2871⟩,⟨Z3701,(R Z7657 u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7698,(R u65 Z20 65)⟩,⟨(R Z965 u81 81),(R (R Z5288 u48 48) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1905 102),(R Z6296 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2943 113),Z6889,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4757,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1280,(R Z5541 u90 90),Z1280,Z1280⟩,⟨Z2128,Z6507,Z2128,Z2128⟩,⟨(R u63 Z3137 63),Z7100,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z471,Z4902,Z471,Z471⟩,⟨Z1427,Z5846,Z1427,Z1427⟩,⟨Z2295,Z6651,Z2295,Z2295⟩,⟨(R u63 Z3271 63),Z7379,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,Z5070,Z714,Z714⟩,⟨Z1631,(R Z6045 u88 88),Z1631,Z1631⟩,⟨(R u113 Z2633 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,(R Z7531 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,Z7734,(R u65 Z68 65)⟩,⟨(R Z1044 u22 22),(R Z5424 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6350 u88 88),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2988,(R Z6951 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z309 15),(R Z4799 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1309 u18 18),Z5606,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2146,Z6540,Z2146,Z2146⟩,⟨Z3195,Z7127,Z3195,Z3195⟩⟩,⟨⟨Z512,(R (R Z4952 u76 76) u90 90),Z512,Z512⟩,⟨Z1491,(R (R Z5871 u48 48) u112 112),Z1491,Z1491⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6710 u118 118),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3327,(R Z7410 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5134 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1726 36),Z6079,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2738 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R (R Z7566 u88 88) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7779 u116 116),(R u65 Z130 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5484 u48 48) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2024,(R Z6388 u88 88),Z2024,Z2024⟩,⟨(R u63 Z3019 63),Z6992,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z359,(R (R (R Z4822 u48 48) u90 90) u112 112),Z359,Z359⟩,⟨Z1371,(R (R Z5698 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2172,Z6572,Z2172,Z2172⟩,⟨(R Z3227 u118 118),(R Z7160 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4980 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,(R Z5986 u68 68),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6734 u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R Z7484 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z5189 u48 48) u112 112),Z758,Z758⟩,⟨(R Z1815 u100 100),Z6119,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6832 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,(R Z7631 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4721,(R Z7838 u118 118),(R u65 Z225 65)⟩,⟨Z1190,(R Z5509 u90 90),Z1190,Z1190⟩,⟨Z2090,Z6436,Z2090,Z2090⟩,⟨Z3086,Z7070,Z3086,Z3086⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4856,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1401,Z5746,Z1401,Z1401⟩,⟨Z2230,(R Z6620 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3252 127),(R Z7312 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z678,(R (R (R Z5038 u48 48) u76 76) u112 112),Z678,Z678⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6018 u68 68) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6771 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7513 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z5232 u90 90),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6158 u116 116),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2880,(R (R Z6860 u68 68) u116 116),Z2880,Z2880⟩,⟨Z3735,(R Z7670 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7712,(R u65 Z28 65)⟩,⟨Z970,Z5297,Z970,Z970⟩,⟨(R u102 Z1952 102),Z6312,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2953 113),(R Z6899 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4766,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5569 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2134,Z6519,Z2134,Z2134⟩,⟨(R u127 Z3153 127),Z7110,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,(R Z4910 u76 76),Z478,Z478⟩,⟨(R (R Z1443 u76 76) u90 90),Z5850,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2318,(R Z6667 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3294 127),(R Z7385 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,Z5091,Z719,Z719⟩,⟨(R Z1654 u88 88),Z6059,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2645 u116 116),(R (R Z6798 u68 68) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3566,(R Z7545 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7740,Z88⟩,⟨(R u86 Z1052 86),Z5432,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1978,(R Z6362 u88 88),Z1978,Z1978⟩,⟨Z2992,(R Z6958 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),Z4806,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R (R Z5647 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u44 Z2150 44),Z6548,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3202,Z7133,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z550 79),(R Z4963 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R Z5955 u68 68),Z1497,Z1497⟩,⟨Z2381,(R Z6715 u68 68),Z2381,Z2381⟩,⟨Z3357,Z7434,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z5141,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u100 100),(R Z6089 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6819 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,Z7577,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7801 u118 118),Z158⟩,⟨Z1153,Z5493,Z1153,Z1153⟩,⟨Z2030,(R (R Z6396 u88 88) u118 118),Z2030,Z2030⟩,⟨(R u63 Z3037 63),(R Z7014 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z372,Z4831,Z372,Z372⟩,⟨Z1382,Z5705,Z1382,Z1382⟩,⟨Z2182,Z6587,Z2182,Z2182⟩,⟨(R u63 Z3233 63),Z7169,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4989 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1526 u22 22),(R Z5992 u68 68),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2510 49),(R Z6738 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R Z7491 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),(R Z5208 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1821 36),Z6130,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2841 127),(R (R Z6837 u68 68) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3666,(R Z7640 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4737 u76 76) u90 90),(R (R Z7849 u116 116) u118 118),(R u65 Z237 65)⟩,⟨Z1200,(R Z5516 u90 90),Z1200,Z1200⟩,⟨Z2105,Z6452,Z2105,Z2105⟩,⟨Z3110,(R Z7083 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z426 1),Z4880,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,Z5750,Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z6628,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7319 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R (R (R Z5051 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6022 u68 68) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6777 u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3508,(R Z7518 u88 88),Z3508,Z3508⟩⟩,⟨⟨Z940,(R (R Z5243 u48 48) u112 112),Z940,Z940⟩,⟨(R u36 Z1837 36),(R Z6164 u118 118),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z6866 u68 68) u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3747,(R Z7682 u116 116),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,Z7688,(R u1 Z6 1)⟩,⟨Z950,Z5253,Z950,Z950⟩,⟨(R Z1893 u38 38),Z6264,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6873 u68 68),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z249,(R Z4748 u76 76),Z249,Z249⟩,⟨Z1235,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1235,Z1235⟩,⟨Z2113,Z6492,Z2113,Z2113⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7091 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4891,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z5828 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6640,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3261 127),(R Z7351 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R Z5056 u76 76),Z695,Z695⟩,⟨Z1617,(R Z6028 u68 68),Z1617,Z1617⟩,⟨(R u113 Z2575 113),(R Z6783 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7523 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7720 u116 116),(R u1 Z37 1)⟩,⟨Z988,(R (R Z5309 u48 48) u112 112),Z988,Z988⟩,⟨(R u102 Z1961 102),Z6323,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2965,(R Z6932 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4772,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1294,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1294,Z1294⟩,⟨(R u44 Z2139 44),(R Z6528 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3165 127),(R Z7116 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z503,(R (R Z4923 u76 76) u90 90),Z503,Z503⟩,⟨Z1468,(R (R Z5859 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2345,(R Z6695 u118 118),Z2345,Z2345⟩,⟨Z3317,(R Z7399 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),(R Z5104 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6066,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2666 36),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3578,(R (R Z7555 u88 88) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,Z7758,(R u1 Z100 1)⟩,⟨Z1063,(R (R Z5450 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2002,(R Z6372 u88 88),Z2002,Z2002⟩,⟨Z3005,Z6978,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),Z4811,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1350,Z5656,Z1350,Z1350⟩,⟨Z2155,(R Z6562 u118 118),Z2155,Z2155⟩,⟨Z3215,Z7151,Z3215,Z3215⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4968 u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R Z5968 u68 68),Z1504,Z1504⟩,⟨(R u102 Z2392 102),(R Z6722 u68 68),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3378,(R Z7450 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5174 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z6095 u118 118),Z1808,Z1808⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6825 u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3619,Z7588,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z4661,Z7822,Z194⟩,⟨(R Z1177 u88 88),Z5502,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2059 102),Z6408,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3056 127),(R Z7032 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z383,Z4842,Z383,Z383⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨Z2187,Z6603,Z2187,Z2187⟩,⟨(R u63 Z3239 63),Z7300,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5001 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),(R Z6000 u68 68),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2524 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7504 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),Z5220,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6140,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u127 Z2852 127),(R (R Z6846 u68 68) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,(R Z7649 u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z7694 u116 116),(R u1 Z12 1)⟩,⟨Z960,(R (R Z5264 u48 48) u112 112),Z960,Z960⟩,⟨(R u102 Z1899 102),(R Z6288 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2929 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4754 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1273,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1273,Z1273⟩,⟨Z2121,Z6503,Z2121,Z2121⟩,⟨(R u63 Z3126 63),Z7095,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R (R Z4899 u48 48) u112 112),Z459,Z459⟩,⟨Z1414,(R (R Z5839 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6646 u118 118),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3266 63),(R Z7374 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,Z5062,Z708,Z708⟩,⟨Z1628,Z6040,Z1628,Z1628⟩,⟨(R u49 Z2597 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,(R (R Z7528 u88 88) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,Z7729,(R u1 Z44 1)⟩,⟨(R u82 Z998 82),(R Z5418 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6336,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2981,(R Z6947 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z302 15),Z4781,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1301,Z5601,Z1301,Z1301⟩,⟨Z2143,Z6536,Z2143,Z2143⟩,⟨Z3185,Z7124,Z3185,Z3185⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4934 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,Z5867,Z1478,Z1478⟩,⟨Z2355,(R (R Z6704 u116 116) u118 118),Z2355,Z2355⟩,⟨Z3324,(R Z7407 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R Z5114 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6072,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6808 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7563 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R (R Z7766 u116 116) u118 118),(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5460 u48 48) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2010,(R Z6380 u88 88),Z2010,Z2010⟩,⟨(R Z3015 u90 90),Z6985,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z353,(R Z4815 u90 90),Z353,Z353⟩,⟨Z1364,(R (R Z5689 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2169,Z6567,Z2169,Z2169⟩,⟨(R Z3224 u118 118),(R Z7156 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4976 u76 76) u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1512,(R Z5978 u68 68),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6729 u68 68) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R Z7471 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5183 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),Z6110,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6829 u68 68),Z2806,Z2806⟩,⟨Z3637,Z7617,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4689,(R (R Z7830 u116 116) u118 118),(R u1 Z212 1)⟩,⟨Z1187,Z5506,Z1187,Z1187⟩,⟨Z2083,Z6419,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z7065 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4853,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1398,Z5740,Z1398,Z1398⟩,⟨Z2203,Z6615,Z2203,Z2203⟩,⟨(R u127 Z3249 127),(R Z7308 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R Z5010 u76 76),Z669,Z669⟩,⟨Z1542,(R Z6008 u68 68),Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z6767 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R (R Z7510 u88 88) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5224 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1830 36),Z6148,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2872,(R (R Z6853 u68 68) u116 116),Z2872,Z2872⟩,⟨Z3703,Z7663,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7702 u116 116),(R u65 Z21 65)⟩,⟨(R Z966 u81 81),(R (R Z5294 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1906 102),Z6308,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2946 113),Z6891,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4761,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5562 u48 48) u90 90) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2130,Z6508,Z2130,Z2130⟩,⟨(R u63 Z3140 63),(R Z7104 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4903,Z472,Z472⟩,⟨Z1429,(R (R Z5847 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2300,Z6652,Z2300,Z2300⟩,⟨(R u63 Z3273 63),(R Z7380 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,Z5071,Z715,Z715⟩,⟨Z1644,(R Z6048 u88 88),Z1644,Z1644⟩,⟨(R u113 Z2634 113),(R (R Z6795 u68 68) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R (R Z7536 u88 88) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3854,Z7737,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1046 u22 22),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6352 u88 88),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2989,(R Z6955 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z314 15),Z4800,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1310 u18 18),(R (R Z5628 u48 48) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2147 44),Z6543,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3196,Z7128,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R Z4953 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,Z5872,Z1494,Z1494⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6711 u118 118),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3328,Z7425,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),Z5135,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u38 38),Z6080,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6816 u68 68) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,Z7567,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3991,(R Z7791 u116 116),(R Z139 u68 68)⟩,⟨Z1129,Z5485,Z1129,Z1129⟩,⟨Z2027,(R (R Z6390 u88 88) u116 116),Z2027,Z2027⟩,⟨(R u63 Z3025 63),(R Z6998 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z365,(R Z4823 u90 90),Z365,Z365⟩,⟨Z1375,(R (R Z5702 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2179,Z6574,Z2179,Z2179⟩,⟨(R Z3228 u118 118),Z7162,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4984 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1521 u22 22),(R Z5988 u68 68),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R (R Z7486 u116 116) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),Z5190,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z6120,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6833 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3658,Z7633,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4733 u76 76),Z7839,(R u65 Z226 65)⟩,⟨Z1191,(R Z5510 u90 90),Z1191,Z1191⟩,⟨Z2095,(R Z6440 u116 116),Z2095,Z2095⟩,⟨(R u44 Z3087 44),Z7072,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z406,Z4857,Z406,Z406⟩,⟨Z1402,(R (R Z5747 u48 48) u112 112),Z1402,Z1402⟩,⟨(R Z2236 u108 108),(R Z6623 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7316 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,(R Z5040 u76 76),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6019 u68 68) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6772 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3501,(R Z7514 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5234 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1834 36),(R Z6159 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2882,(R (R Z6861 u68 68) u118 118),Z2882,Z2882⟩,⟨Z3742,(R Z7671 u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,Z7714,(R u65 Z32 65)⟩,⟨Z976,(R (R Z5299 u48 48) u112 112),Z976,Z976⟩,⟨(R u102 Z1954 102),Z6314,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,Z4767,Z284,Z284⟩,⟨(R Z1287 u81 81),(R Z5571 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2135,Z6520,Z2135,Z2135⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R (R (R Z4917 u48 48) u76 76) u112 112),Z481,Z481⟩,⟨(R (R Z1444 u76 76) u90 90),Z5851,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2319,(R Z6668 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3295 127),(R Z7392 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,(R (R Z5098 u48 48) u112 112),Z720,Z720⟩,⟨(R Z1656 u88 88),Z6060,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2653 36),(R (R Z6799 u68 68) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3569,(R (R Z7549 u88 88) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7745 u116 116),(R u1 Z89 1)⟩,⟨(R u86 Z1053 86),(R (R Z5439 u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1989,(R Z6363 u88 88),Z1989,Z1989⟩,⟨Z2994,(R Z6968 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z334 79),Z4807,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R (R Z5648 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z6555,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3203,(R Z7134 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),(R Z4964 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z5956 u68 68),Z1499,Z1499⟩,⟨(R u102 Z2382 102),(R (R Z6717 u68 68) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3372,(R Z7441 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5144 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z6090 u116 116),Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R Z6820 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3615,Z7578,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4353 u48 48) u112 112),(R Z7812 u116 116),(R u36 Z159 36)⟩,⟨Z1154,(R (R Z5495 u48 48) u112 112),Z1154,Z1154⟩,⟨(R u36 Z2036 36),(R Z6398 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3045 127),(R Z7019 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z376,(R (R Z4834 u48 48) u112 112),Z376,Z376⟩,⟨Z1389,Z5706,Z1389,Z1389⟩,⟨(R Z2183 u108 108),(R Z6590 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4990 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1528 86),(R Z5994 u68 68),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2511 49),(R Z6739 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,(R Z7497 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z764 15),Z5209,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1822 36),Z6131,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),(R Z6839 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7641 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4738 u76 76),(R Z7850 u116 116),(R u65 Z238 65)⟩,⟨Z1201,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1201,Z1201⟩,⟨Z2108,Z6460,Z2108,Z2108⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7084 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4885 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5751,Z1406,Z1406⟩,⟨Z2241,Z6631,Z2241,Z2241⟩,⟨(R u127 Z3257 127),(R Z7329 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R (R (R Z5052 u48 48) u76 76) u112 112),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6023 u68 68) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6778 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R (R Z7519 u88 88) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z941,Z5244,Z941,Z941⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6248,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6867 u68 68) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3756,(R Z7683 u118 118),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,Z7689,(R u1 Z7 1)⟩,⟨Z951,(R (R Z5254 u48 48) u112 112),Z951,Z951⟩,⟨(R Z1894 u38 38),Z6280,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,(R (R Z6878 u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z258,(R Z4749 u76 76),Z258,Z258⟩,⟨Z1236,(R Z5529 u90 90),Z1236,Z1236⟩,⟨Z2115,Z6494,Z2115,Z2115⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7092 u88 88) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4894 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z5832 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6642 u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3263 127),Z7353,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z5058,Z702,Z702⟩,⟨Z1620,Z6030,Z1620,Z1620⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6784 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3524,(R Z7524 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7721 u118 118),(R u1 Z39 1)⟩,⟨Z989,Z5310,Z989,Z989⟩,⟨(R u102 Z1963 102),Z6324,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2972,(R Z6943 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u102 Z291 102),Z4773,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1295,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1295,Z1295⟩,⟨(R u44 Z2140 44),Z6532,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3166 127),Z7117,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4924 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1469,(R (R Z5863 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2347,(R Z6696 u118 118),Z2347,Z2347⟩,⟨Z3319,(R Z7400 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z730 15),(R Z5108 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2667 36),(R (R Z6805 u68 68) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3579,(R Z7556 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R Z7763 u116 116),(R u1 Z102 1)⟩,⟨Z1064,Z5451,Z1064,Z1064⟩,⟨Z2004,(R Z6374 u88 88),Z2004,Z2004⟩,⟨Z3008,(R Z6979 u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z4812,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1351,(R (R Z5659 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2156,(R Z6563 u118 118),Z2156,Z2156⟩,⟨Z3216,Z7152,Z3216,Z3216⟩⟩,⟨⟨Z579,(R (R Z4972 u76 76) u90 90),Z579,Z579⟩,⟨Z1506,(R (R Z5973 u68 68) u88 88),Z1506,Z1506⟩,⟨(R u102 Z2394 102),(R Z6724 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3380,(R Z7458 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),Z5175,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z6096 u118 118),Z1809,Z1809⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6826 u68 68) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3620,Z7591,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4669,(R Z7827 u116 116),(R u1 Z199 1)⟩,⟨(R Z1179 u88 88),(R (R Z5503 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2060 102),Z6410,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3057 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z394,(R (R Z4845 u48 48) u112 112),Z394,Z394⟩,⟨Z1395,Z5736,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z6604,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3244 63),(R Z7304 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5005 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R Z6002 u68 68),Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R Z6747 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R Z7505 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5221,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6143,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2855,(R Z6847 u68 68),Z2855,Z2855⟩,⟨Z3688,Z7651,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7695 u118 118),(R u1 Z18 1)⟩,⟨Z961,Z5266,Z961,Z961⟩,⟨(R u102 Z1900 102),Z6292,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),(R (R Z6883 u68 68) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4755,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1274,(R Z5539 u90 90),Z1274,Z1274⟩,⟨Z2122,Z6504,Z2122,Z2122⟩,⟨(R u63 Z3127 63),Z7096,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z462,(R (R Z4900 u48 48) u112 112),Z462,Z462⟩,⟨Z1420,Z5840,Z1420,Z1420⟩,⟨(R u44 Z2258 44),(R Z6647 u118 118),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3268 63),(R Z7375 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,Z5066,Z709,Z709⟩,⟨Z1629,Z6042,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R (R Z6791 u68 68) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R (R Z7529 u88 88) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R (R Z7730 u116 116) u118 118),(R u65 Z66 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5419 u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u102 Z1972 102),(R Z6344 u118 118),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2984,(R Z6948 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z305 15),Z4782,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1304,(R (R Z5604 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2144,Z6538,Z2144,Z2144⟩,⟨Z3186,(R Z7125 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R Z510 u90 90),(R Z4935 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R Z5869 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2358,(R Z6706 u116 116),Z2358,Z2358⟩,⟨Z3325,(R (R Z7408 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z5124,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6075,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6809 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R Z7767 u116 116),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5462,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2015,(R Z6386 u88 88),Z2015,Z2015⟩,⟨(R Z3016 u90 90),(R Z6989 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z354,(R Z4818 u90 90),Z354,Z354⟩,⟨Z1369,Z5692,Z1369,Z1369⟩,⟨Z2170,Z6568,Z2170,Z2170⟩,⟨(R Z3225 u118 118),Z7157,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z586,(R (R Z4977 u76 76) u90 90),Z586,Z586⟩,⟨Z1513,(R Z5980 u68 68),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6732 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7472 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5187 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),(R Z6114 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6830 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z7620 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4705,(R Z7831 u116 116),(R u1 Z213 1)⟩,⟨Z1188,Z5507,Z1188,Z1188⟩,⟨Z2084,Z6422,Z2084,Z2084⟩,⟨Z3071,(R Z7066 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z403 u88 88),Z4854,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1399,(R (R Z5743 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2204,(R Z6618 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3250 127),(R Z7310 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z5011 u76 76),Z671,Z671⟩,⟨(R u86 Z1546 86),(R Z6015 u68 68),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R Z6768 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7511 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5228 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u36 Z1831 36),Z6155,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2875,(R (R Z6854 u68 68) u118 118),Z2875,Z2875⟩,⟨Z3706,(R Z7665 u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R Z7709 u116 116),(R u65 Z24 65)⟩,⟨(R Z967 u81 81),Z5295,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1923,Z6310,Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6897,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4764 u48 48) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5566 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2131,Z6510,Z2131,Z2131⟩,⟨(R u127 Z3151 127),Z7107,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z473,(R Z4904 u76 76),Z473,Z473⟩,⟨Z1438,(R (R Z5848 u48 48) u112 112),Z1438,Z1438⟩,⟨Z2312,Z6659,Z2312,Z2312⟩,⟨(R u127 Z3291 127),(R Z7381 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,Z5072,Z716,Z716⟩,⟨Z1645,Z6052,Z1645,Z1645⟩,⟨(R u113 Z2635 113),(R (R Z6796 u68 68) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,(R (R Z7543 u88 88) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7738 u116 116),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),(R Z5428 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6358 u88 88),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2990,(R (R Z6956 u88 88) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),Z4801,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,(R (R Z5634 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u44 Z2148 44),Z6546,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3197,Z7130,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),(R Z4955 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,Z5878,Z1495,Z1495⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6712 u118 118),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3352,Z7430,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),Z5136,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1755 102),Z6087,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2743 113),(R Z6817 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3604,Z7568,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z146,(R Z4049 u76 76),(R (R Z7794 u116 116) u118 118),Z146⟩,⟨Z1130,(R (R Z5490 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2028,(R (R Z6392 u88 88) u116 116),Z2028,Z2028⟩,⟨(R u63 Z3031 63),(R Z7006 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z366,(R Z4825 u90 90),Z366,Z366⟩,⟨Z1376,(R (R Z5703 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2180,Z6575,Z2180,Z2180⟩,⟨(R Z3229 u118 118),(R Z7167 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1524 u22 22),(R Z5990 u68 68),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6736 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,(R Z7489 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),Z5191,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1819 36),Z6126,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2837 127),(R Z6835 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,Z7636,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4734 u76 76),(R (R Z7840 u116 116) u118 118),(R u65 Z232 65)⟩,⟨Z1192,(R Z5514 u90 90),Z1192,Z1192⟩,⟨Z2096,(R Z6444 u118 118),Z2096,Z2096⟩,⟨(R u44 Z3091 44),(R Z7080 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R (R Z5748 u48 48) u112 112),Z1403,Z1403⟩,⟨(R Z2237 u108 108),(R Z6624 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z684,(R (R (R Z5043 u48 48) u76 76) u112 112),Z684,Z684⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6020 u68 68) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6775 u68 68),Z2541,Z2541⟩,⟨Z3505,(R Z7515 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z917,Z5236,Z917,Z917⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6160 u116 116),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2884,(R Z6863 u68 68),Z2884,Z2884⟩,⟨Z3745,Z7672,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3827,(R Z7715 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z977,(R (R Z5303 u48 48) u112 112),Z977,Z977⟩,⟨(R u102 Z1955 102),Z6319,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2956 113),(R Z6918 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4769,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1289,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1289,Z1289⟩,⟨Z2136,(R Z6522 u116 116),Z2136,Z2136⟩,⟨(R u127 Z3162 127),Z7112,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z483,(R Z4918 u76 76),Z483,Z483⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5853 u48 48) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨(R u127 Z3297 127),(R Z7393 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z721,Z5099,Z721,Z721⟩,⟨(R Z1657 u88 88),Z6062,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2655 36),(R (R Z6800 u68 68) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3572,(R (R Z7550 u88 88) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7751 u116 116),(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),Z5440,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1990,(R Z6364 u88 88),Z1990,Z1990⟩,⟨Z2997,Z6971,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),Z4808,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1344,(R (R Z5649 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u44 Z2152 44),(R Z6558 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3209,(R Z7135 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),(R Z4965 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R Z5959 u68 68),Z1500,Z1500⟩,⟨(R u102 Z2383 102),(R Z6719 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3373,(R Z7442 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z747 79),Z5145,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1770 36),(R Z6091 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2755,(R Z6821 u68 68),Z2755,Z2755⟩,⟨Z3616,Z7581,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4355 u48 48) u112 112),(R (R Z7815 u116 116) u118 118),(R u36 Z160 36)⟩,⟨Z1167,Z5496,Z1167,Z1167⟩,⟨(R u36 Z2037 36),(R Z6399 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3049 127),(R Z7020 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z377,Z4835,Z377,Z377⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨(R Z2184 u108 108),(R Z6592 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7171 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4991 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R Z5996 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2514 49),(R Z6741 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z7498 u88 88) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),Z5210,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6132,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u127 Z2847 127),(R Z6841 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,Z7642,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4740 u76 76),(R Z7851 u118 118),(R u65 Z239 65)⟩,⟨Z1202,(R Z5518 u90 90),Z1202,Z1202⟩,⟨Z2109,Z6480,Z2109,Z2109⟩,⟨(R Z3119 u116 116),(R Z7085 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R (R Z5819 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6632,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3258 127),(R Z7340 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R (R (R Z5053 u48 48) u76 76) u112 112),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6024 u68 68) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6779 u68 68) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3514,(R (R Z7520 u88 88) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z943,Z5245,Z943,Z943⟩,⟨(R u36 Z1841 36),Z6252,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6868 u68 68),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3763,Z7684,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29171 ok29171)
