import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s34066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195219) (lf 120958225186866) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1135026965952036954) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1941725) (lf 131953610063926) (lf 1941725) (lf 1941725)) (node (lf 16040911055) (lf 1004421477716131914) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 107213926793251) (lf 9002893914660080746552) (lf 15944059559947)) (node (lf 1417261) (lf 1134986279257047056) (lf 1417261) (lf 1417261)) (node (lf 8120901719) (lf 16912449656) (lf 8120901719) (lf 8120901719)) (node (lf 16577650871) (lf 1044928579017981960) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243022086335799314) (lf 92369916461096) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 135801968418983) (lf 105564391079976) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 891794096455729172) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 14832345243) (lf 100066497855542) (lf 14832345243) (lf 14832345243)) (node (lf 1441222253865320504) (lf 9298167914032467279916) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 128108541542568) (lf 14966931530) (lf 128108541542568) (lf 128108541542568)) (node (lf 3490079) (lf 891810587452260388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3408225) (lf 118760409858116) (lf 1335435)) (node (lf 100617059360903) (lf 8855139796094808195088) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 927847084408291392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 990910671653404760) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246853) (lf 10939924496) (lf 8707836088069808390212) (lf 10537246853)) (node (lf 131403384971407) (lf 819740902141902876) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 1826824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1044932977064558600) (lf 2056315) (lf 2056315))) (node (node (lf 1761431) (lf 963877534184423468) (lf 1761431) (lf 1761431)) (node (lf 66524279119913) (lf 9298122875837170237480) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 122606955348004) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1044916484390027284) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 1135009371618508858) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 117659421818926) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 16375513183) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 1044946171204288548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 118761349382226) (lf 10000375941)) (node (lf 57728185999397) (lf 94567664025616) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222074355730) (lf 1080969471739166784) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 972854491231649800) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 9003056061838852423768) (lf 13892706439)) (node (lf 133603213631667) (lf 7895981175048344272936) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890977949) (lf 127550328922120) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 990902974870536200) (lf 2072701) (lf 2072701))) (node (node (lf 118759605059732) (lf 100060054863924) (lf 118759605059732) (lf 118759605059732)) (node (lf 16845856939) (lf 927836086473228332) (lf 16845856939) (lf 16845856939)) (node (lf 15638241477) (lf 122610311200804) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560090972305744085012) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 981897981551394894) (lf 1826967) (lf 1826967)) (node (lf 5973270537) (lf 1008908577555300404) (lf 5973270537) (lf 5973270537)) (node (lf 139104396091627) (lf 1062950674377728056) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2751602697) (lf 3506553) (lf 7305793456577180106802) (lf 2751602697)) (node (lf 58827831894059) (lf 8043645186436697161744) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215151126) (lf 9298239990318203011150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 107756703219720) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570256915) (lf 1134996726765027356) (lf 5570256915) (lf 5570256915)) (node (lf 64325255864341) (lf 963862685005807656) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827031) (lf 909804096918732812) (lf 1827031) (lf 1827031)) (node (lf 16980549853) (lf 7305676342096147333132) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627467) (lf 131948911951907) (lf 12550627467) (lf 12550627467)) (node (lf 105565599924380) (lf 864785694508711980) (lf 105565599924380) (lf 105565599924380)) (node (lf 16577781959) (lf 990885382885965866) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 882798990016725028) (lf 3408145) (lf 3408145))) (node (node (lf 1581217) (lf 16107462768) (lf 1581217) (lf 1581217)) (node (lf 14698537163) (lf 983092) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007368016167084) (lf 1062957277017636932) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342661) (lf 129753781469226) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3342675) (lf 107764488110136) (lf 286739)) (node (lf 30239724216359) (lf 123158389522528) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970471896088716) (lf 1008906380142968886) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 1062960569982378058) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 105564055560256) (lf 8707836081472738623544) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 7084306414808068325404) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 1135030259722158176) (lf 1794139) (lf 1794139)) (node (lf 70926621122649) (lf 13288128520) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537312403) (lf 94568939159596) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 864783495485456424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1004413777510744084) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 7969885229540465754124) (lf 2056383) (lf 2056383))) (node (node (lf 10805813389) (lf 927848738104918074) (lf 10805813389) (lf 10805813389)) (node (lf 17248559289) (lf 11677368366) (lf 17248559289) (lf 17248559289)) (node (lf 7449976939) (lf 14496292952) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 891813885987192868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 134153572876356) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 6862945479326081286160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16175079631) (lf 123158187999296) (lf 16175079631) (lf 16175079631)) (node (lf 7986913395) (lf 1099000919121363032) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 981891930814890000) (lf 9003074065242245660740) (lf 1171471)) (node (lf 1071961176664260750) (lf 113260167282716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 122607894986760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 972878680487821320) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642887) (lf 1008913530458210348) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 9298167911833444024360) (lf 12416639145) (lf 12416639145)) (node (lf 7315726437) (lf 122607492284452) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 101165002326036) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 13087801408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 138550143057966) (lf 5839118407) (lf 5839118407)) (node (lf 1941613) (lf 1004410480989077554) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 1098997064119549988) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3457393) (lf 134154512400466) (lf 1105927)) (node (lf 128105521160359) (lf 95667175669776) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361344659) (lf 119860592590926) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306159669) (lf 81366276538376) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10035172900632860393480) (lf 927848736091652124) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 9297933724652820332584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980386013) (lf 122604942032908) (lf 16980386013) (lf 16980386013)) (node (lf 14020102025499227619420) (lf 1062977062656868360) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1946378259) (lf 105564055535668) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 1080958476085526572) (lf 138001260109979) (lf 138001260109979)) (node (lf 1099008067021611204) (lf 134155384815652) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3285391) (lf 9002893894868871446548) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 113260637388878) (lf 1318945) (lf 1318945)) (node (lf 7046995977) (lf 1008911876090232884) (lf 7046995977) (lf 7046995977)) (node (lf 139104127639725) (lf 1004411581708681284) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 8560280133385698639910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 7969885250431186681906) (lf 5033271307)) (node (lf 96218878664843) (lf 9298023783451228373008) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441748119) (lf 131955757547606) (lf 119311441748119) (lf 119311441748119)) (node (lf 16913440996) (lf 120952453365768) (lf 16913440996) (lf 16913440996))) (node (node (lf 12013707411) (lf 92362466721827) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 1134999473396023336) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12986944728738600517664) (lf 1044912086343999500) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056879) (lf 108861046964236) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 138549404860468) (lf 1286173) (lf 1286173)) (node (lf 138550948757660) (lf 927836089292013612) (lf 138550948757660) (lf 138550948757660)) (node (lf 1908841) (lf 12819251250) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 11945787428) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 16912769148) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 1135024762163740724) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 909835982755938374) (lf 7584211023) (lf 7584211023)) (node (lf 3490121) (lf 8560172049193664806954) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 118759604551736) (lf 1204357)) (node (lf 30239724199943) (lf 1135039060579942512) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 113262180548666) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 990907379560972370) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940491) (lf 734172510832263184) (lf 9003056044246666379320) (lf 9731940491)) (node (lf 129753983303820) (lf 94568469331996) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398212635) (lf 81370235961352) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 14764703752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691175955) (lf 837764099630121004) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 119858042454056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 1004423673115541524) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 8560262104693537964044) (lf 1958111) (lf 1958111))) (node (node (lf 14832345229) (lf 963877535123947578) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 14967079004) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 972885277557686308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 127556637229126) (lf 2483101701)) (node (lf 1384489) (lf 8264898028930557345808) (lf 1384489) (lf 1384489)) (node (lf 131956429406352) (lf 8855401031261475225664) (lf 131956429406352) (lf 131956429406352)) (node (lf 7718199347) (lf 666609712007053320) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 9002983994349209714758) (lf 5301985295)) (node (lf 32439284441139) (lf 10469965852) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605853) (lf 122608834625544) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 1098979471933243400) (lf 16980599003) (lf 16980599003))) (node (node (lf 14564139159) (lf 1135001675037114412) (lf 14564139159) (lf 14564139159)) (node (lf 11584834533905444192282) (lf 783720896652492844) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852630117) (lf 122608700391460) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 118757188632596) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 1008911880586788928) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 1135002771931463726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722662957) (lf 990889780932476978) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391797) (lf 1099008059235991588) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 134154915053656) (lf 4764917767)) (node (lf 127555698237606) (lf 9664102416) (lf 127555698237606) (lf 127555698237606)) (node (lf 1089990970752647314) (lf 138552290541646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329300533) (lf 891794094777597960) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1224996691971768328) (lf 963877533110681628) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638579237) (lf 8043564134837543878696) (lf 31339638579237) (lf 31339638579237)) (node (lf 1135030266232520860) (lf 1004396184787566604) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599029) (lf 9395535884) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959644171) (lf 1597492) (lf 3959644171) (lf 3959644171)) (node (lf 16980123835) (lf 8264961094718503436332) (lf 16980123835) (lf 16980123835)) (node (lf 7986798663) (lf 1004413778718703654) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 14362632278) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 963883575726948404) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 945863686705791044) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473729) (lf 101166478721066) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11476770955) (lf 3506557) (lf 9002983983354093436978) (lf 11476770955)) (node (lf 102816082649227) (lf 123154966773776) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 131956025983066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 11140382728) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 8264961092519480180776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305049) (lf 122605478903828) (lf 15101305049) (lf 15101305049)) (node (lf 1007711) (lf 120955675049996) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875818004) (lf 927841589735833654) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516151) (lf 131952938975276) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 13154902084) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 13556596772) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 1941707) (lf 102266795671606) (lf 1941707) (lf 1941707)) (node (lf 7449927727) (lf 990900776048754758) (lf 7449927727) (lf 7449927727)) (node (lf 3293515) (lf 8560181056392919564330) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 134152767569976) (lf 1204359)) (node (lf 96218610196615) (lf 702640710196887568) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893197967) (lf 9298167921729048674362) (lf 13893197967) (lf 13893197967)) (node (lf 16175194349) (lf 1062964973599031378) (lf 16175194349) (lf 16175194349))) (node (node (lf 95118293082253) (lf 819744752043212816) (lf 9002902928456405270596) (lf 95118293082253)) (node (lf 11142328850567594852366) (lf 10469408796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855819) (lf 14965571592) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950812216) (lf 828760191729549320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 927848737165393964) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 138549740404776) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 1062972117538930708) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 801722100888141844) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 864786794020339758) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 15839256684) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 972886377069330468) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 120959835799626) (lf 4630618117)) (node (lf 31338833174537) (lf 774698304234946576) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668972421186) (lf 981890279936835648) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 828739301008310280) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 89620667072540) (lf 9003056058540317540434) (lf 13892722831)) (node (lf 63225878437907) (lf 6862963506918730334248) (lf 63225878437907) (lf 63225878437907)) (node (lf 12839492374438441861148) (lf 115455096930312) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250203) (lf 1098986069003108360) (lf 16846250203) (lf 16846250203))) (node (node (lf 14564139169) (lf 981891932828155950) (lf 14564139169) (lf 14564139169)) (node (lf 12550824107) (lf 95669054717996) (lf 12550824107) (lf 12550824107)) (node (lf 7852564517) (lf 122609103093796) (lf 7852564517) (lf 7852564517)) (node (lf 1157563658807279808) (lf 134150351650836) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1564827) (lf 13826023502) (lf 1564827) (lf 1564827)) (node (lf 5973270597) (lf 1008906378532012084) (lf 5973270597) (lf 5973270597)) (node (lf 13429734148749317144620) (lf 882806688410271800) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424567) (lf 101166210285606) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 129757942218856) (lf 11208417415)) (node (lf 32438747504683) (lf 7084369458605781860368) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426915254355) (lf 8265123242996786741326) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724918087124272316468) (lf 91262015537160) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 837761893560385576) (lf 64324987412517) (lf 64324987412517)) (node (lf 778327) (lf 801717705861644300) (lf 778327) (lf 778327)) (node (lf 17249050869) (lf 6789149493632830849036) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550643867) (lf 123151745187875) (lf 12550643867) (lf 12550643867)) (node (lf 12953428125) (lf 105564659515436) (lf 12953428125) (lf 12953428125)) (node (lf 15638257863) (lf 882810541734133802) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 801731996492808228) (lf 3260685) (lf 3260685))) (node (node (lf 10805813393) (lf 14631329882) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 14362001460) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 1004421477313478724) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 115460130095146) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 7305793459875714990136) (lf 13624369291)) (node (lf 8633913991695816810658) (lf 9298122862643030704144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798001593970114710) (lf 15033368672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 11408850952) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 963862690173468712) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 102265856147496) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345441441) (lf 860288693830090772) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105595) (lf 7231952416195958210572) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 1008906383028650038) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 8855401020266358947884) (lf 1564855) (lf 1564855)) (node (lf 132506789388457) (lf 13288333382) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 15570108452) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 1008926174237950042) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906463885) (lf 864791192066850870) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 1062972120894373958) (lf 16175194319) (lf 16175194319)) (node (lf 3440975) (lf 107764085456946) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 127555295051826) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1080987066810892384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1810573) (lf 12214796342) (lf 1810573) (lf 1810573)) (node (lf 16040911023) (lf 990902975072010314) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 94568939282476) (lf 8117459206319666413624) (lf 15944059559941)) (node (lf 24741897609229) (lf 6346436651858344083484) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120967257) (lf 8265123247394833252438) (lf 8120967257) (lf 8120967257)) (node (lf 1112522164304265398) (lf 11945787400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1243022085866012676) (lf 107213658980392) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135801968418967) (lf 8043645199630836695080) (lf 135801968418967) (lf 135801968418967)) (node (lf 942187) (lf 1004411578487455764) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 7969876222341210996748) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 107214598504502) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 1080958476622889004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582760) (lf 14094426194) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522847) (lf 972875381952888868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3440993) (lf 120959433146436) (lf 1597579)) (node (lf 127005875364007) (lf 6346436645261274316816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 9298086860234290741312) (lf 1843407) (lf 1843407)) (node (lf 17248952553) (lf 1044953867785855064) (lf 17248952553) (lf 17248952553))) (node (node (lf 11610988677) (lf 13087408144) (lf 9002983993249698086980) (lf 11610988677)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 97862910623752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 1098976173398310920) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 981879287706239020) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 8855419032465845207080) (lf 66524816023593) (lf 66524816023593)) (node (lf 1597603) (lf 1564708) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 91269397528596) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 1135014320964337722) (lf 188431) (lf 188431)) (node (lf 15369543813) (lf 123156980039726) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 860288695843356722) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 1062964968028782628) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 120960372670546) (lf 13221601413)) (node (lf 57727112224777) (lf 7895981161854204739600) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361377491) (lf 9298239982621621616704) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 990868890009567240) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 9003074076237361938520) (lf 13892968591)) (node (lf 133602945163411) (lf 8264916056523206393896) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 129749620613128) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 1044953867785797640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118759605141654) (lf 107214597963828) (lf 118759605141654) (lf 118759605141654)) (node (lf 16845856923) (lf 11543150636) (lf 16845856923) (lf 16845856923)) (node (lf 16443613413) (lf 127550328922148) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 1008919577168183374) (lf 1564815) (lf 1564815)) (node (lf 7047012361) (lf 1080966172666970164) (lf 7047012361) (lf 7047012361)) (node (lf 16175177963) (lf 1098983324787834936) (lf 16175177963) (lf 16175177963)) (node (lf 3440955) (lf 129753513033766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 7748515314347014651954) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 8265006115321614434320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215052822) (lf 1135020364117508174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16913441010) (lf 108856349065224) (lf 16913441010) (lf 16913441010))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 981877083783725096) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827023) (lf 1004413776973873164) (lf 1827023) (lf 1827023)) (node (lf 16980484317) (lf 97865930522636) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698111115) (lf 131952334995508) (lf 14698111115) (lf 14698111115)) (node (lf 138551351525548) (lf 9298023798844391161900) (lf 138551351525548) (lf 138551351525548)) (node (lf 16577781927) (lf 1004423674591936554) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 891806189405683748) (lf 3457297) (lf 3457297))) (node (node (lf 1843361) (lf 16107044931) (lf 1843361) (lf 1843361)) (node (lf 15772278987) (lf 16912449588) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 1062957271447494724) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 134151828045866) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 108863999754296) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1135030262339436640) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 1080963974181027894) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1062972121162809418) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997286160605194) (lf 113260637044803) (lf 8560280143281303289912) (lf 9887652997286160605194)) (node (lf 11611234445) (lf 92369446043676) (lf 11611234445) (lf 11611234445)) (node (lf 51133398278219) (lf 1135039055815180400) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122617) (lf 13556596744) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537312389) (lf 107213926858796) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 9298023796645367906344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1004418175557320724) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 8560181039900245147660) (lf 2023663) (lf 2023663))) (node (node (lf 14832378013) (lf 12483584058) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231119008) (lf 1008901980485484590) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 14967046232) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 972878680487821348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3539297) (lf 111063962566726) (lf 1089541)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974497) (lf 131954281152576) (lf 1974497) (lf 1974497)) (node (lf 7852679251) (lf 1044956066809110620) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 8117540278809540624454) (lf 3154255887)) (node (lf 1071961176664227982) (lf 119857237147676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 107764957872136) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 990893079265738760) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 1080971124496269356) (lf 14429905047) (lf 14429905047)) (node (lf 12953526441) (lf 1080956277599633448) (lf 12953526441) (lf 12953526441)) (node (lf 7852597349) (lf 105015708942372) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 107762072190996) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 963875884313002048) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 9298122879135705120814) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 909832140035276850) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 1062970465587003428) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 120960775323736) (lf 2617319431)) (node (lf 12349415590) (lf 819734300642934800) (lf 12349415590) (lf 12349415590)) (node (lf 1089990970954113218) (lf 123159127523406) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329415221) (lf 9932275720) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224988445433233416) (lf 10940022812) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089971177395601554) (lf 783718697629237288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101304989) (lf 1004393985764278284) (lf 15101304989) (lf 15101304989)) (node (lf 14020102025499227553884) (lf 1099005860212703240) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959660571) (lf 113260637044788) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7084369473998944649260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 12819152934) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 7969885233938512265236) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 113262784872526) (lf 2214830097) (lf 2214830097)) (node (lf 7047159817) (lf 1080969471201902644) (lf 7047159817) (lf 7047159817)) (node (lf 15906726061) (lf 909834889686761540) (lf 15906726061) (lf 15906726061)) (node (lf 3375425) (lf 9003001991155533185062) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 8560181060790966075442) (lf 5033517067)) (node (lf 129204361732267) (lf 113259361976336) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415303) (lf 14362280022) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 127550328438792) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 92369915904040) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 6863008542915004121128) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537184) (lf 1062926485121916940) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 111060070252556) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521677) (lf 138551552344116) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551351410844) (lf 117659287601196) (lf 138551351410844) (lf 138551351410844)) (node (lf 62129454243881) (lf 12819300408) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227925) (lf 12348489764) (lf 3227925) (lf 3227925))) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 1080987063388209204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1004413780866187334) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 8707746001783609655338) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 120958627840056) (lf 1335429)) (node (lf 56628540203047) (lf 138549404860536) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644899552838074382) (lf 123157785346106) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200723048) (lf 990907373118521426) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537246859) (lf 756694357259911184) (lf 9003074058645175894072) (lf 10537246859)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 122605478772744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 15570108424) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838659603) (lf 878304193461829676) (lf 5838659603) (lf 5838659603)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990887) (lf 1044916484390510612) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 9002983962463372509196) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 981886984287633466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 819750797746552878) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 15570108479) (lf 8255266891) (lf 8255266891)) (node (lf 3211559) (lf 1044942872669356068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 129755660517446) (lf 4630585349)) (node (lf 31338833174565) (lf 8855193839290336739344) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 963875881427320896) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 76968229961736) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 878294296783290396) (lf 8707908146763358076998) (lf 9731956875)) (node (lf 32439150206995) (lf 138548935098396) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725987057693) (lf 111057050353672) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 972885277557686280) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458901) (lf 1135014320024813612) (lf 12416458901) (lf 12416458901)) (node (lf 11585104751532957909034) (lf 6715398563727063498796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315693637) (lf 108858027065380) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 120956211920916) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 1008911876090257472) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 837769590141796404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 1004423675128807474) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 93469628776486) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 127558113624156) (lf 4765048839)) (node (lf 127555698237606) (lf 963849490866274320) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056095482002) (lf 8043744299713359953998) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 972858889278226440) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956877) (lf 981874339434151964) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579221) (lf 8264925063722461151272) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826911) (lf 12818939916) (lf 1826911) (lf 1826911)) (node (lf 16980599021) (lf 882782497342259212) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107389979) (lf 117660831105076) (lf 6107389979) (lf 6107389979)) (node (lf 12550774941) (lf 819749698234925100) (lf 12550774941) (lf 12550774941)) (node (lf 6912794663) (lf 1062940778773078054) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 14362894422) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 1008919572671742004) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 945863680263340100) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 107763548586026) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 8560280139982768406578) (lf 11476787339)) (node (lf 129205167055019) (lf 131951059927056) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191327264458147414166) (lf 14630715482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 828753594659684360) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 927848736896958504) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 819747499211669544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345474265) (lf 12819005460) (lf 141302345474265) (lf 141302345474265)) (node (lf 974959) (lf 127552744914956) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875817996) (lf 12215148598) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516143) (lf 11543707692) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 13154115652) (lf 7584161833) (lf 7584161833)) (node (lf 3375389) (lf 14093533220) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 1663117) (lf 105565330604086) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 8707755008982864412714) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 108864805060676) (lf 1335431)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 113262583201856) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 1062964968028889170) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537279629) (lf 837759150552727568) (lf 8560199085085080240196) (lf 10537279629)) (node (lf 11142328850567594819598) (lf 1008892084880834588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410684874907) (lf 91265840758792) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643491687329514818043960) (lf 882803388063301640) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237139) (lf 11544059948) (lf 1237139) (lf 1237139)) (node (lf 66524279136297) (lf 8265105207707556298792) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925315) (lf 1098983322371915796) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 882786895388770324) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 1080971125435793466) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 113261375242286) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 15838576735) (lf 15906726059) (lf 15906726059)) (node (lf 3506473) (lf 1044943972181000228) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 127556905664586) (lf 2483200005)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470404365078690807826) (lf 8855446067257749012544) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 882782497342062600) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 107212853116956) (lf 8560280160873489334360) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 7084324435803647606824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567320846287716380) (lf 118753631862792) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846250171) (lf 972886377069330440) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402580) (lf 1080971124630487086) (lf 101165808402580) (lf 101165808402580)) (node (lf 12550824091) (lf 8264925065921484406828) (lf 12550824091) (lf 12550824091)) (node (lf 6778560549) (lf 122609640030244) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 7231925398996240449556) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 963883580894396494) (lf 1826971) (lf 1826971)) (node (lf 7047012421) (lf 1080963973643681844) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314407980) (lf 1004411580903374904) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506487) (lf 107763280150566) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 134155988795496) (lf 13355901063)) (node (lf 32438613270539) (lf 819734305072136208) (lf 32438613270539) (lf 32438613270539)) (node (lf 48934106587159) (lf 8855419053356566134862) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936101522781798452) (lf 294920) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 1080971123422527516) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 864783491727261736) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 882810539720867852) (lf 778319) (lf 778319)) (node (lf 17249050861) (lf 8560036924712169029644) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698127515) (lf 123156241842228) (lf 14698127515) (lf 14698127515)) (node (lf 16980123821) (lf 7896071249239915102252) (lf 16980123821) (lf 16980123821)) (node (lf 15638257831) (lf 882798991828877354) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 828753594659684388) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 15033720928) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 14630469684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127590573) (lf 990899676537126980) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 118758665027626) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624500363) (lf 3506559) (lf 7969876246530466807864) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 8855446040869469945872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 882798990016725000) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 1008913530189774888) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 7896044225443127574568) (lf 135802102669491) (lf 135802102669491)) (node (lf 9445746397716005191840) (lf 882810540257738772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105591) (lf 7305739392490930634764) (lf 2105591) (lf 2105591))) (node (node (lf 10537361557) (lf 1008913531129298998) (lf 10537361557) (lf 10537361557)) (node (lf 1564847) (lf 963864886311043116) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 14966898758) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522845) (lf 15838576676) (lf 3522845) (lf 3522845))) (node (node (lf 29139809902597) (lf 1008926176385433690) (lf 29139809902597) (lf 29139809902597)) (node (lf 1810629) (lf 9298023804341949300790) (lf 1810629) (lf 1810629)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287)) (node (lf 3457359) (lf 111062620389426) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 129754318340146) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1080987068958376032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1941645) (lf 138550679928886) (lf 1941645) (lf 1941645)) (node (lf 16040714415) (lf 1044946171204460618) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 10939293748) (lf 8707755016679445807160) (lf 24740957921293)) (node (lf 59926403964965) (lf 756690502795198492) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101272279) (lf 9298239994716249522262) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393817) (lf 12348489736) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10182836931262867980292) (lf 1134999476013858856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 909832138022010900) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 10805813397) (lf 864793393975787578) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320480) (lf 819750793317351470) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 131957033566376) (lf 14966997074) (lf 131957033566376) (lf 131957033566376)) (node (lf 3178789) (lf 1044932977064558628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3473761) (lf 127556503011396) (lf 1335443)) (node (lf 127005338427527) (lf 756683905725431824) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974479) (lf 117660629778496) (lf 1974479) (lf 1974479)) (node (lf 1153054011731837160) (lf 1062968266563772504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611119757) (lf 963859940119330832) (lf 8707908145663846449220) (lf 11611119757)) (node (lf 855780147877691534) (lf 8265006121918684200988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 105015708942344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 882806686598234120) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 8855446054063609479208) (lf 106115288719529) (lf 106115288719529)) (node (lf 8929278100447367282850) (lf 778276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 93468420816916) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 927847087293972544) (lf 778263) (lf 778263)) (node (lf 125357547602052) (lf 131953073193006) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 1044953867785797668) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 127557442535506) (lf 13221666949)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953375891) (lf 1135012667536113728) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 1044912086343319560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 9003056064037875679324) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 8855211866882985787432) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 134155384815624) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 1062968266563715080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118759605141652) (lf 102265520603188) (lf 118759605141652) (lf 118759605141652)) (node (lf 102816351084699) (lf 963864884029063212) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 129749620613156) (lf 15906676933) (lf 15906676933)) (node (lf 3252619) (lf 7969876226739257507860) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 1008919579315667022) (lf 1826959) (lf 1826959)) (node (lf 7047159877) (lf 927847081589604404) (lf 7047159877) (lf 7047159877)) (node (lf 132507057873069) (lf 891820491177246788) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506491) (lf 134151559610406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3187075) (lf 8560172053591711318066) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 8855301925681393827856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748167) (lf 119861129461846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654372) (lf 111055640756232) (lf 16443654372) (lf 16443654372))) (node (node (lf 10134659219) (lf 774711505823563816) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 1008898681950601256) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1843297) (lf 1004418175020449804) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 101164465455116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 131948912074804) (lf 14698373275) (lf 14698373275)) (node (lf 138551351525532) (lf 113261241024556) (lf 138551351525532) (lf 138551351525532)) (node (lf 15503777959) (lf 1062942977796333610) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 909820588183601188) (lf 3490065) (lf 3490065))) (node (node (lf 12953329809) (lf 16107724912) (lf 12953329809) (lf 12953329809)) (node (lf 13893197963) (lf 1008923970718318644) (lf 13893197963) (lf 13893197963)) (node (lf 7584211051) (lf 1098986074036666436) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 7305793452179133595690) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 111063023042616) (lf 1106053)) (node (lf 30239321546759) (lf 1135030264486920288) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322848423038629232654) (lf 1135007169977974838) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13577380161132323242088) (lf 1099000918181838922) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 123156241842243) (lf 9003002001051137835064) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 8855193845887406506012) (lf 15906218155) (lf 15906218155)) (node (lf 51133398278171) (lf 122607492390962) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528306077785) (lf 14093533192) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 819749701120606252) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 113260972589096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 972858889748545556) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 8707754992490189996044) (lf 2023647) (lf 2023647))) (node (node (lf 10537312397) (lf 13087752250) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 1080959575597154350) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 14765514844) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 1044936275599491108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3162467) (lf 118760544075846) (lf 872488965)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843345) (lf 12885884992) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 1062970465587028060) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1008913528579162128) (lf 8560262136579375169606) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 123155772080156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 107758515421192) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 1044936275599491080) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416376981) (lf 94568939716652) (lf 12416376981) (lf 12416376981)) (node (lf 105565532897448) (lf 9298239969427482083368) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047258181) (lf 122607894986788) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 108861583835156) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 981890282822516800) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 1008901982096457774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478765) (lf 1004418177570586674) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309875) (lf 1062977062656868388) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 127557845188696) (lf 4764803079)) (node (lf 127555698237606) (lf 864770297587728400) (lf 127555698237606) (lf 127555698237606)) (node (lf 981902380672499858) (lf 131955220676686) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867109) (lf 801722100888010760) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971784716) (lf 13087506460) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1089973376418857106) (lf 7084333443002902364200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103322218653) (lf 860280996711710732) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025498824900700) (lf 666609713080860684) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107144219) (lf 113262784528436) (lf 6107144219) (lf 6107144219)) (node (lf 12953542829) (lf 7600878308063751618604) (lf 12953542829) (lf 12953542829)) (node (lf 7047274567) (lf 1004403883113906214) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 8560181044298291658772) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1135020366734786638) (lf 4362346525) (lf 4362346525)) (node (lf 1477237858288320520) (lf 1135012667535654964) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 139104396091621) (lf 909834883244310596) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 8707908129171172032550) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 9002902918560800620594) (lf 9597722763)) (node (lf 102815948431499) (lf 117657408552976) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311441649815) (lf 138552827412566) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147507) (lf 134148203511816) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 92363473453096) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 7084369471799921393704) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1062972117002059788) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 115458116829196) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 119858310889516) (lf 532543) (lf 532543)) (node (lf 62129454227497) (lf 12348809272) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277077) (lf 13153894436) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 981902379597906006) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 1135030259721961524) (lf 1663173) (lf 1663173)) (node (lf 7449960527) (lf 945864786217418822) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 9002893906963499352106) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 127555697705016) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 138551552344184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 131953878499386) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 1004423677276291154) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11610988683) (lf 774708755769425936) (lf 7969885260326791331908) (lf 11610988683)) (node (lf 11142112669538808283150) (lf 819740897712701468) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608357357895706) (lf 12818087944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 15838576648) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175943) (lf 864785697394393132) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136309) (lf 131952670539816) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892547) (lf 1062954525352886292) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 8707908114877520871436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 981891933633462330) (lf 270363) (lf 270363)) (node (lf 680003) (lf 102266258800686) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 15570821224) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 1062957271447273508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 134153707094086) (lf 1409392645)) (node (lf 22542605918217) (lf 756683910288834576) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618214931) (lf 9298122889031309770816) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 747674506507681800) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 774708756574732316) (lf 9003056051943247773766) (lf 9731956871)) (node (lf 63225878454323) (lf 774711498374479912) (lf 63225878454323) (lf 63225878454323)) (node (lf 1567320846489067610) (lf 122609103093768) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315739) (lf 1044942872669356040) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942549) (lf 11678277678) (lf 14563942549) (lf 14563942549)) (node (lf 11585104751532957909018) (lf 6862972516317008347180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 122608834625572) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 127553281785876) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269911) (lf 1135012670153392192) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 864791188308672564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 1044932977064927282) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 8560054953404329705510) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 129757136912476) (lf 11208351879)) (node (lf 15570763945) (lf 1008885487811067920) (lf 15570763945) (lf 15570763945)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 1044916484389896200) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805715085) (lf 981891931620196380) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864371) (lf 8855220874082240544808) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 9396019212) (lf 794719) (lf 794719)) (node (lf 16980599005) (lf 891789696731217932) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361555) (lf 119857706909748) (lf 10537361555) (lf 10537361555)) (node (lf 16980074669) (lf 7084387488397454164012) (lf 16980074669) (lf 16980074669)) (node (lf 16040927463) (lf 12819185706) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 9003056024455457079316) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 14630469667) (lf 6510092321) (lf 6510092321)) (node (lf 50033081278475) (lf 1080977167783411764) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091565) (lf 1004418178778546244) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 108863060230186) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 9003001997752602951730) (lf 13624270987)) (node (lf 129204361715851) (lf 9664659472) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061571222) (lf 138553095848026) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 1044926379994693640) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 11275624488) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 9297978760649094119464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821465) (lf 14966489108) (lf 17248821465) (lf 17248821465)) (node (lf 909407) (lf 129751768203276) (lf 909407) (lf 909407))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 138550008840236) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 14966882372) (lf 8121032745) (lf 8121032745)) (node (lf 3391773) (lf 14496235556) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 117660831383638) (lf 1400995) (lf 1400995)) (node (lf 14832722117) (lf 8265006136212335362102) (lf 14832722117) (lf 14832722117)) (node (lf 16175194347) (lf 1044943972181205062) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 8560199070791429079082) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 111063828348996) (lf 1597575)) (node (lf 100616656707719) (lf 85771570872336) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165199) (lf 8043708263219759530048) (lf 13893165199) (lf 13893165199)) (node (lf 141303419347177) (lf 1062972121699680338) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11611021453) (lf 864780748316999696) (lf 8117540277710028996676) (lf 11611021453)) (node (lf 96218744414351) (lf 1080949679992504348) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 1564680) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445145505848) (lf 891810587452260360) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (node (lf 35737953542185) (lf 8855401018067335692328) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 891794094777729044) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 102265521111098) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 8265069182209072152622) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 15839518828) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1062958370958917668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 129755928952906) (lf 4630683653)) (node (lf 57727112241161) (lf 6862963493724590800912) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512451469747699730) (lf 1008911877701107776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 891789696731021320) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 9003002018643323879512) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 7600833269868454576168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101305051) (lf 120952655151112) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 1062958370958917640) (lf 16846119099) (lf 16846119099))) (node (node (lf 118757994446996) (lf 107214061633582) (lf 118757994446996) (lf 118757994446996)) (node (lf 16845856947) (lf 819749693805723692) (lf 16845856947) (lf 16845856947)) (node (lf 15906709733) (lf 122610042732580) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 7305712375291212873748) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 4765294601) (lf 1135007169977434164) (lf 4765294601) (lf 4765294601)) (node (lf 13429788191944845590572) (lf 1004418177973239864) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 118758396592166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 134156257230956) (lf 13356032135)) (node (lf 58827831877675) (lf 102264245534736) (lf 58827831877675) (lf 58827831877675)) (node (lf 65426915254343) (lf 1008919574282502222) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250566708) (lf 97859890610184) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570207763) (lf 89620667629596) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 927833887449972776) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843423) (lf 882782499154460684) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 93467883945996) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550627475) (lf 123151745310772) (lf 12550627475) (lf 12550627475)) (node (lf 16980123805) (lf 8265006130714777223212) (lf 16980123805) (lf 16980123805)) (node (lf 16040911047) (lf 1004411579963850794) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 1044926379994693668) (lf 3326221) (lf 3326221))) (node (node (lf 15100813469) (lf 15033983072) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 15033172020) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906676909) (lf 1004423676336767044) (lf 15906676909) (lf 15906676909)) (node (lf 3260741) (lf 120957688315946) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 8560172056890246201400) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 1008885489422041104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510288983) (lf 16107110512) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 891806189405683720) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 1080956280485314600) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 8264979106917989695528) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 882786897200971796) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 7969822179145682452492) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 1080963977066709046) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461608) (lf 13557555274) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359007) (lf 16375513124) (lf 3359007) (lf 3359007))) (node (node (lf 88253503491431971867082756) (lf 1080983770423492698) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1941701) (lf 113261912113206) (lf 1941701) (lf 1941701)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 115460666966066) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155659) (lf 3293523) (lf 134152364916786) (lf 155659)) (node (lf 1368103) (lf 123156242038880) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 8855401025763917086774) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 1062960575552520266) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 102265520676922) (lf 8560262128882793775160) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 6715371533333206204444) (lf 59926403964941) (lf 59926403964941)) (node (lf 15034163414) (lf 1080987063925211232) (lf 15034163414) (lf 15034163414)) (node (lf 66528440393785) (lf 13153894408) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243022086335799300) (lf 1135014319756378152) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 909808494965243924) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 8707745985290935238668) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 927843788759089210) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526433) (lf 864786790262145070) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 14497079384) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 882806686598234148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3490145) (lf 129755526299716) (lf 1597587)) (node (lf 6715398561535624495238) (lf 6715371526736136437776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695889) (lf 119859653066816) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 1062972122102333528) (lf 1990771) (lf 1990771))) (node (node (lf 6346382602072256233604) (lf 981874338628845584) (lf 9003056050843736145988) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 864776898415689756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 101161445556232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 891813885987192840) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 1008898683561574440) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 1826852) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 97866467393556) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 12886237248) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 11677925422) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 882803389875388466) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 1062968266563715108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 107762072780933) (lf 3441009) (lf 129756465823826) (lf 107762072780933)) (node (lf 10920940896786378440712) (lf 774698308798349328) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605092909203) (lf 117661569302606) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 1062926485121237000) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 927831143905607708) (lf 9003074085033454960744) (lf 1187857)) (node (lf 837769598262853778) (lf 774711502937882664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103053766813) (lf 76972189581324) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619436) (lf 1098997064119549960) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1269787) (lf 107214866432052) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1008900880973856812) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 129757338239012) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 8560172037099036901396) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973254153) (lf 12885426228) (lf 5973254153) (lf 5973254153)) (node (lf 16980484331) (lf 891820484734795844) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 8560118003799113007142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 9002893911361545863218) (lf 2885787659)) (node (lf 102816082665643) (lf 864770301345923088) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415315) (lf 123159664394326) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908754148) (lf 118753161674760) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403094675) (lf 878296496611885096) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 1080956277062271016) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12987084341976450695256) (lf 990868890211549196) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056887) (lf 107761535320076) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 131954482479156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671697289372) (lf 7896134299634698403884) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9076870068535266164902) (lf 1062972119015325738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 990885382684229668) (lf 3522833) (lf 3522833))) (node (node (lf 15101075617) (lf 1597560) (lf 15101075617) (lf 15101075617)) (node (lf 15772377291) (lf 1080981565829988404) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 1099000917779185732) (lf 7584211047) (lf 7584211047)) (node (lf 3457353) (lf 7969876238833885413418) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 115461069619256) (lf 1138821)) (node (lf 56628540153895) (lf 131954482544752) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920488879339945998) (lf 8855301948771138011194) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 1004421478253002834) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605188) (lf 138549404860483) (lf 8707908139066776682552) (lf 9887652997286160605188)) (node (lf 15906218125) (lf 756690507358601244) (lf 15906218125) (lf 15906218125)) (node (lf 67626206978123) (lf 105012755791880) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 14496235528) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 878301994438541356) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 927833890268758056) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 990873288258060308) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 8560199054298754662412) (lf 2023615) (lf 2023615))) (node (node (lf 14832345237) (lf 963872585778118714) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 14764728412) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 891820483057057828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 120959567364166) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 8043537100045640073232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 138551351017536) (lf 1974417) (lf 1974417)) (node (lf 7986896979) (lf 1062977062656868447) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 8707836089169320017990) (lf 3154239499)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 122608700391432) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 1062950674377408520) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860629) (lf 107213927415852) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 1134999473396580392) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 107758515421220) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 111060607123476) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 1008911876090232867) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 9298239972726016966702) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 1004421476105519154) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375413) (lf 1099005860212703268) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3539313) (lf 129756868477016) (lf 2617434119)) (node (lf 15570641062) (lf 927820693310439440) (lf 15570641062) (lf 15570641062)) (node (lf 1089988771729391762) (lf 13825409102) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867061) (lf 882786895388639240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784712) (lf 963859940924637212) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 95668786282536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353181) (lf 765688908842614796) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 81373255860236) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644179) (lf 548916) (lf 3959644179) (lf 3959644179)) (node (lf 12953542813) (lf 100067101294636) (lf 12953542813) (lf 12953542813)) (node (lf 7047274535) (lf 882796792805621798) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 9002902902068126203924) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 1135020368882270286) (lf 6509830173) (lf 6509830173)) (node (lf 1477237858288304136) (lf 13825065012) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16175177957) (lf 1004413780731969604) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 97867943788586) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10403029131) (lf 3441021) (lf 8560262125584258891826) (lf 10403029131)) (node (lf 129205167038635) (lf 119856431841296) (lf 129205167038635) (lf 129205167038635)) (node (lf 135804116164807) (lf 123159932829786) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 765703198936973320) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 7896026211044618059816) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450662432) (lf 81370236092436) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 118756651761676) (lf 1007727) (lf 1007727))) (node (node (lf 10477894764999764770828) (lf 864791194952532022) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 123156845821996) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 13153894463) (lf 8121098345) (lf 8121098345)) (node (lf 3293461) (lf 13288128548) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 1008923975214694486) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 1135039055815114804) (lf 1810635) (lf 1810635)) (node (lf 7449927759) (lf 1004418178912763974) (lf 7449927759) (lf 7449927759)) (node (lf 3260747) (lf 7969885246033140170794) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 129754720993336) (lf 1138823)) (node (lf 100617059377319) (lf 6198808649475800924176) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714443) (lf 138550948364346) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 1044950569250971730) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940485) (lf 89619861766160) (lf 8707755023276515573828) (lf 9731940485)) (node (lf 11142328850567594852390) (lf 864776894657495068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 138003542139091) (lf 6375637000) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 16375513096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659591) (lf 927836092177694764) (lf 5838659591) (lf 5838659591)) (node (lf 35737953558569) (lf 11275272232) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892515) (lf 1062930883168428052) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 9932406804) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 1008908582051905594) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 15571083368) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 1098986069003108388) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 118760812511306) (lf 2483134469)) (node (lf 57727112241189) (lf 9297915697060171284496) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026183699) (lf 8855419045659984740416) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662547) (lf 9395339272) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 878296495806578716) (lf 9003056054142271029322) (lf 11745239183)) (node (lf 63225878470707) (lf 6715389554328785485864) (lf 63225878470707) (lf 63225878470707)) (node (lf 1567305453124927516) (lf 115461539381256) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315707) (lf 1062957271447273480) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139157) (lf 13087653934) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957843482) (lf 7084333445201925619756) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564549) (lf 111057050353700) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 129752305074196) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 13825761358) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 12214255668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 1062954527366152242) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 97867675353126) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 134155183489116) (lf 13355835527)) (node (lf 1400875) (lf 1080943082922737680) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 963883578008715342) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681396) (lf 1098959680723648520) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 87970662170764) (lf 1008895937198424092) (lf 87970662170764) (lf 87970662170764)) (node (lf 29140480991253) (lf 819747494782468136) (lf 29140480991253) (lf 29140480991253)) (node (lf 778331) (lf 14966423564) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 990868890009763852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 119859854393396) (lf 10537361547) (lf 10537361547)) (node (lf 16980074653) (lf 102266124582956) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 14966669354) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 11140382756) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 14631067738) (lf 1319069) (lf 1319069)) (node (lf 12175328519692063694914) (lf 1135020364117164084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177901) (lf 972885278027612228) (lf 16175177901) (lf 16175177901)) (node (lf 3547567) (lf 111062083518506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476885643) (lf 3383707) (lf 9003056040948131495986) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 138548129792016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061472918) (lf 131956428636256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 1062940778772611080) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7084387486198430908456) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272225) (lf 860285395295158292) (lf 15101272225) (lf 15101272225)) (node (lf 115457138689183988937637950) (lf 134149814779916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164982626875768844) (lf 981891933365026870) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564859) (lf 8265105209906579554348) (lf 1564859) (lf 1564859)) (node (lf 132506789404841) (lf 13289119814) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473693) (lf 14764703780) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 13624713357) (lf 8855301946572114755638) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 1062958370959122502) (lf 16175194343) (lf 16175194343)) (node (lf 3408207) (lf 101167015591986) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 115461874925636) (lf 1204363)) (node (lf 127005875314855) (lf 8264843985735028801552) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040714383) (lf 8855365002464456196160) (lf 16040714383) (lf 16040714383)) (node (lf 16175177961) (lf 1099000918718709842) (lf 16175177961) (lf 16175177961))) (node (node (lf 95118293049477) (lf 927831143100301328) (lf 8560262135479863541828) (lf 95118293049477)) (node (lf 131403384971431) (lf 7084369465202851627036) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407790235) (lf 778248) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955257345633878072) (lf 972875381952888840) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1499287) (lf 963864889196724268) (lf 1499287) (lf 1499287)) (node (lf 66524816023605) (lf 963862687287787560) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 122606686879780) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 972858889278357524) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 107214866939962) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 16376127604) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 1098987168514752548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 134153975529546) (lf 4630814725)) (node (lf 31338833158153) (lf 7084324422609508073488) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668770955282) (lf 9298167925027583557696) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 909804095508938760) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 8707908156658962727000) (lf 11745222791)) (node (lf 102816619585683) (lf 94569274638376) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218715) (lf 122610311200776) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 1098987168514752520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320429716) (lf 100059182432291) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550758555) (lf 864785690750517292) (lf 12550758555) (lf 12550758555)) (node (lf 16443580645) (lf 120952655151140) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 7969795161945964691476) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 981897979403911246) (lf 1564823) (lf 1564823)) (node (lf 7047159879) (lf 12482723892) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314358828) (lf 1044936275599810616) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359035) (lf 120957419880486) (lf 3359035) (lf 3359035)))) (node (node (node (lf 891803995751956615) (lf 3473785) (lf 7231952437086679138354) (lf 891803995751956615)) (node (lf 32438747488267) (lf 105562780467216) (lf 32438747488267) (lf 32438747488267)) (node (lf 65426780905495) (lf 9298167932724164952142) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908754148) (lf 101158828146696) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570224147) (lf 107212853674012) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864357) (lf 11274715176) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 16980549869) (lf 7231889365801174908940) (lf 16980549869) (lf 16980549869))) (node (node (lf 14698111123) (lf 123158389325876) (lf 14698111123) (lf 14698111123)) (node (lf 16979959965) (lf 8855301941074556616748) (lf 16979959965) (lf 16979959965)) (node (lf 16040911015) (lf 909820589593149482) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 11408850980) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 16107044899) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 16107044916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484269) (lf 1044942872669577284) (lf 16980484269) (lf 16980484269)) (node (lf 3293509) (lf 127554758180906) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 89619861889040) (lf 8707746009480191049784) (lf 1155085)) (node (lf 8633913991695749628042) (lf 9298167898639304491024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526963769431) (lf 138554572243056) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 972870983906312200) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243008891726479364) (lf 1080971124227833896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 8855274917277769089064) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 1004410478975811604) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 8560117989505461846028) (lf 2105567) (lf 2105567))) (node (node (lf 10537361549) (lf 1080971125167358006) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047669792) (lf 1008900882584829996) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1080992019110461608) (lf 13556768842) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473695) (lf 882803388063301668) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044227608610) (lf 1135026963804553306) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613965) (lf 123157516910646) (lf 1613965) (lf 1613965)) (node (lf 16040943791) (lf 972888576562495562) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 118759201898546) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p34066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a28dfc1d5237d43e626f90f88717079c1c5517f89c245fa8d1c1f52345466e1ce919aa3bf074c8b050c98e5643228bcc59522f1456e321915aa2170e3c88551218a6a4482884c1f7221144ee1b7913aa1f70dec87d51c38a820e9286dc4c721b50a9e1bd82a6855b0dec156442189c6108213bc1f504ed09ee0fa827a84f307d413c44a189be12821f5c39b07d519a60fb8668860f0de4183430b86f20c2a186c3790619112e1ce844a86970ddc1a5422d83e608b2114c1f3045108be0f9822e84fb07d413e42c783ee0b1a165c1f70595114e1ce8452889b0e74226422783e6089a1dac399076911e6270847888ef138423b447589c211d2182c37906090c261bc8308859f07dc16742c983ee0b22166c1f7059909fe0fa827e876f0e641db43b387320eca1d7c399075d0ec61cc83b088a30e74228447189c211c2239c4e108e513ee26e84fa8953137c25444a589be1292251c4df0945129e26f84a6a3430e648e15199873a46628c3c1f5230d148e29191a0a2071384881513583ee44d2888c379222116fe0f985bea3bb14fc8e651db8a7e19828ecc0db0576457c08251d780aa08aa8eacf7d0d863dda8e9c17b038d1dbe40e876f0205474628986608f2f21743cb47b990ba1ee28e7c055038d47362fd8624a39745c442a51c980aa470411551c78b82173429251c58e2a0a8c0e351c380ba15941db51c1817e02ec01451bf89aa1cac275444f873a113a8dec53d0b0146ee0e7882b02e21dee3eb877aa34f07548d351b983be04ea277c4d509dd46de27084dd090d46d62ad8580a36717dc2fa8524a3630de408f8304a35f055401451ad9046216e42e885aa357156c2be51a98df61c0c372444f8c8603d422751a789aa1cac27591a5a2822bca8d1c39b0b4a14928d0c515003a08b28cfc1ab036a04ea8cec58f00ce141413188350f431f243d0519b81d611428ccc4df09c2112a8cbc5630abe1c5215dc1f1057546560eb813aa3270e74075844ea26f1cb489b5191873a113a8c7c1df0285463608f830aa3170e642ac83b2a1d707cc2ad82288f4743ac3d1518981560a6a8c3c5a500f609f28c2c7190c9e1b22155c37b0555460e8c18264a15b0a9c84fc6030bfe1492132c1ef00ce099284ad0ad213e0f0c84a479d850e1e72856c3c9077a42b21c5c7370715105e20b83eaa30743a43aa51818e361b228bfc12108e945f601c9176a2f706ac0da813ca2f307bc0358264a2ef14cc1d0479d8a66163c1c781ef00ce00e4132879d07411f7e40e87dea2eb06ac0da8142a2e743fc0815171903a1dba8b7c5430dbe19828b6c6e10cc545ae1c7816d2216219c3f087718f921dc28b4c5110a261afa5fcc56517f1203626c87f50ff621dc425875f101a03340cb8462a2cf17ac1b980ab05312116435886d10890e1638e836d03aa0e128b2c5eb0b6618428b1c71f0705458626a872709d9457e3d58768a2bb0e6427184e1076d1eae43287aaa153457429c8535215145767ca85311f2d05167b682351f7505060a081ad0289456e07a845285e70dc417950c986da43228acc02921be0b0c18451578f96455643b87a2a2a73c5c11a8f22a2a320848a7c86d0ee945360f0914b8242050a356c6af0d5a1492115c1f304552fe60f98bf8a2930dd41c551478a7e15f28a2c14d0929450e26a81d5219213b48a0c7d3104f20a4413513f80820394014513d823e07841938142a2771aac0a98334a2730ddc35d91378bea1c5289ac64301ea0b2a899c0b703ca035a898c6330cc9449628291250b79219e16d80db02091e1e29782028ea71e1c4338752a25f1acc38a512d8e5a1b92895c5bb2253443c3c451278486433a41cc6c30b791d163a288390b71449641b88651059448e361865aa24307ac01b82890409447e2c685b8a23b078409f511b83ae04fa88cc0a702f2060c0e35117867e071a88ac5bd22271f6c887c85710711e76887879c8e931d24429865aa2231a0409583088fd71fac887c8650fb144363f588650f09080601c81ef050614ec100510b8a6e00f41d051098c821af4166510781ba0412882c53905c60812881c681025611d2880c10521ff1e2c3b6c8410ed943f60d781ad05561c2c18550fb8bf60aaa87cc6b1094943de03880a68b7f156c12482fd00b208b22ddc5bf09fe16ea87ac13321e704b40e350f18b1a16f2877c5250c0e18d438a40e581ce03940e348518f56219442842a986f60aa2869c4e30c0a10823cac1f721a51d463a88794a1db1bdc309887521d721dc42147e390ca1faa39ec73d0fc543a6432879c900b04840e347e58e9220123a0c7410fc9439e3f6885710051fc62de87eb10ca20da3c9c8670f250a961bd82a48e9b1d343f8479190ca1e421d2c39707494396075810ca1c720943b1c84b0ec5438609281290051437e09381230051437608e811b0051436e358815b0949436605580ce97f301741164af386da0e12334c0e90595198e334850b0cc50c4e189831f06220c745794313a1b22fe41898b08a1b30c541908aec9fc33b741448fe0a1af3b447bd82871ebd43561448ef6a1a703a431c82caa1a3075c08f81429d770eec1e483c51d75433e0f58200a19b1c0437f90cb80aa01640e34ecd8652047c0a04e3380820432718ce331c6200b40188ecc9c6338cc72480371c6138ce0178035007638ca864c1d50705) (ReplayFast.packedGroup 6 0x104053477589661dd2966c26905514b1e10b82a7054a1c2c96352cb87de12a2964c21705564b1e0de830aa58b159402e83b4a587053c19a51f3818647ca960c75d0fc14afe3a5879e829303ec0a452bd8a7e0e9295dd1e509d54ae62b083b4a56f14fc33252238d62488a95ac5090a32199291ec27b04ee169491e52b38d5e09f2407c80f10414ac65798173255f1de43e952ad815a033210dc21b0af54a260a59288a5571e8c30852a982aa055c014477f8ec61dfa3fbc80f0fed4a9e4218610a54b15cc0308766a547151c33252978bd602ac40f882522aa1d8c4249167252e0332950c75d107d4a7e33c8714881f17cc207529d8c7a1c5294dc3a508114a662f98298a52f0a1c30852958fa6209c2775293829605ca948c71f15e547de8fb80cca51f072c2f8928aa51b02ac066528b89661c7427652898d4a0cda943c59b04f14a162a383a4900b138440252838e3e4a0657986cb10a61f323f3c7e7104949fe0858109005149f612c8336a4f7202c2315279890a452a93bc6b102b6488a93ac1d52349480e9018610a4e716a42045271a3820aa28f3c72723ce477a937c08524d149063949240a4db0a9415585ff04f949ae3c787e0a4d302ac12c80cd22ce499e8aa875ea4cb06f409d526383c613ea930c26b0b4d497e86f830aa4bb0c3c09d525b8162104292cc4b30ce948d60e69234a4af1cd491d52558d7a12a291dc1e1247505260a481708ceb073c04291df242220940cf8763019917462e885248be31a940a5836f09661c740e784d5103e20843df914f10a60cdc19a817102e61b2c364911900ce163c31680db0b7220dc87487ab105a098c15d86750be220c2929c1df01ad494608f8308a49f02b420883c30c25493639b81e72475492e055924995e6486406642c58d6e0574162834aa48f17ac920524584ce0aa2921d1350695490690e923fa40a184291ec165094d48ee19591488ef71dec439523982a61aac19b52378eee033291ac4b3234948ce15f8304a46306bc0de813c9f670a147d9522fa3ce13b2916c55b045548ae0ad84a6a45317a4207522780c2033a912c14d09621a8c24a522387c2129a910c5350512448490fd1290b7948460e7921080fb0f9403e52018d4a21dc2f58259108645543df920105311ba60b286bd094d185638584768c1f1854374860ea43b073490dc72915e548663b287d2a42f02dc15452158e562bca909c16d1e6948468ef915102e5469639591a4a41f050408f832ca41b14fc2c0520b9092184a904c6b1094d481e2f483a9082148163ea884ea40747e427751a5a34a13b2900c19f066d47fe2b991fd8bd2184a8fdc4ed23f3209c42651f78fea1d7a8fac5fb055147ce30282a8a3e317cc14d51ef8a8215642c04767819e1d9c30947778ec61dda8f6c7e50fb947ae3518492908b211436551e9837a050a8f3c6cb23cb214c41051e3847a3de21c5c37507151e8604d81928f071e843c151c99062207a8e2c74b0f01467629e857ca31b07848a45189819a18443b3c767109d45de05680cea2d73db429b8f7ca2cb1c7425984eaa2c738dc74a82871cf145664248610a28b17ec15351438f8e20aa89bc0f50c860b32891c00d0032043288cc6c90a621b2a882c37b238943f60209118a1b307bc8ce44178736105a856c37922b121f61bc918c90f70dec856487983e6472243bc71b22c921d62989122907314c441c486d86da450a435c6af226d219e1b9918890cb0db48b1485d871e45da42bc03d22d5212e26b9144905306c487e481d807644123c3c1eb0f0d204601e886683fb07ac0fe429986e60a62131c1ef04c50f7e1c983de8faf074486c44ed89aa13b217ac37105e908560f6821485370dcc14d429586e60a521edc39307b50bc61b882f086670dbc199429786e60a5a101c1eb040507fe0f581fe840b07ac10242bd83e20af21c1c36d07050e061b6838086ff0db41bf43a1871e0e8221ec39508790eb61c883ac88730e5421c4441872a110221dc3950875125626b8494881f136c207477d8fae1df23eac7d70fa91f1e3eb87c68f7b1f5c3de47678fae1d9a0d4c82903511de641487788ffb20a43fe47e9905220423b2c8290ec91f2641487e880171f24005478f8f921e3a3aec7c90eb91d2e40e874a9033207440c475b903a1d6a403c81d100d212642588488ff7212c3fd47e790961f9a3d3c84b0f4d1e6642587988f6721743d9480b90ba202a429c86d10d5203e436880e8f8321b43e047b190da1ec2418c87710611d3e43b874e8feb21dc3fa47bf90ee1efa3dac8770f6921064208852902f210440b481590ae20523f6c8570fd91d5e42b8756905b2194416473b90ca1cea3ffc8650ffd1bde43c86f6906b21f437b483390f61bda418c8750ded14164188504905f20bc282482d905a14123c1c8350a091e06419850483531e040d4477f8efe06a23bec78303511d3e3be81a880171d3c005474b8e96002a3a3c74700151d0e3a1800a8e7f1cfc005473b8e76002a3bac1cf09aa13b4410886d0eea052c0b8886b0d4a1b2440f88770f7e0b6c19a51e1882a0faa198c36f06610cd61b78334866f0dbc19b449389ae124a230c4d908c1118e26c8462881b136c206441389b6104a208c4db08210f661c983d887bb0e4c1ee43d787260f5a21fc395087d13ae26a84ea89cf135427344e989aa)) (q (ReplayFast.packedGroup 6 0x4c8e2c785bc9c330e0c708c7d510c537b639283829b4b04143b687dd0741363636f828f06c532de65b8d228ed31cec3b44cdba75620f42de4cb7855e32dc29d85391b4932de6b8826119b6334c6798cb71b2935f62c785b8996f00fc65b8d8d2776363401f8d7d06ee0de416e93229b1b36341fb4dcb8742444c2dc4cb7996e37846cf4cb786ee0de465b8627059132de1bc8375065a0b8c01f939706ee0dd411882031b961e2c65b88410cb60ef43608ded0ab245cc70c88751c2206441b253bb85c6080c3c693ab8fbe442a9ceccfb219d4c8e9c48dc29b970b8c6e58202a2e714f49e24de186ee0de49c44dd1803e0b1a6e5c0dd22e509861bb837925d5084e1098261105936361198d6a9afb33ec1014d5987ee081c1254cdb86ee0de49758cf319b6356401f83f7046e33ec3c34d5986ee0de417182c90c72367a67dd39d0f19336e157837706f2336c9758da505c633ea66dd3971ba20e5466d83f70a9e08dc0f6837706f20dec16392eb0592007c67d86270a3200ec13f87871ab21e14416858f0b2a37841fc8dca9aef0a248674d4b8b1e20e2666c06909160f72655c1ff191f44a42dc43f7999a0ffc1fb93c71a46090c64e43f7a78e0fdc6478d230a5e433c3c2878d0f121f8c3ad910f19560fdc6668c8f1a464f1c2978cd307da0fec6be8d8d21e216349914cab9b320ff466643f7999a0e7c6918d4b1aee0fdc6554d779a960a049d38d2305063552666cd71278e352c9d583bb1aed32ae6a58281274e348c6668285279d0fde20383f727764f3a647cd23006200dc01f93c71956323a9e3d3c71b2932ae6a593ab07fe32aa6e2c7550fc60f6a655ccab078637129e7cd4b05024e9c6b88d991aaa101c1418cd2a79718dc8c853c7993a4f2c6a593ab278e35c29e6c6c327494f2e6a5837906f6156c117800d23854f260df81b102854f1e1de8d76a78b187c2bd47838b2a1e0c8bc53a786ee0de41bd8279274e09da9b0d3610f46219a9e1c68f17c14f0628c8660a77f18dc8c94de585920b1c2898019045d36961bb83791bca4e246d253bd80ce02229ddc70906ee1c4c1bc837b05024eec28885a7045e005c13b53bb86ee0dec140828504f235529dcc5a500f609fa9dbc03105b21e1a9dad36d10e94ece2ca83daa7631cec3c282028ea71d4c86753af89b602c40d453ad900e1e329d5c37906f64ea62b2805d045d4e9e2888017045d4e9629a8205225243c2991c069264602329d1c06927354e86035859507b94e7e034808ca73b1f7c1d0539b8f1a1d6c04646558f16210432a53998c6e197a9cbc37706f203d432182cea72b01148e153938eae02229c8c37706f64dea9c7c37706f64a1a9c6c1032396196292ec1bf036249729c5c1bf036204ea9c4c63905914e1e950808ca70b019c04647578eae1e229c1c04525094e0636f8662a6ff06fc0d8813ca6fb18dc95b537b80e209da9bcc16d15314dc601d9370a6ef11948c953758ab20ed29b9c63101c610f29b8d17304054dbe102865926db21043c5536b8d824da60b48364a6cf01141d253658c5a19629b1d0e3267d4d862f58610a6bf0dbc3528830a6bb1ca49adc1d12491111e28983b3088d4d660fa81f3054d111e2238478a53b190494e46cb8d4a1b2a966c02923824b329abc03b03f94d560f1812109f61bec23b440f8162103a9a9c12102794d4637d870b0c494b9625686a30e3a073c972928aa69f059435e84a4a69b02cc05a8028a43348641c1534b82961a9419a53498cfe0c329a3c71d095a13b29a2c1dd09f54d0e395933ea19b1bf486682aaa683074c956533f83a613ba99ec4b302e54cee3dc87c2a67340c41de9024a66f12cc58c51e5847e3de2366d1e50d994cd6742901504863daa999c823104a216c424869d0de61832998c5e90c2144fe03881f5227d4cbe2588c7aa54f073c953532d9de60a247bc50939dca0a247b5508fa126423c34890c6a1271a343499092a3fb15c48fe532b9eea413c1448eeea65304ac23c53278d4648ba86acf7d21aa4172992c6710d3103be07980ef038d4c8e25883dca6430ddc0ac81c6a63f056c1f384a6a63b0a0c691531b82ae01f605e807ca4f7046493d531984b248e298bc57b04a14c5619b9313a61e2bca90ac2590d56054c90a9311866e4c3e3e087cca61b166c13d530b83aa485293bc4c324ed296e1888a5aa61318e4332530783a2459c39491550f960e0a96cc0851da14b4e35592d8a54f052c35584af066e4b4c0b9458590624a9a2c1c5830a0e1612982c3eb08114c0e05681cb26034a2c87180cc8e8f02fc11082aa856b0ad415987470fca10fa3bfc77f01994bce979815f058d4bfe2a18660a5fb012c10a52db8c0a4b6a97dc2a5037a0c32979d13525e60b2297cc5a304f94bde35186caa5eb0b6474b52f38c821292182c12306094bc63fd8824a5df0c1433d82cca5db0ac489d52e382324b8a975c0e9058d4ba60958476a5cf048423b52e5a3ca1b22971c4d906de19dc15882f30f7a20d2917c71d245d4b868e082aaa5bf0e741cd84a2a5bb06f415452db81860aaa96cc25922ce479c19b52d78c7245ba93dc67705e50fa61f48163094d462638d81cb0b6602148c447f9a4f61fe2964c32522921bec37e92c8a5ab1dec0b952d38ef21f128f3c7c10f4945662d9871d23be479c41286ef22b14b4602090f6a59f) (q (ReplayFast.packedGroup 6 0xa241418d668017002c6938401006e365c2978d811b3a0a24559858d00d21e02559c73b1941275607182bc905b1f8c6c6478189ba137c3c687890eb6443c04685bd0e9b05a436084d08e7714bc89346598a5e433a2a5cab1010a29d221bc1371a5910d62cd827c87a7347c8d08d3482d707543958383228246fa06fc6090861002e6cb800b01be3444684816b19fe0f2464943ab875631ca0b5cd1d02d6365a1d5cc79095e2ac20b5c52b02d6342c31583d31a0615341d543d389c2138c1d7854b075700241fe858d1a3105ae27084df2819038600883a481bf002c6c880df01c21c1c37f84dd09be31cc63c84ad19020ff437240e19b22002c06f816b27aa46dc26e84e109be0eac71480e11c3d0eae6cb87070dfe137c3468e0f09160ff437294111c4d05ae6cb816b236e38020b5c3cb1969037e6c8800b1b2e4f546ba838f0a5a00e406f816b1bfa383431583a10fb20eac41681eb1a710eae27084e30a9e15346a891a11bd505ae6cb852d27aa361401c8ccd0fd60e8206fc00b1aea365c06f83c91989037e28180df1aea00e46cb852d07421f74420816b07a6196416f83ab1b2d0f4e34783ab826e0f24654416b9aea365c1e48c988013122c1c98ccd0fde1d343f28781001210fa06fcd910016365c06f8dcf1bce3764346816b09be31ca0b5c48b27aa375206fc00b1b22365c0b580df0d1a362a0b5cd97078a38a2070c48b18de11fc63240df81be38349ea84df1c3e122c63940df807214b426e84df07421f7442080df18e631e425684af0ca6320455886270c5a18ac1ab941d1b59037e29684e109be0e748ad80eb08a6189c32c80df05b20f146d740df878a34f2024c5450749002e03f8d9719ea4e0c939800b1bba102401c852d27ae385403483a10fb21f8c3ff804907ba4eec2ca8db31ac60ce4a0f404981be150c6cb852d27ae38541c984e109c603844e98c4713a20f4c02480e3086e36cc41686390a96199c2e385248093365c39d8049077637ca070c4350e7601246f9804d197d012602484e109c60ec206fc1eb1a81002e93993d70016122c6c240878b361782005d3d71b0a01fc2049273010e137c2708c6513aa138c624854300d20e4c36f8d310cce00dc28986391b5250840718809001601241d5915d1b91021e27184df18921374637807f0812150c2d4927300d2191c269852d00720e843ec87e10fba1f8c3ff875d102e3334a1085030b2610fc06f80e102d612ec04386c10e3a02b40e986c70cce21c431c8c8d035105ae939859109ba137c637807f081216a40b4816b09662acc2e98c7128361c9c23d9202a4e749cc9c08e0aa4e701fc939542189164eeaa0fc639283b03a4166541b9aea0f146c54dab8c7236aaa0cc28725834e14960885ca82f46b434e54158fd62172a09c58d10061f943f687dd07ba000442e54118d8631d2a07c58d09160f5aa06c44d2332502e008850b074950263a487dc9a970a1c6a554078a32114a559c4dd09be2acc63a84af18f550161978364a807137c271940180f616941f553ff8c720b329fec017014d4fee19c8362a68b138426f9344a7f3138426f84e3075e0ec4288801707d54fde19c8360a7eb00fc9ce53f38206472e8e5865aa493074c0569248a53302c494c53f18ba610c29f7c4050dc94fb60e791f909d94fae2e98624a7d3138426f84ad18c94f9e2708c6ca7cb1ca42f481d127c7482c1c153e18e4e477c8fcd1f90c254f7e04e9252a7bb1ca41c0520ba4161f429edc35104f94f660758452a7ab138426f93d4a7af18dc8cc53d581d611329a2c39d22b5337e17182029997337c8d08cca899b1cbc266934495572acc2568aaaa5031c7c3519280a7a716346e5c5331b954f468d68698a25f1cb489753cf86520c2a8afc0db0c5a0b6c081915f05794f1e2ad8cfaa78b0a2440e4e4d8f820cd2403c80705b20b6c72448079c9a0b8c72e476d8a0610fa3acc76d0eb11d5606e816d09164e1421f87ff0ea91eb640387aca7631ac425053298a2608b2958c27b0a2208aa703c069011136de09c8131038d36ae19c82cc9b1b01a468a4d1b89e2121a68ac58d07b534162c7828704c933ee17b822c8f27153c97e473f8f261cfa67cc2f7059533de34093288fe301a42c687f107b52fc601b80311c752e468f683a087f31e343ef825d807e14ec1d0425b8e5613b2106cd711a4632dc1068cd284271d3c3e542118c6e1992107c1cd256108361068d5505164e42106cd69042233cc109820d0422367a106c0db0a7600fc1c783f703da0ddc1bd862d19f620741018281172208341078209172a096c12e91c484270b6416b8d1a842314ec01f837706ea0fe41088cf707421f843c78cf905020a141b186df1a29084603583f706f64f1468282d701b6084c5c88b890a7600fc1c781ed041208449d84b9186ee0de41bd8bf1172209645a74d0586ee0dd46c68db687f30fe429d803f1b56341416b93c71c0e0a149d553c786ee0dd46c643f9a78e0fe46cc42138a7600fc1c7828104254f1e29d803f050a4f1467b8cfb19f14eee07193ba99f314ec01f837906ea081486782d104620cb467c53c5850a14ec01f838f278a0b5c109c20504261e129e2c53b007e0de41ba83a10fc21e3c10290cf05ba08c41968da2a77718c421f421387ee07b41bb837906f62edc5df8b89056e084a9d5ccfb0409) (ReplayFast.packedGroup 6 0x64aa54c0c5038d1bb632787230dd9286e0e78a1aa94f130c25354a58c9e2c62a25c72328951bb627388231042216c42986990dda4612a49c477292611c2a51c07304f55286058841182321042a4fc64f15bd52763528332a5774aec3654411875219dc20844c7898e48aaa4dc33904f1526639184eea8ef007c00c80c4a89304ac18646cd8e46193c36651bb9c1a383c1e188068d9b12cc3669278a2a351249364f85a37613b2275d15109d53c763918b2a9c1b383478e8f851f5d201e40394769f0b0b6c1718f848ff339ac16c8ea088231fe42085497896605aaa4ac70b011d524e09284509ea33d147a583bb1ea1524600683b2a12b1c9c2774f1d9c1a3c82707ce0f1e39068e0d184109d674254759548f87920f0c7c7548da8aa071aa45c03f074135ee287850d1af551ae2a983ac80c7012c03152d582560c2a886c03f040542ce76490a5077a42ca857c1911b510bd63da82f4a14303c4a355097806e1d5c9de4001806e00043abc757219d3b160a692d525ed395e72b8ec51d7a0ee475b4e579cae425c1e090a09caf0ef41e390ae900f201c72b82d71d4505de88683dc82eb05d40ca8176a9130b8c6d95487896649e48a881768eeb1c743ba5485876602fc152542ba8f20174a15548394b20c545264f9f80b208b27c0c27106c53c767cf8f1d05b63e0287bcdad069e43daa40d137061951fe3919416a8fb130c372547b82ca0d2aa3cc05d0455517e02c945ea89302eca245477900e39b2a3ac3831c221a72a39cbcb252a2faa9e8c64f27a213baa38c64f18fd3ace7618ebb1d6551560db9455054951be75f8ecb07763ae2a36c16502b60da2236c05b08da0ed2a35c33b059951a615891e4a88b1c1437e9444a8cf1c643278698a7fb00349fe454987fe1522a27d44f16a60c445b04f899f0e3e2472f4f5985b63d62a32c7fd10c1518e1958582a8c3444c42e545f85fa08b2a2cd45928be39841dc8e62a8bf0f041e38f8ea52b075494a545d883601741d9545b890a4b9aa2cce671f220ef47cc4f89877a3e22a28d45115791f9e3f384eea8af216443187b50faa0bd40cb8382a8ab0cfc03b926ca8a70cfc13e545187522b02a27c315063e2d2aa26c1d5282d512e0e79416a89301c4152544786a20b32a22c4c90dc9510e0ea8483252951060de80d6a87f0f0c1e49096a52b1cac94a90c8a87b07948a450c38d1e430aa1dc6ab239150e65a18b750c9e2dcaa1bc01f014d505e241941709dd023e10b9354811719cc34e4001811e000404551ada35a13ba9e7c85d22264f3aa1ac85b108d50ce05b82a48c1b2094424860ca8630a7c3035423a8462b12a17c1ab036e035aa16c62d01b60af2a15c6051e9d50a620d8f4ea84f0ca4334542589e21342a11c56f158d506e0829411800e0232a06c1d901ad0aee06d82baa59b0a7c13c42cf8a16141c17b8cfb00320b3a031c03100c532ae29a8caa8f070e4c3c150d9a6b24b322cec28721b1105e2ce8416a15b147c8564e1583a23852649c53119254fe601e83a0a64f12b499353618bd64d829f4d32d20b14cf60e7933ca48f1ca4923524b83a2492a705c0f11c1537ce0e78df29aeb12bc6ba4d098a5e34226bbc0371aed333601d8ccca25f0ddc89753c583d64f129f3c03907414f869f493e6a79f14cc87853af86e64eba997c4af265d433605f90cca787074494651a583a646929dbc7352291389e0938e268e7700c439d4793847a1e4a9aac11f279d2fc601f8bf0a63f12149aa5291898a4c7a945c1cd252149e60e7928aa447130c911517d83c649e21c7c38f22f920760f5881ca1b7137c86d53ab83ee07d41b1836b26db05641a54db38a7636ca974c18f021949ce072810ca49f1a0497452378aaa155c38a51e58ce60bca8dfc07100da0aa28aec4ed25e210428adc15b0949191638587050c8a46ca8abc5150a1a15ea893c5750ade23f2836c6b520d9440602d83b0a0ef06d40d68192a0db056c22184c50949111e00c8125088d3d562ce83ea9e9f15741d94f418e261c2c270812908ee3cf602b81c69c4f08741854e1d848a479270ac37f22ae219a707ce0f05b20b5c7a74e0f9e7a0b8c8364e0d9c1a41dc1718f409c1b0b6416b8f548ea7426416c906080c708d43a98062993b0fdc11a8c9c9c1706ec0dc8e01a53a0b326fec4e30172071a6f9c4af09d5354623f8d509bcf12ec40a88029bbb0ac41734dd58bd202b43e987d10eca1ff4424924f019d17f62fe852490db1cac4364dcf815a17a42084dbb83ce1cdc27d45b99b1a163420580df0b7136ce01f93aa9b5b01c413e4da98dfa1c143724d9d8bd24f826bdd0dd027535d60a68d629acf074c9a34d63839e05ca6abc085015a48dc9494d518e464c9215dc62d057534a617182db1a51353636f836a9a830634038828b259d34d6193813e9a5b18e43304d1f807644041014aab95562ab2666c2dd04051db6245876d1999001600280fe87a7138427183d29a3b03a40864d19a2020812688c18d259d342e17093c2820703740814d098486080a681d36d040533fe27084e31b7646846a64ce384864eda665c4e109c6332a668c07104f533160c68e32997f0bdc1644cb599a2500c6714ca985960d2a650ce0b0916387264cc4b318dd324e3618652991b007c086400b8016365c64693f91af532361f683bb1ae92acea018d568f03)))) (q (q (ReplayFast.packedGroup 6 0x4a4215ac39505691dbe06e876eaa97405480483bb20154256aa59094aacb33dca15c55f2855185e30b9564ab4b157429250d7aa7a1a44349905a9fc3435caca8fe105063bd2ad1c5550a8215fa7b0cb4f04122ce276fcedf05120a1c7b04edf9dbe0a1476955a1848e1e5c3e7559f896a567640a87daab3712046345589ab120c5c1918c08ab3302dc06b55978abe08a28fdc72723f618428e2d1c52a1950c658d8eb28c1b1c9c30684ec9f9b157ca184e6f9dde38dc1e38ee684773a0411d8e6e9c6b391411d8e349d932aec5638319156d39de7e68ec9047639da7e6c24504723f32acad0d7050a3f82ac9d0591d2a090c7bd5591a882463aac7c55d0836181aac6d4410279562e8e2921aab1330f418d8bf4ab0f2c145788319164d54fe80a900907923a1271ece3d077639129d9c3c9077a42d2902c5750ae631f28e2d2052a7d46e603593b2a18f3b447b68f691e2e3df442b8f769f8f014c8e24fafa1ba46e27c6c5371f5d3d7601993d29eb70c8c18d8b4a9ce308fc7384e758a724172739c52f218d39667ad8e731cd6396411d8e5e9ce739cc12082331ce939ce7398eac9eb73d6c1228239047e3d727adcfc71eb608f47c64fc7848608d47e355858a6614b47d655838a5e14d429d90a4ab03157c1154e73846e39ca8b5d16b0a7214ec814557f8c5a196aabec2851e4955ee7ed8285209d478e7e08e932aea396a7e0cfc123c63d5a7e0c243046a3f02abcce930482396aabbc7d90fc60f72abac243046e39c2ab9c62b0cb555c674a956f9cb60a1473c556d9d1e3ef411a8f74aad740b481083bd1d1d55a64f3848113a5559e8168e8f07864132ab2c5552339558e81295619b663de299cd3391d263a241dd8e86a6734ce41e183c920352c7e243812108f12c6e58f848109062c6aaafc58d1fad557686e81428e7f037439f55258512487a321c6432a49556e29a8202aab314cc8545557a012402c1de8e84aaab409c81983bd1d293aee7598ebb2aa73a4c1e39024aaa355447bc4ebb87963aec74355519fbe0a1482c554f9fa60a147b6554d9ede0a147ea554b8e4e47e2905c72924164872978d2f1081d55260e6951ea993532409d554784b24a62aa2d0950ade47e2aa1c56f0c251d567ef903b2006411479a8ef31ef218c401a82830ea95506779868f1ded54fe3948610aa7b4044826868f20a13c2e1de8f0aa4071c9c901553b83aa1cac2779141261554e63bc816eaa6f481490d50978506425a8a1d27922864a229e8c72327a146b6391847f235a3542a9ac01902cd1f9e1de8f028f6f1edc8f247c78e261c442cf827f0fce01cc0e347bd86de19cc18a82b1106a1ef43e39533a3ca54c60ce8334a8cb0ea42409465264954be7089466aa5b175ca7c5465a8ca496aa95d13719ed393602982148f6f39343db522b898248aaa87c7252a1d2e7605680ab173954a6327871903a20c7c4328e1126492fee5e6831517f5540e0ea84ee8bb7176c29251cf8e261c44a8191cf045d549e42d864f0d35549607a8450aa4712fc3725483863e0c645c24b9386222e4a52dca5b2906299a52dca5b063e0c645254a5b94b62f82a90c46308f1513633983192899547e33983192a0951ae029946aa2bb1c748ae551d8c9e29daa8dc1d328fd5136392944caa331c8461555178e4a1c845325515877a42c2a89c1cd2a0953d630b94f4aa23163489249d58c5a2752a87c719187d4aee25992baaa1b1ca41c147e780ee54021e6c7e70799542e28b851d0c0d542633286e4a487490c70655078e461c9461d55058e4a51d2a81c05929c5301e3388673180d54062cf827ea9ff14fc30054fd8a821802a79c55d075d51060d69440a987141ca795457a8ae530a3d8c7b10f9942b671390aca9f70a441a9827ea9f307d414854f7984a12046164c33987a11f461954f58a7a1802a79c5090c0d322638f8c88a9c71c4c38287110dfa538aa78c34b06c901b6037806d038d53be02180a6a91b1c4c388829f0542523288bc7130e225374a519116a9db003400780c4a9d7003408654e981e20cec163446380ae0eca0d1c6710752068c23154e7856249ea58fcb2708fa2c7aa72c077038d538e8cb822ea90f073ca4354ad815a52b2a70c2cd061950ee0fa81f7135a51ec4c252438c8e1a6a6f9c4d5287637ca3bdc6a3096205343bd523da69e48f492144eb896613ac99e54dfa86a1a6aa6ec59f04f14bee0fa81f303ee4beaa2ec55d28b9536e1d484ef25e2496aa6cc01b0765535e08f8329231d52be1048e74a923078c2fb85f90dfa1c2c242945b09f65244a5754d5839a0e0aa64d4c90281534e0f9824aa97315a4a5c54d1863e05aaa67c5130a32181a3bdc1710ef64612a66cf4f08f1532e26785d31b51049e1848307024e08aaa64c121090d531e0f981f7060d3d2e2aa857c8c0315542bd45fd8c0217f27a2cf451e960ef472954c58432017aa61c56f2971530623a847102520ecaa5fc39d073211c2964c1f7073a190c2924829864a4b2410b8828a97b24b449785249253249c4948524a9771ff490354b98632022a7c1c2db1f052dde5bb8b7f08fa2dea5bbc48309022ddaa5bcb6b09022dcaa5ac2d71b6552ce7cd83bd1f2552c605684108dcf15bc2ba8ac48d3f07d40f994328d371a7c373869aa95f0ebc1d9935300323d040be810ca95b120420854ab82b6) (ReplayFast.packedGroup 6 0xe2c8be81dd0436301cacc91f316f6042c084837b0856137423d812f052205ec1af85dd038e0e9405f83b1183e02fc8e090d903e64c5c7a591e311f13d56085810906f647040e3815724fd301e5bd8c07026e12148f9810b021210ac0ee84dd1f9a180ca798f550a1e4c5c2bf90c5874a4ce27aac10902163f348f994f3025e0dec8e98f5523813f369ac82a9054e47049628f55872e307e8ab9338980f2dec08581090436132c21581dd09f6133437e95cd26b249c25bdd45b0dfa18140ee84cb0436064c0ad917b090a53cc2f1815520ee04ec187847b285e05640db842b09ba3d5415293ed1f9a52c41ae94bf042e307c99c83fd1b523f8432390c5180e490c5238b69015a2deaa5fd4f30bc64ce41fe8da91fc2191c5b890b9158e291c5b48b610ae64f92a58c19322f611ec0ac81b720ee198c1b195bb26720ff47f091bb17c22d045a281a316913f360aa815906b20d7c8bd81b7054a4fb423d942f1f9a085c60f94449f9b0c3c19682f726093d56a2d860503ba132c10d819302ae056c7aa917b02aa1214226907702b210aca468fcd292a30c4a7e91e3049e56dc5d74b0f961e2cbaa2dc1dd0996086c0c9815702b206dc1548423296252fc1ac835f28b552fe8c3827d0a12166c94d54b18996086c83b81dd0276064c0ac8157036e0aac154800d2962108ca4a945aa9631cdc1ac923b064e09f4288822ca92b132c397835f04fa142428c85c728cb1abca84545b83ba132c10d819322f612140db82ab258a41dc09d842b27da0c3ca17815909ea382c98254458cc646ecadf53058cc646ec5f4cbe917c1318e5f0857518c530de8ab83971d752ebe3318baf162e529461b4c638ade2b9a61bcae9293e2eba618c28d18c50ab60f982ac983f0b1ca4a8e0a981f0744ac54c0798fa301c60f8699181e218c61b87d50701307ea8b872517ee30c4a588c1e981f1a6442c88630f7e1f541c08bf725da303a862cbe12172295c5f38bd529622eea85cc56f29be2eaa2b3d1a90dca51142b386ac98470e6c1cb8408963b54a458e4baf975e2c42587cb09146a2cac587871f18460e02642cae115ba068c57348f9920a23ac449890111e254a447c4c6384d64c125cfc481173d29e66318a79090231b2630c1dd099610b421184fb0e021be437d880528b645fc23180570a2603141f4919a986b0ca48684c2383a237525f4cbdf0ade56aa5ebc399072e52fcab44bd183a22bca5cfcbe714a642e45e84a79973e318c5eb8a7918c2310c64294710be61c9418f946494f31c842f58bab109e1f5453c8c23063e0e0253cc56f034629e461a831f27c92f5e5eb8be903462fba631ca81188a318c64590b783a21ca485b4c4f98fa30b453a8c4f0e3642e60e890b79baa2bca3d1c5eb05361e8c5d54bafa16e431424590b897571c84aa14b9f975e2ec45cf81a317552dee5bd841116a557361cd83970a3614342f08408834717a4390856f0c26211c426880b0345572e90c80ccab93047c09d531783e6145c28793168437063410d55a98a261992a8cc53f0af6144c95b41a38ffa068aa82c54327821782915c637089546be2118c20a2a30c7c5ef4d7b8496156c2bd480d8a2615ea10dd22b249a10ac10d880d0e5229b63928c7c901b5464616421b901a56a4242847b2456026c04980a100fe10ac0ee8a6d26b6492c05681d1015246bc8a881311af6092c10d8254a2a3029404980a103ba137421189b9136e45428d7cb89174e2e845d2831f0ce215bca824a6d94a229cc53a8a6d063e15bc338869d1c220e028a8c37b2642071c8d79150901b48ac926809b101a297c05695c2a35f08648d7480d813656a4915924d185a121423d807f0856309452f8c2b0ce22034ae1c423183520361d4880cab53132c21581dd09ba36ec27d84cd0e02108c1ff95c90732024c05094d921ba570cad4805724fd536628b94d8ab931bec97386f9014a55a49d58093014243740c6813caad3455cab48eb2ab53024cad4813c901b203490355c58bd2562aa98c1d124320322915c4cb0856077426e953109f61bec37c870108460ffc1f9922b0b063aecae181792b8a45fc402919b2b8f144c23155c5812644041d880572b51570e9a991010279570628385110bc1490e2b78721248650d430955bf979e2edc5ec8bdf14a256f62f494b0ab770dd4990813b038e0c9c0aa82c6aa6310ac2c18485014a024c0ee84dd084610141ff9339220246841d783b10a22015c99091e304fa56dca9855b9a0460f2474855b7962e15bc58a5531aaa22afa762c1cb010a3b123dbc197032a1eda179c7cf0f961ee43df953105e556d638286f90c4955163909544a90304ac927910328f25202ad9c11f06194c5612c87290bd656cc14c8199033e4c52ad9c7a522aa1f043e58337032a486aad8d299081e1ff43d455af8aee15e4356523f8e5248fc1c055ad8a76041e06e93708203041c0018100ab572f7c5e38a5127ca2f3aad4c0a5013643f29f6c2490b05430639393eca16343041e190b0a0c7037406d9062a427484c77947558eaa414aad2c3992b49569e393871d18853f7e77982831fbd48560ea92149f9b167c7e655858a765612aacc5a92ab1543e391950eaa0f1c84a83525b8be6496a966c59f2599111e33c84469a1300c46844d778a6a35da263c6b1098d4b5634092d4a8f31594a3c52918d72)) (q (ReplayFast.packedGroup 6 0x193c4a8463b8c7e18ec38a50a38cf21c5431f8478817702ec13e4fd5a3161564231805d21f53e062ad822c9e97370c1534e198c6a18cc38a4dc3849246d26d1c1cb010a05ca642c6b3069531860e89226989f02c48f84bd78be6082443345db8a7a15ea2e4c5c90bb52de60e89219019d2d9e393933e96b71c8c18f8e191aa11a56390933f1046209442d88490d2a2c3e379861290230c4497147a38a6e204431691ca8eab17ac05592a4899b010c8e1421b8a0e142ca60949308a200641d94009889a3a3c82683c92041000626581dd04360004242800902f61532226d55307960f1474340018846086c00081dd099610ac26e844d099a1cbc1ab8755032606e43d183fd0da6176447c933914f30ebca798a438ac21c5247cd2370af51e8e265821b09ba077421588f9000210b4211844d099a1cbc1ab87550326055ca4a815b03720d7c53c907706ba308c5bd83eb08123f845218b0f233e11ec3d14b0f8a8e0e9433280130a262c3a3d1d1a90f45290e1d883af001a141c94d47a394860ca41868583040e46ec5f08b3114722d2405587a294870c3c1968bd70ad2313c7078c6116f22d9c5ad93e5148531861d48b64989f2d1459e8b3114722d245a080ab0bd610425ebc24f040e46ec5f08b3f168a2cf45a487250ce2515a5bdc5090a3251923aac47b025e04dc0bd81c706f24bac1fb82070496160c8f18d231ad235ac1688754963b51e499c4b0f8c6643ba2b3c15906c511362b384230436000447c81dd099610ac26e844d02b24c8458e8193023e0474880812d02162c3c5bd8ebb175f35ec2c14b9f8ab6092a5bdc507045e092c2c18eba889b159c2268362963b0564990812f0325159e2268423043623e40ee84cb085613741ba873724760d3c60f85830326056c0ab827729620ebca79856122d21c52226c35909960774211821b000210b447c842b09ba113427d854d0e02159c09691d28acf07742a6810b21a2050c08e91010ace2c3e1d285070a82095411791e3161e2f8457084810ea92c3e3318313203228cea528b16889b132c0ee83530846086c000842b09ba11ec331844d0326042409b812f038e0de41fb82c7040e092c2c191e30eaa0c4c6958dc305b2368a3aacc8517c1113623d84cb03ba0d4c211842d085606d40ad815702aa11340bd813b061e1d5416390a106520bdc28c858323c60fac5d78c63161e15bc5838a33163a2cb23aac4f502aa056c2268157037206d423d84cb03ba0d4c211821b085a23e421584dd02f604ec187875516f609fc00685110a120ec42bd93048eab0c3c14883fd07e21d541948b9f22e645a491b4b9f849e4b14a2247558cc6160c98290c70eaa4b14aba95b694f3382ca6790a08acf077427d871714f255aa2a6d17b0325000621181b70012159c00080170761002610d84cb03ba064c47c848518c10006265821b036e07740c9810b0ace01d40398c1f021206f4054842b263e2f5c27d84cd0e2e1be433183e9089a00041d2854107fa149c1488fe1296e4144826904b205a3f6c777904f208240dc2a6858f0c560022000c001081129e6a7b866314f22e7c6279035077240a2627c64f189d2e7e5cf8be08003050c00095c122e64ce2000c169050200025ebc4cb263e086c0db81dd0326159c03a842b026e2f5c2048f4b04aa30c6125855b22e52f5e0ee84cb043606dc0c9813708f6042c2b3807500e6008c08483a50a820ff42838255052221e46184567885a23e4062805709964c7c10d856706be0a045eb81dd036e064c60f81bd015210ac0b48f8109f6050c38b800107fa0a42000c663000139be85195151d8d000618793392ad639bc2c194f7046245aca2c838100022fc486787d303a21e343b2875b019e4e141e08fd49f0301540db84cb043607740c9856717ae042c21581371f020a42921c3bd20513f3680990170d8640627c0c5dd074a3e022b3c4cb03ba086c0db8193183e23e421680c500ae159a60fcdbb026e0e2a2b3c055036e006c00e84cb263e307c5eb81dd0436064c2158363099a11ec09b856718620ff47c0c24b1e97160c99c4c3183ba132c10d8193021610ac204929b0a82092c8f18fe115822b1456381a31579159e39781dd09964c7c10d819308560fc461883eb0a22142428c857b0cca159a618d0db0d624efc3724c1f97ae0774265821b036e064c2158353069e0d5cae68c1f18620fac9a786bd27560d2c93f844f00ae4c7a618c42b0996086c1ab83532b9a2f5c0ee81b70326042c61883a50a82141c287854508c649fc7f0931f00aa478c1278ac1158a2b1c55e8c378902068a618c42b0996086c1a98357081257048b984632671307e08585110a12147493f80570af643125ebc1dd0996086c0db8193021623e45bd835329464c3428485a525352dee13b827f27720a34284929a91f3132c10d842b16f6042408588f917ae02ec0618c1f06ae52525ebcb7b17ae04bc0ee837b09ba474a603d2c505561814a794bd783ba132c47c81f516f6042c084821b085613746dd84fb099a1bec37e8423183e2f5c8ba8c31072e008c6034c31828604740fa955d21b23e025ebc2ab025a2f5c7aa874704320cb260fc1f5036e02ec8e08397180f573496f8c3091f307745bd810b0212132c21588f9026e13ec37e9359055247041cc8c3691f3132c0ee88f909f6050c37e92dc91f3) (q (ReplayFast.packedGroup 6 0x478a22fd61d11ee308cb0e801d0a2a117c30f91e32bfa08b222fc1cb11aa308c2d4961d2c26147c013850d0046146c2f0834d051a584435f81672c52511c48e845eac530074286851509ba0e2c0f387370afe478c116945f2c5158461cd839d25be12840db87050551117e0e58399073a2714506899909b602b42f4871b06de052c308884d10861ff40d4935f1b9e043c335845f2c21247648e89cf264e2702a23ca1112ce266c3ba8a04923b17a48fd84b3095e280246ad61d1846177cb13851f004e1b7ca2388d52c5a2472b17d00120ae0b647bb562d810a0e6c1ce8ef71dc63bac7788eed1da2122c16c895691ab0e6c1ce88b71166235445d81f91eee3dc42458f72ac57009c00e80230a36145494d827d02ce08b48fa81af038a06f48a4962985fe4412b13c39b073a4ec2b12c995028e4b7ab10c6a5245d587e04281f91da158761cb839b0812587c92b850d0a365872b0fd61f10520d34b108c230bae25fc4cd8a1112ce053c5075623a4f21dd42f856218bbe308ab0fd6130c124934218561d8bc2586e398923aac333f3c77182831ed148a61a68829245222ec46188bf029e237a914c4b3133225ec4af814f1411212e46684b313b91fde91487f71095585e0908472ac2b018471b554589065512aa9c39b073a1ac4aa956138c0a0e641cd80c30841584623c89f0a6871cac8a0d34322822f42b07c15b25bd58361cc839b0bc617a421089b8ac174d049339298ac0f0e641cd80ab015a581a869c0c321a558264ba8cf713a5581e4dc90d3126d58169ff913701e243e2b01cabb158e0c7c55a560183ae4c82affd5d1055157f60f087352bf70c9c8a454ab83ae52aaafcc4251fc957de5898483162d126638a84992be557d62418bdcabe718ec22855f1a8da0d0c8b455efa7721022af6c483063e4a52af5c3272361065e3398196a953073c2578f84879b120c2ba83cca45f12cc0e7922e9e93168c1a0827e9e37100414845999e363d222cbc5970b321c527a9c06d29513cfe2a193989e3f3d4c78f82d91e7d57a62ee85cb0a49579e37d9148ab0b427c292859b0551560e31b84509f2b560cac28f950a523e4a861cfa50d1e3ea285fd0c3217d57962cd95e4944f28ac18c8a26abcb10d413c80730555578e05b82aaabc30c6c5da549983a65262aefc5d30e5a4732aeec11f1f3d51263409448abb7401c16b8f389e933d247cb533b85624bb499d927aabb310547f2552b8a26142c2bd5161845a43ac02a82a88ccf151c333480faa564442249c1cf095e45844078492a78314249e055d78d820d9294fc4e1253d4e362c091cca3a7144c2858580961f18ac06e938c81a30394086812f23a5032e065819901a11b1639087cf0fa2216c4248b0f0d39193632685af0d894c46056935c892b13b44078494a43b48740a59310abab0b6c7be55d3ab824672694ccf11a523522a4fc27704f2007ca4f51d18a0e4742a72c27700e653927dcc233046a3a12738ce711f7147e62f5872723f22d9aa50c727252e2d9a937c1cb24dd527e2888519059a049aa0bd49f15d14afe3218cf6a3cb15c412350678a2e143c2bd4f499e36419c16b8f489f1b14b47c6511d8a2a14342be4feb8a2e143c2be4fc78a2214242bd42ad83ea0ab2783d24f28f24b5276fc37b0e6617ec38a4d03863e193c17347bd9dbe3fac7ca82831e0d1ede29a8c8f1aed1ed6146938e8f5f047c1bc8715061a0d2470542f58be652820cbc4830e4615d418d82090116505c42c819705e91dae18b82091f711d168a487350b051b1e95093848c1707b47e3433389c2138cae742f18a72340cab942e581ba098e315843e834b4afc131414f862a0ac433986a50e32193c3da87af10b221a46ee82e50d2e1b1c01d8529034a1f0c9a58335066606840a7858f050a1ef430580ff0e8a1daa0d2c64f0d4a1c6415883150f6a21a436385a90d9212ac33988590d2e15a43d78ddd28ce11ec17280f905e61edc43282eb0f720bc48f28237021e06943de85e30c16120cae995d518520cac88e55d583c604f2ae9d5d31b760cb40f1813eaba72c9458295338e6a18923dbc31505621eda3dac7b50f7e54caae8d47901863f92301c37b0c061c52ae7c559075d53060b194c0ab9b0484adfc1d7027956ee29f857aab57151c1d280130a4955d631b917ea983057c0144443888619e4a605569836e12a292ac16524a9554e26184a0aa87135c26a8c6e8d6b1ad435c8524aa2f1e3c6bb55158aae19e429254f7a7ca537e0b687ef297f205c25b54b380860e921efc4db09ae01ac2ca83dea9630a4c9d45305a8ae4c14a2d54a585c634229f2c4db09ae4f92a4acd8f28b7135c26a945aa91f135c26c862b0871519600c9190a3db135c26c862b23da2172a2dc6c3096947b68f68438a8af136c26b858d07ad51161208ccca7cb01a41ec53bf82da12da9d5c4d709b2037421d536f87b24c163f18812a19716341ee45d1840e0aaa2e2c5c50ba13fa639487549fcb01749824f3ba19608ba78dcf1b05c60b6479d4e7b9fca3fa41e18e7a9e073c0c78483bb1e214be697c948f29654c5e09b91baa60b15941d952f99cd639841dd8e62a5c719f423b52dd86824be278dcf1b05b63dfa94dc5fb21f602ee05d82a6a4e314442848580a4334a7416451f187723a22877c53926dd431e74f8e9d07723a6a31fc9eb13ce) (ReplayFast.packedGroup 6 0x117e28f802708be0d34166801d0a2a0adc265822d28660a2c89944cb816e48ec92986fd0516485a22fc45f24ae0cac8ab825488bf117c90b80b705560da400e8515045a0ce415b445f8dfa17ec91d911d072e0e6499c41e5823200544d4955306a2008c28d835b04fa485c38880b724da1cc4a1e81e506f6009c28a8167038e48eca2f4119802a04644d4438d872e0e6c04d84cf081104664648191226500564d4845f02320e3427680150996259c28f850d0a360d744b5866106b2242c2f085b30c7e4172265c35909960d74499892f029e0d3c48944cb899e132c45189e5095627ac8ac89dc802b13b4175801d0a2a005411685228adb0e2c2184523916644748f14015865622ec25580230a36005429188e306a20d6c371827d116e029c7f04523871623641ce81e122921bec46f83150dda11ec23f917f11a113b6175856d09da495c45944ed8e6a146c0ed8359069e4edc94d8523080213b22b6c01d0a361454118822d12ae007428a8231045a43ec45d842b11b206bc9db830f037a12ac46f856d0dda238c1ad8a008adb0e641ce847b08fe11cc46844938e42124a1c6c11913520e3422f4493815a17a42b88766871b228c011851b071a124c2b68191069e0d6413e85ef08023f8233ac2ff045917be193890e8adb076c286851b276e0d642f0851f004e008c28d8191069e09f41668fe1056e243a249c51f004e0e641ce88bf1176078467b8829064e4edc46888b309260d3416682b68927236c47184ab0a1a146c1cc839d116e17840fc85b322b23e747d188d908ae13c47d3438d8e620d7445f81e12bf504664d4845f092615b41a688a32c26046405689cf13120e344a6814f139504662b6834d114612ac08c838d8a3e009c1668975056f0784193811f2bce0c2208cd613056e0d3400e851507360e7417583710232051c0a6814b132a268c4c484a90d421be43828947133e48ec38c8673230a0c54327822d10de21a4153885b10620a3434b85e90ad247344cd42b787320e7426a84d909b627144de84852c2d0466175834d0396007428a86751056218c15b810f02320e342f78777045a23ca2f7c8e70bde053c93c895e8bdf49e4504438d87320e744d18947133e264418a867328ce11ec23942b786e21d3c0d487730f761f144c682b712d6285418a9468856f21cc1b8961305260e34352929325124d2c15882b7129a2f8438c86730d96446441a85ef0b3919d61b8834d03961df408781190cea23ea483c70b054d23ee00e82eb0a2a08b428685150b02478c47b48f38a1a1454483858123c5239e08c810f1102254c4c8814f13e922061cc839d090a11ca33ac7770cea0e641ce924d247622044f8477787320e744fb8881247519d61cc839d24761bec23c89530eea26422b6c8a30396584c28f850d0a3614541cc839d0ada246449984db015a19d4414890f06e249344949279103e1ddc3a7810f023248ec49088818df611e23bbc39b073a05340a5892524aa244a33ac8a32c2615b448c80ad1266072c28f850d0a361454473867511ce584c48c80ad039649e44128763244d19d6494842b125617a438d92a48adb05a40118015014e228cb09856d085619d43bb88fb25b207e44af4777810a05a40118015014e1ddc71b808500c24c0c4834777ac2a23ca33ad2570adb228c04281690046005405381cb0956584c286851b0bc215b433a8ef50b66273c05680cd0ec620948ef924d141919d6042816907360e74508867513fa49541b44675839605340b9914f1042359c9268a048adb228c0b48023002a029c286851b0bc202142b68ed11dea16cc48381f912d515b647f961f12cd124e4d4845f1306228c264816914021cc4b09923b0d8212ac1a889990986124c49589fd138e02149a0856b8eee35d2249c4d503960e34393867523be220448c89251226239c40f80ad0bd236740a686ab06de20c48fd856d0ad61fdc249862f2a2126660e5851f0a1a146c28a8929138a355c4cc4c238e624632500c0230a3628049db81af06a209f48fa4a018e62146c50083510dc613b2500c7310046146c1cd839d06a21b5413e962b2ad247d24c1c35b1351255e1ac834f253524760c88fe088bf228c4d488c908bd235646a8a090e4e283a46ac7210e462812464c35d0c7e147c286835d0cbe583c1cd839d207e415c824848b13b113b68e682492535117e4d4845f0046005405388c909da2354b0984310a1a145439a85d72719235622f8023002a029c46484ed069a147c013851b08560a2c1ad961102ce1afcb1488f689db49341a6807f11aa13b448e835b1345247693c8821229e4cf46ba962489db20a40e5891d12ae28042578d750ee6453c3df882125da13b4391898294030e6c1ce835b140248ec37c84a092af308c257896b2c4e255a611c14b0396358c8a7882109da1c5c91d491d82960a041c6922924f2450c3ba921103de17c246ac82903960d3403f899912f60d6c506922925261dcc3df934b0562257a464c023002a117c05388c9069a20a445f88c311be0d6c471814f11752326b09845f0a1a145420288c90e6a4e32464c8b30a1a145448e843088bf143428d83970732587461188d508be238c46485e1288f187c99c48c9ac2623242d485d711b617a438d8611109a209ca2388d903a6212c27654478bae22cc2868515123b0e2c193857f0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x7d449cc5d31fc124de29985b6926b0ab44a28259121124ce0a992d2925f0c645f0492d8e4a281a495c98502962312494c5eb0e4e4aac8b34925925212cc492492991a612b446b4925896227e2481c6a10d461a94a1d48fba6162f4445548f78f9645543e983730156074443382ef0351238e38f8bd12516224246fc6712979236e01c938491ab2424496814f1221233645e88cb83ee07ccaf5471180fe1c42156c93503e607d4a1982ac917f15c430948a585623da222ec45d1149104605294f8855b24d41568411117e10c2461c5e11fc122fe0f981f5228922ee6428360915b1c7c5e848a9815a2de2451c1f703ea4db2437c9db119612bc4eb41e583a21ca40f2484b83a25712156c0c30c0a0ab23e2c86f123d104649a935903ea07cc15281af036e1c1437e92db0a420094010851d08220fac25e84a509f612148c84411926a4d6437e81f503e60a940d787c525b613ec23d80a90e164bec2f1884b136e10444b9486f922e1044486484b926a4d640f992db03ea0a943e28705036e006c0de8521004a129c22889d10e1653323e2c40303ea10047f094f912351eee16b816e8e2316a4a7c46998a42143c332451f80fe53e21ccc1650731145623292c48a1b17a41c644cb8a7614b47bc439d920a0184457439b839e07340e58a62873307dc0fa86bd06950e5e0e681cb11390e3639493e283cb3754a8641a385164b7208cc4210861009e04282591db9008e7dc8e70803b0f247f84015802a008c4ee4015802a009c2e99157072e005400e835107320e74011848719ee279c39188bf1352540c41587d521920c7c47d4027803a008c1cc839d11be2c7c37d81190956009c00a4119802a1acc28f850d2a11007600e898c804f22fc1a889288047046401184231371008e4f388bf085627940d189d2802b00744f3839b073a008c4c689eb24aa1c644ec84d70d46079400a89b92c26109449b89e50bd60e3200ac9e713d61c641ce839b003a263492a89d90d4600540f2839d073600744c6925513b2135c01189e7085614544f2401583ca27ac1ce839b003a263492a89d90d46135c4f38719004622fc4ee84ad004e207c41587d5106217cc49b8015120625420f2c36d06e61eea013c72309cd007600e80010d3100764f381e50a3e00741978027059a22ec26582b706c91a660f288cd13ba1c44b07869913ce276425687c512ea053c4a847118956279c34c87190d4a0dbc45f84c50f8a008c4ee897509aa212c4dc886f0fa620cc2f98711126d1f164f386990e321a941b788bf07320e7467b88e3004627744ec8153109626e443787c50fa620cc2f98937002a43241918337061e23dc12b92c690df209c273484b917e584c2138425126e228c4f28b670bd64722388c015063243220f2c1e50d3300744f5463f99ee121a0f2c16906de279c1cc839b073a1a9438c81e50956212c258842d0856276401188a313ca4b7c2508423036a06dc38189b92c0e583423c84db106652ec4e941e593ce1c64352801d065e22fc28f8027004618fc16689510d92053c437897510b61a6418f82b713510076aa9836f13ce00744ec84d70d560794215802313ca1c8428ac5e9071b15bc87641e59372108c00e402393ce0e641ce892a803b279c45f88c30e5a00744fd872300461c4449285d5085e22a40e984ef1046216c4c189e713f61c8c45f8399073a2c7c243870b19ee1894a5c897680471c8c21289c1004610bc4544023917e4cfc40f882b22aa1f545e880152a8e24e200ec8c3065e009c00e8023084a10bc0f28015135203141ba835d11be059c24381e1100907960f2842f115a174c39689e7117e0e641ce81d10e22121c58f8cf70e1625ec28a951e83cb10941c688bf13ce233425789b903ca53444a841e5839e22fc1cc839d03ca1c2c58f88de871b174c45f838d11460d749a189a8918727944ec89dd11aa230c451842711b617a44dc48db91aa279c1cc839d11b624ae33886732c11236e35584d706de22fc4188df3103e2334a8188da91871aac26b836f13ce22fc5b3881f125619c4461492b917e2d9c40f84d713ce0e641ce89d319ee25d433988c3906217a42f588c3137124a68d389a892430c64a2149198aea0c6ca8d49138e6250f204cc1d901325662487cfd11ed60a1480b490b83a65282481c31f219123fe7e88f6b05063b9247dc319128523ce38e914091cf17cca6d48e389b2135c4f648df917e1c4246dc35d135123661d4925a91a30a441a6827e91931ca4309460d839e183245fc8bf0902279a45fc8bf13a518362f4860c9187584c49b48bf88f60e641ce9616841f021410748b391663dd245bd57b1ee922ce7ed82831ddd22060dd871490d300fc29d886890e70a2477e48699722508241ac53b22191eee00a89368efb1fac6c6444189b2135c22047778a764fd21cbc39707323aea3b3c0310a6a323c86744eb8e3a13aa388c397073255aa2f7c53b219d165624593a08a47154c726451b80d61654abb45158ad21892276c07f09d316a4aca41e589ca079421889a924ae174c4d4850d0a2a1604a9941e593521cc400a842f03ca24ec49e845f8bd255120f2c4e9103e1fd492d83a908be07942b9856f2476240a22fc399073a283c4f98cf712fe065c91d88fe83cb17cc86041198242220200ac0150232079422f89a88997230c471814f117d) (ReplayFast.packedGroup 6 0x192c4cc83d501fa03ec2a8860a80a349d444e404f8732229c257814d069a0d5444e88af112e1cac43692e505c252a2013c8a1004e0a0403589e1055a0dcc0f480ab032a13540e9804f06b6175ca7c807f019a1d7c3b0876322aa1fd48a7882502a6052c0a892791aea1d3c0b789cd111e03f407d840f24b64a64028825f0e85054e1be82ad118e054c5eb88cc809f01aca02819503a6135415680ab004e0cbc03589e106e607a42ea819d1256231444489a5129253e403f80cd0efe582c3af876104be45543fa914f189e103c0b78d75009e03f407d8742833b0ab4395851f24950656013806b13c2355c4e188d7032a26c40ce8a0b0baa256c14a892d11f50a560f981f7055a072c0f8897928921f320f8c2ad01560c441bf87d30eca147c066419d9aae278401389c300d6235c0ca89b102960ab42f984db11c6228c38f87cb11ee4d7a0cac88d06b6282c4ad8c9d0565054e4629257116105460f48969110a4a3a013c8a100d6355c15680271386249c46b82590396021494c92672519009e010806b0026029c4f08151055a07d44638027122d0546197836106d2008400980a7055a24ec0a887a9189e495c4728209119624320a8c1d30eca45dc030925711c901ae4f08d57055a01ac1ac834f06ba0544457893113422734505825903a64a643d4876522ee495c1ce415180d60d3c1ac8d5700420ab4149801b018a06540a889c3124e265c4ad825925321e943e0949d0562232c4bc415186ba0d3c1ac81db06ea07dc0f98151130e06744c7944912da07c40a98673133907c6351899302b620120cec34f06b20d740a889870e3a0ab40e988e682a70ab42f9871d03a613541b988311066207c3af845c82a31c740e982ad01561a942908917129609643a889bb08fa13bc411881f104a202c8aa87bf0ec60a6414a8337293a033406786f3033a054c0a8802d009607c4230475183ee07cca248971029e2722290c6a50e3a1354156837303ee07cc2f987510f5220cc94c82590a42247ca2488d48a431484287851d0a2e237a3a8c2ad0e3a074c413876508bb1ff499f8d6322ed0656156837303ee07cc44f88ab112a226c44b84db0be61c74352825925321ea43d287a7104e1ff43e086f724b6527493e82b1032a2264277944908b901ae4f08d5711420ab403584110ea2282c4e1835706be265c49382592b624a641e887a5098e1f0498c89f88ea30ab40fa872b249601fc3a889cd06be24e448b47519ace0ab2208c2ad134a26d41ab835f130a245412c95b125320f443d284c70f824c644d6406b855a07dc0f984111146074c38e806b134a25bca2488e7135501ae38e8169055a4c2c93a924b0fa61f2c25687650ffa45543eb89b7005a01fc15681f303ea103c92d9299189e01ac9d087f30ea21d74291808d1f82187c7f048a3855a07dc0f989b1138625e438f944917a21f364f787d30ffa2362208c2ad06e610444d889c30e3e136c2f9924b17a21f4c3e587cd0ffa4554429840f2532281c4cb835311460e6449386a113f20a1c41892f7092223da503d35f0ce6281a208c2ad082254ec98587d30eca1ff43eb8d63136d10460e982ad134a10444c28353073224544d69347264e207c41291550ec64a64143934088230cbc36083630bae104246ac93111aa24326b3d53b26161f4c3b287fd0fae358e1e0925a8567052c0e584db055a02ac1b981e9019a1dfc3af876122aa1efc3fa914f2532313c9a5840f252605bc12f804f056612c407e87438e861fb49d04d57885627823ddced10f763b8a64ec07f2a5918a615685f309b622e40e5896906e60dac1b2894905020cbc1cc871f251625543e987cb0f9a1a8c25892810fd21ff48aa883110a61b24298922524b64a642a8862903dd323e00088aa98c300044d84b91a402265a521c9c102791e86262815b0f41285602d8f3c942312c47624a0f863e07441c64a0d810a4d6a504c07b0b4a09ea3d0c1d90f412816060802894030d2c0e3829d23ad12560a681cf092927f6238924f0cf20b2a21fc0dd087d0d0e1a18364901f203c7f292d48abb15745214865863e54bc4324015802a56124fdc0152bd1172600a85c893ef005497049f5802a56aa35ac0150d6927ce00a951493e30054a6049ed802a4aa24f5c0152b5d279e00a8f5493cb005492f45c5802a17124eec0152ab9276e00a8fae8bfb00542fe4645802a19124ecc01521b1275e00a934c93a7005493f49d1802a44fa4e7c015213d21e600a8878939700548e349c7802a46ca43dc01510f51ab600a86ac938b005486f49c1802a43724dec01521c100a600a80288a4b005429249b98d8616ea4d4c5031071268e0f991e2933f57547b4499b86aa0d7c460499983ee07cc1718f58932b15d4a254881837222024a8c1cf12a113ae0e784ea919317ac46449198ce62462221c513088526460e88fe8931b02b46304989817e53124a3d48d128d24f6290893c8bdf00fc2f749838e56540a4bfcc9d1a4525ee35894a692ef14dc9f349758a763e324b9c52f288925ae08e918e92cf0744a86495f89ba3b7a4abc72b2b4d068e03881a2856b005414982ad238107c60f882b492a7073c7c249518e3a4aea4a6c30f21ad251e2cf911692870c7ca89493d8cf642b2473c47d11cd1e0e14590f683df07bc3c1455f8abe473a011c0231eae3dac11c8e5a9277)) (q (ReplayFast.packedGroup 6 0x7d40098051121225a406f894906a20d7449a88b9014e021476e40df81be1c945f040df92120ab40558bd10f961efc06f8a0d1171037e48482ad06ae251498c927712a9014601380b112d2043c4b1835b00a22522058c0270036109421188970d8205440e981d10396037c05880fc82a3009c0a88962832b02149804151804e256c15685eb004e0526aa28be0804f009c087c425003503f60e98c6080d71ac4a3e4027804e05440358892804f07dc0f9802701fa26048d8832900d6240207ec0fd055a07dc0f9810f23620c3c1948feb134623c447e81d106fe17ac3e888491755043e08780fd804e0ab4465897d0bd603f44bc81d32a8903f646581f3249a3fac8f188ee804f065434c82ad03ee009c104814901fa0cac4808feb033a3df47b48f790d1a0b6c7ba81371e2d06760a480fd065607dc0ce82d9224e416a0ced00720061a341718fff026e3c9a0a4c02703ee05220cac2eb021d05ce7688ee305b23bda087c699004e043c0a8c5170a1e15ec0f9824e82930bb480382df1ed1043e15680ab029208244b7897d03a2043c2f58051260e47149ae82871219052615680ab11e223f40e8810f0bd6014498391c526ba0a1c472402783ee07cc013410f863a0c4447740fd83ee03ee80c8f6b05b23fda06fc1d30396235a058c0b11405020e0e980cc80a7396c027d2f51d05009e7db8f5705b23f1200dc01b004e139406f401b855a009c2f5804f0156014c041801b1362282c607935d0b5216cc03f94f9124d006e0418053055a013c0558027003617ac00088c511c2303c9ae85a90b6601fca7c88b48107014c00d8027055a02c404189cd118e0d641a789172402261a058c2ad1416235c1ac834f1722249a041c053004e013c00d8001055a02ac2f588e101060d3446088b901621fd44218bab11b902c60fb81f3240e233ca2488bd029e2372041c6090a1e008428e81f50026029c46188b480a70ab402780ab004e006c14986092a16014c1ba835d06b60d4439888d7118e22d446084dd1266096446995b122ce1ac425f83d10f521c546dd84a10ffa119c90388ce80a70ab402780ab004e006c2f581f500a6231c4d2835f181e4d74276891680a7013c013801b00a642dc46240538d82009c85b8410809f006c64788908037228400d804f00a605a41b4401b804e013c029808301620ab405585eb0036145c1d980fb124e13246dd847b11964c7c3e240fb83960ab42f5808524de4a343b2884d17562672058c2ad122a49bc4c24083855a02ac3948a0d216e245a029c05306b6009c4d38051855a02ac2f5805080a7009c0278053136e072c0418a0b249a241430481f31fd6284c7e084928107136c0e582ad0bd60dcc0fb81f30e36020c058814b0d4a4934446895b056601fca7c85a926c24cc42c2884d0cd64ebc08782ef061a25e2067cf391e4e0b6478b40b1a49a265a041c60911ea01ae7f589a280a7013c9b44051981e1c449ae404f804e013c0288053069a0d544da90b71399014e013804f00a2014c48b893106a242dc48a4053804e013c02881cb055a02ac042928d26ba1d848a789e9004205a400980a703ee07d41a88c85028e1eec4a4405182d20ab401081f5002622bc1aa8351014e225444e84e9248d013e0278897009e1b040b482ad004e17ac055918912120d34314894a809f009c1cc82ad0bd6013c02880ab2312246a028c71b055a229c44a86a3096216cc4228876809f009c38d8399065e0ab42f5837305020d341cb804f113e229c44e84db0162053435184b125022bcc3fb85af0fa61f2c3f487fd22aa20c48f5925b25321544028404f8732013c25889ad216e26fa027c32f009e269a028c62f03dd013e15680ab0e3617ac0f48c0f26ba2f442d5808101061f4c3e587790eca1ff48aa81490fae459c14d804b04ca1e7c3a583911b9e222a013cd5700d6009c027805100a6265c46b8399069a0d540e589f91362282c4ad86a31146249494185a903e1014e14082ad0156074c06780fd01f60d6c1a68945130e26842f984b324f2457440f882122aa1fd48a7840f02924c0c62780810106221c15681e900a61d2c3cf9179253103ee0e984d5055a02ac1b98889134a26142f9839906aa26b44da8629029a12bc93c871d120603ec99340fda4ea12cc257898b07320d544ff40cf9182266c1cc834d11c22314492927480a30ab402780ab004e01ac6ab80fd02e6074c02888c7118a54ec98587d30eca1ff46b180ce80a3074c156805102a202149468763104a1f4493c930b136a2614359943a80a312bc0289275122905ce1568927132e235c042839903964a344fc8761029a453c437817281fb013c013806b1aae0ab407e8927132e235c042839906a2072c94689f914161d840a6892502a7453c6d140fd804201ac00980a7009e009c0fa81d301fa22d4460839906a2234c47084e9264d03f60e982ad01fa0544042928d0ec6209493c898b07320d444ff415192220e6449140fd83a6135415680ab06e6053425780511222245c44183510be624c448492790e3a4c9c35180fba2ba4b9440f849529521634418865101f501460e982ad010a15ac946404f804e01ac6ab82ad06e6224444f887f1156226c0e784db016217cc1cc88a7029a12bc027889500a20d44457889724f21c7499386a322ba4b9440f8495295216d42d6883101f7) (q (ReplayFast.packedGroup 6 0x5392246c00b0c0511f600587ae88c3002c851445d8016380222dc00b11f1116600589e680db002c0364457801618ea21ec00b1c3110de0058a788827002c79d4411801649ca207c00b246d0fe6005912e87ab002c94e43d380164c821d5c00b13a103be00580ee873b002c8824399801643f21cbc00b10d50df6005919686e7002c89c436f801643d21b6c00b21e5039600580e48667002c38a41c78016071a179ce1d2af10bbe0058a1507650ace890803727250a6e28982b283d311f4635400ba36e362c0058d91053607a41fd8cae83d30e7c1dc81e88567142c2be429b801636441e083fb03d307a46cb833319620f1c6e441e9878a07a20e2c5430389099612493c684c703a4974425f8fc61ffc3b64213806208fc17841fb850a4c8a0f8c29104de0d920a8c53b05ba05420f7c53f1b8507aea0383ea83d337641e58cae838b166c36f828d0bc1070601b90ee837714e416c8150800f432c0038262836714e416c957e833b036c9b84151a91649ac41a412585b61e8a08bc52d27f1002e8db800b033a362a089c3f91069002e00584dd09be0eaa087c7270c21002e0058d81095606ec0d9810f07e6064a005c1c5095606ec0d9810f0326026c050807f09be138c0058117024a044c6248a6f03de02b4360871d27824d6c1ff8405184e34c46a38783007a14cc1d0851b1a41049608b800b095606ec0d9810f03261c1c37f84df024a07a45ed84ad27de2f8a092c11700160f4425581bb0366043c0c9809b00fe35240f881ef0d8610146a341178016071426e84df17ba31bc245811303d20492089c00b07a24f5c0f8400b895606ec0d9810f0326026c03f84dd09be002c08981ef18dd044e00581c5095606ec0d9810f0326026c03f84dd09c2138c24784910226045c0e0835d17c629dc0a88c6c838313846128bc714be0b8c16e81d3235a30b208bc72b022e2f3c9248a50822f0b7416b90c90fa61f2c3b287bf2276045c9a08a7706ae297208bcc5106ae3042089ca7117ba31ec16e82d706ae0d746098c29066a0744987837e8017071401d81eb072612ac0dd81b3021e064c04d80a10126002c0b484dd09c2134c26f84e303f629c45ee8c4b18de319c16e81f909160f542488b13042630a40e0811702261da407f421389c2137463384df18de0d3c609933b17fe0c9449e91991b7907ee36081c5095606ec0d9810f0326026c26f84ad27c22f6c537815185c60b740e991ad02a107be26f84e3189229bc63a80ad06ba309c395935a838b043c67a415189ba137c0a8419d89ba138424181998902319a0a8cc7918e612b4640410f831a0674005818d050206640a8810f038a187c2f041c583320544288917282a312ac7f0940326ce1022087c35d001605449ea818d09be138c2d485d3038a3124613810f18e107166c28d2719ae122c1418ab31b010666255853d0a821024a018fe082a313745ee84dd02a231ec0f78c29031a066427084dd18ce07140d980d714e254a463c41ef89ba138463384df18de1bfc0d9834f17ba07bc609419989ba2f7426e819918520d3c60984e109ba319c26f8c6f0dfe06cc0f7d149061e4cec1938bfe833b12ac0ce419989ba137c63793d502a231ec35184e118ce138c62584d30e3e066463b8d85091a116c0e0842f14e107061b680ad115a0744109419986da134c2f4819882a3138426e8c6709be31bc2718c4b27aa063407c800b09561c1c37f84d306ae0d745ee8c1318520dbc35581510dca174c63b93150bd21ca45d1881117fe07040cccd850916115c22c88310dee1f2c3fd8af30332104a0e0c4dd0e1a023c58981f9063a07ba0a8c6df04bd002e26e84e109be002c6378b6d18ca0d641af8bdb184e31d463981d508fe19c4432400b895613740d981bb001607ec14d8b75014a0d4c1ac8193182e2f8c6178151063e32020a8cc2f09c231b45f1872b0d5607541328c0503821c3486487cb0f7e44ec1578309061a054423f8c808537137400581fb095606cc0dd84e306be0d745b28b590e560a6c0c9807f01364924520429b86be0d745ac84e116d62d0c26e800b03f61cac1ab8b570d5607541328b4f03821c3407c829b06120abc989913a853713845b58b43061e43243e787cb10b61efc89d8b7308fe354416c81ee83f72dbc1af8c7a801705a425584dd09c206cc0dd84ad16de319c052835306b2064c6098bdd185203e414d933b17fe0bbc15984e109c6468410393d501f213745ee82f31bde332c245800b1bd60924a0183ed07e22c4c1e98d5d1b9237e40fd92c085e7138426e8c6709c60ea462542ef83821374386830d055e44ec3e187b31a0631e20a8c2f7026e34f433181508567138426e8c6709c6312c0e0870d0616081c1d48cfe8537138c26e8c4b03821c341878311063a2ffc58983090616023c1578207174644ec8f38c4e852b2dd42568b6c84cb19dc18882b105e60e0a12fc25f04ca500c3c08d47050e3482132cca1051207c212fcced19923394142848b196907c669c848b1a7505460a88e2883df34f421b8cf083d3138426f93d5268a48ac694419d836606ec0c98cd701f2002a0a8c2d91b5d049670f82e31a75043e2f481d52b1503f6594864f164d037ea3c924e81630b84587405181ba10f2013c5370d86502442e402193fa0494239401b8a7e34b2009c027112e02c4013801b0042) (ReplayFast.packedGroup 6 0xf2c74449ff85e64cd24fec47b22962c6a4fcc6e908a127be74883c3205d27a623092e30a49112622490f893cf402480690131fee403c4348f6a93b73bdc4eacf7d05063f8a4e8cf6d20520b647fc49b186ee071a0a2c1451d0d0c4e18989b0939b010420849cb951e2a1c18c8a88876f016c09083b693933ecc7ab494b92962772058c02f0161270e2d18278937f168c19949bb99a636641448d22936f232c00e8287110926d67d282451ccd12760da8479093a11424d8c4ed17c20c8caf049ad95ea2c2c18c8b2e90e742244398f8a9357553c81349a78f4a5554aa783bd2add26966aa8d99050a348a4d1c5570d05268672d8f6f077a3db24cfc281271e355498e8cd2933b14b42949026933700f478b4999abea2f824cbc5351ce91eb680090570f5a410a4c9c06d1a211d4e1e383c10ea5263e0f093b693170ab49284987881e46f22dfc1bd0b7e0aaa4c2c07728a52606000836a92fb0ce416485191b5925e6139833912e30ab418641db83b64eda2d3c5a70a4925be09b824a92db24e4125496980ee09f24b1c1370b31256e207914692ab46d49a4494b808205024a4c7210d39251604b809113b50bd65c68bbb17aa0bd45f3493d8a6e14ecaac8fb0927714fc368845a900f14fc330c43d0cc116667078599077a201a49cc55b08251f9e72087e71e1124d629e85db2b821b6c369845a8d6f1564971437386ee0ccc1b986b69263169c4f947ad93aa1eb49b9492d9cfe3f9c1de8fee924b1c0c492492ba0fe3abc1de9084911f223c24746798e5a19e4199492789ba1782484c5a3121124962d382ac92471af4a3d491f8e5a189248dc5d90b8e0ab248bc43d25fd24560ac89029223128c35f467989c60ed433c89ca921b44449624909868209e2482c4572321240e09c8137032524060d881c301ad23f6283841291f73c443478f1291f313941da48f7803e031247ac43d0cca141c34148f18b5a089a0ecc1d9032523be381833d061922ae36a88aa91cb4e9c0d788e481ab035406981c691cb528c288841291c714bc68f48e18b821cb42e686d311bf0ab419948dd8e060cf418448d986f60a9c15480551199235e02a822c9197232c71e83c91e1523561da8eb291a71194a7948cf880236ea466c37d0459232e7808f05078638ea010d13500411ade35b8524918f4a7c33e85248faf1f5c61e48c5862a4f42461c71914211bde78f86f71f063ea2460c51904f922f645e8f8f077e3e4a45ec3c507723e6a45cca1d14be29c4a4b8a768d7729bc2568a76858b0b141a586bb0a4922d68c384089163423c85f48af81de4642455c6dd0665229e63c8c8109662ac2451c4e3076522864508f471caa0ef47a648a191420f241dd8e509143393c1e18f42855b19fc33d852484e30a4c156837b04e20cfc4e081c6913f0cac12a489d8cc619941a885091b59226e7d28f9107763e6244cc599100e0f247064897abca0a9a44ac4e101ed224ea8e8a5091230cfc1b0488f867e071a446c6d30db60cca445c4250765222671c8ef9077a3bea443c073018904168e58104910b42cca1f8eb707763af200ece7b110a007473e488587760ef47404883825e04d40e346758ac619d243fc20707ee0f5418084dd0a4921de11689ed138a071a437c2492355016603892cf00e20e640c18059075521ae0eb880490cb03a43b04845a1ce508241ac425075d20ce1be822e905f27b40e3481181d200a23d3c7a7133d20368c193bc8f774ffc16481230f75202e35686e48ff70b741708f7c8fef1ad42d047ed9382446a3f4c51905911f5e18a8bf48f9b513c59e892f167d1f169738b768f871ad425046778cee2a123e0c03522e21d6ca0d41fda73607f23ddc30b0aae15ea3d7c33f05211e9e17195da8f4b553481947a39eee3f7414290548f3f14e401d8cde8f07424c80b4781a21e26e23bfd12913711d5e01b87570ed915462cd85508edb00dc70342b385120aca383c2890b1a1eda2a9c70717c105de2c68176800f40b47de8553000d1da687d95a305551d861ea82ca8ea321f42ab8580893f127c2d0465f8cbe1d4478682831fe51d4614282891dc116862d083ea8e9f1274440474bab420e0a3a1c6b5094d1c5635881668e2310ac2c1470da09e4cac777903720963dd48288037279914167ba8f3105ae3ffa003d04f208240dc7de904b000e4142159c06905650e4e7be8f711ef63d5c7bb8f73000f07b4298858d0726122c315882f0a0a1fb43f280068e0f120c2408be48dff0dd439a840e8def3c7c17182d720e119de5658add15d218ec572465f9daa3e741438f628ca33d9c76b82871f55192e0b0815d005118ee97892788c5f06bc932462986f2047c0e343cd8e46074c03083cc8c23077c05b81c688870ebc22194008c1715042c04603853a071a2f9c339226d175639784bf09f516d619984e5285116be39784c909f516b602c8055038d0146315805085770b6c15d45aba85657fca3c459782f2071a2c2c077038d15f605685e9254915ae7be855da0b6090c74b4551851a526a290c29f2a01147e81383c91d29147632f851b0c6618d430d86230665146e406865e89db0c4c56b8be106322b6a005c00b140113960058a1489c7002c2ae44e18016486226fc00b1ea5137600585968933002c24c44d3801657ca24ac00b2c01034600580d08923002c6db448f8016)))) (q (q (ReplayFast.packedGroup 6 0x8cc7618fe525ce2c6c9958ebc9d8721f473c89209d7b5144816492195862b1c55d8921156d3ade02c8ea69d5f43444358a5c9d4f0ffc0044e8f815a2832740c121249e4b8c1164e7d8ab2108202cc5830c3e016252ecb1b0626404202cc5831cfa39ec119860923ea3a0402c8fe115862b1c52e8fdb209e3dd47478eee80b339f473d91f51d023c1c868842f028208cc9fe805910fa155c1da83ff163655aa740c7451cfa18241198e891d023f845638abb156e0c6480b8f6b1dca3f44747c58f0f6d3a267448ac3158e2aec55b8ac1063211fc8084e898626243a740ce7d046604848a586b703ae16042a08a87134e55ac5618483158d39f673e85829cff07d473d814124a6463c0208071138139f630f81411cf610bc1cc87450ad208cc73e90d11cfe2c6c9958ac715762b0454186711287250c55a4e7f9e0e493c2128fd49cfb050473d842f07321d142b482331cf22b0c5638abb289a2ada1ccc1f5008201c49c889c107311d160f087449cf706bc8f44a27944e28d2738cae117c211fc5724e558ab223e2119c9ff046605042c18e010046156c8da95dd237a15040a181af03ae078402c861b0c4639ec72a8b7722221a048818f07066644dc1a391f49cab008c3c18e751caa444473892c528b139ee2c181410046156caee8143035e075c02c81e1237a38045098e7986261e0a02cc42f27fa01648fa922c97572bd45d58b3e9ceb358c1b04e71847e0a2474a4e559c6e08fc7684e4d85aa2f82720c43d0cc932a62f88ca89c0338048084e3d9a8e071a703d2d5075e44042b0830a91f7430c14488fa950f10bc9fe888a936b2a1c4da82411c0d38d673383c31f3108f611e8e35048a08e476d4e3b8ab6458271cc541235538a600783a4824f049c8754e1f98e60f1c70ece951cb60a2471b4e198dd2190a11eceff1c7208f476c465d868a059a32bc65d0a02195a703c23f1d853806747823f1ee937e631c90a09be705ec2d64defa58a11c68818bf908e211cc2b18f9e9bd70f1c1dc8ea69bb316cc30741299e0e089ca3c822902524b8a6eac5eb2405372616a8f689b7b22f41664db7aa0e321a67fc51919fd36be5ce8b789b470be419d81c68d9f1b5c36788de8317062c0c081c69b3b033c63149c993923f0a162c6d1081d05760ae82c49b2f35d456f4d31831205fc0e34c0f9aea25345f049258e16249245ec0ed181d226e45e889a99cb33946984d918a86137436785e09b17168c1484d3d9a7a0a426c2cadb252a2b926a3c74f01dd26c67968d47206903c607880ed13620b226c0c2e31ee935d63fd8f6b1e520b8c80c4d679e52406416d8ff69ac70ce47f04d5d85be36ca6abc5df05220d549dc4d519ed63ca416b8ff69a93533c21e42c385860c32693c2811a4d05ae5ee816b178d33c6678803d00723b3a3fdc7fb1e2e0b7c79c4d4785c63dba4f4c9e91ef134f613383648c1b2a1456e8ae70c1a2b9269dcf711ff60b6481f4d39987a0b324f4cf3505c6416a067c7a7019d185630a89e899cb15d46728c409a63339458348df86f2237a111c26b044534ae8f9918721a533b601f8cec84df09bc0b34d298666578c7a44d2794123f82690c1b7055134464cf888c99ff142c2f04b2da17642741dd90aa929b2534a9e90150d1a4062546ca8d165a2c944a88afe99eb273c1554cf19dce00d47954ced80723b42672c5730ade2c2266fd16906f9088e111852499af18b47b44ccb9e6a3de416b90028b8b17149a84cc9a70a02340348fd68887144c2214059a74e0162109c2df042532d608f94e0802b1a7c00a445983ae11624bec28b12f9239614e88e483f714d40fd49f7a6b227da658c72923fd32be01c941890f71a7c43d4b918c822e42654c1cf22c918461bd8610994b048c9194989823a262234fc69f00250df6103837c99431c849994c9d8e4247f2326c7210c991ede14487b6992b1a04a404b5b83aa2d6a2a6c1d70a99323e78b8f2505063b3a642c2091c2932068888223259131ce7b6902705123b9a636cf171e6e0a247674c6b9e563db416b8ff88b4f10bc00985a698cb40a47b682e31e551e7682790211fb61e7477749c58612531c4e2495592aa1602630c29104fe30f619c8290985f464c25449e5a98e2792612c3c120f1305e22b847498270d5413f4c0f81e2071a0ccc19918f12c2e0ae80d482c3007c0b08ca8953f2a9c18d8a9e95db0c4c578929516122bb457b8b0b029e2b6a594c12125ce1c3c4f44afd97922ee45f0954915352bc65788b2915ca2c9c0a78afc888f0b1c22382c882eb4abc0ba4c058e32193c34b45a7938e169a5ffc07704fd2fd67488fbf046a3dda0f4c48303d103be07784d2918f231c19947a781f21e9a5f3d5dd03be16b4308822a97cb284cab64bd18bf6565a5d5c32115ea2d825c8c33d05911dae5a78b590ed62ce25c6c5ad04552d4e19e845c96a32d441048b3a961f10f495b447d8c520ab423e4af5863a0c8c5f04ab3a52a2dfa544c725070124c638189308f8b11ec3e248bb91760daa119c3f7151208e41198c9495633d6c5b0831716a52a261fb8ca5046a34aa543cf8b210e090c7544a798d02121a52ec47b08fe3c1c5604a15840e08a41bec3f706f9284e5b9848316dd282e8808a0a9423138c47c4a0ba8f24d241d740df81be5122503cfd3079239e2501d337151527be4f790529403) (ReplayFast.packedGroup 6 0x88e21782231396289c49089ad08f602142754239847a08e41b38339236256248d38a9f010a296418d8a669d7b1014757c75104a6263c756d35110fa0c4c5c1c7512a7d2bb69a8887d062513ae4e58a272b0e0e6c0ca819f09d51d46215875093ef4a4483685248ea327dc5c1848725aa11ec3a8898f06a60d7c011824b15d927de2158b8303ae4f248a590d122ea39544c789f7194a07a4ab549f793ee40425c1c24b170532963eb8be117920c645dc4c25890e40425dbcbe1178e0c645db4461824211825c1c7510502263c30f860923a63ab40118ca50d820d54a0e91b106263abc612892b1f122e0c4444c25850218241f98c249d6f01cc4414ca59d5a187c3a8898f06ca3abc73a91b1194a38cc61e4eb3883a0bba757c4251d513ab69c5862300463ab46cb82c5858a4832756d38b0c36188c40380231b2d3aa6891918a9ceb0c4caab4ca9a0463a441de902e8ea3263c30f8569085e1d44011824b0446474c23d92b719524b547524ca98cd20c4c7fb8f6b20320b645f08ad715b632a451247518ea2467c9c5862f10d63a940a04751931e187c21787511d52008c1258223062604bc09a8379236237ac73a96029d5305043a88ea9131e092c1894ea9a5aa57240f1848695073ba41de8e369287078cae44751931e187c2b4842f0046092c111847b0ea204bc09a8ea906f246c443e8deb1cea19ac55d8ac712862a0a754c42f1ad637ac3c1842b12411d46125862327163aa46a88d750a7e48343a88b91081d3aa630f824b0446008c7b58f29201256b4807955708ca1094ae74c0989ca071c17780bd00511f5e3eb8311063e3022752c42b090d3a8e156887c9d1351842dd4e7f938246522c2c0730b0918ee59c8b6f15222d9431d8b749cf30044a1b4e778b1a4882736d4a3111d397605080931381381e0978deb80da4b3a6e5c0e908b902c6347852b01613536361893699530744a8f45558aaa16025b1c9eb225912662338498847339dc11e828704710d1e5b19295170108ce1a3823291db3344504840891d32ba456c8ae511d223b46548a84946f3bcc1e48e36926f24dc42e49519462285c51b8951145130ce5159295146130968048e85202e3d7480649bfa72226fc6d64c17947e4a54522423b8b1e372a11cc23b048a08e47da4b2b8d660d82479cb1916022c4c4798a2c92bf2aeca9d8ac2926f444c49b47f7806600fc72f47338b4a01ec3fb88c684471ccc11193511656305c9628eb28e67088cada93511656081c1fb91750e66088c9a88b2b182e27fc58d47338e66078c4af81c8982f57e49734b2b84464d444c7887d0626088c59590871d520f2483d4b2b965641f41e58ea496570f141e38eac844710ac111477f8d6e14944f98c168b47115c22542238efe156caee814303ae263c9e48e7b0282182402c8281224648b411685fb23ea4914111850b0a82507488892c51656395ca2c85a31c020a2c1b287e70d822e0e8958d7696571dfc2ad81412bba050c0eb9123045a48b402c8e7b2792088c2a088d4844747d413585fb248a263c21780130446262c1ea872d06c92ca616f8e6e961315048da4223885e004c11191f4946b3dfc16a8f9692d725ac16f82d51cb925ae75182d11cd91dfe4c7896b0a8228d43bf8312946b28d4808496b946a263c808831312d655aa562cb2916352ac69738b1a946b008cafb4a23a0be3e1c16c908093fb2b945748a8522862b624fbcdeb184a3a924b5c42502e9252e2fd89f68eff46d43a845a38aa62c6c190831d1865120629a877f219d0eae5938b05063e2b9202cc3ab0b4627fc02c838b15762b1c8be91751cf6078c3148ac1156e120418c9010924f2ac476448fb8ae62e0a46ace8520120f1c808487387f636ea1d5c3ab10e623161fe800890e70eac349c61f0b050eae02c838b22ea39ec0f186291cf201640f18143023a39ec0a093c9075622dcab885a3079655422d1c71100b108ce2d186be83930df45c641759fca381a02cc233157e07240ba86df00b208cc4a68b168733048446386150e1655d4ad241758732072402c93c9046605d4217896b231e33fcae08739023e04843418b1b124e0ed42a28eb282eb0e649e48e7b046645d4757839903920164119814101f205d46a6894c82eb2c9c5478a3516122cbc04284b302ea4c2a1ccc1e107321cc48a444ed808a10421ccc98f039207840a1811d229a016411989fd07fa570446a41c99cf608cc0a081c921a21a4c2768399157d13b60e48e7b10e605021ccc4ed073122c65619295157521ce0c692528d2707241ae81411cf64f248ba886b00b208cc0c6866316362afc4398b16839322c40e48e7f1d1107261198abf1162004c0a080591cf608cc07c917507320c4c31481c90d262c9c5848a8f146a1cac9858a0d010a1f4c0cf95388d2723144a593e90d264caa462c8b70d2655421ccc7830732243a458c1411d6e016473d823301f2078489e914d22921cc445892531cfe01fc4628ac31506521c56448c5963622da458c1e122921cc44588ac3158e2b145418ab71582231451148b19162198c4a648c588fe2d9c41187b9118a2b241a88ab515720c54a7348c58ce6073c4628ab491632c9c5478b2b146a4964597487390e623ec458427184e20da2744c233231e047c0908e88929739ec0a0839900e2077c4a54eb7884a01649a8898f1d6e)) (q (ReplayFast.packedGroup 6 0x30ba47ac6fb11e92276145889c80170ddc00549318e1624c224ec703093924ee36c893a92f307d44bc487f83ee21fa28ec53f0a39320664092d496a71c145a946bb8d762aac9978085189231d49818c6e9daf3b5c5ee41fd806e07f27cbcb37252a2cea00ad5c119fe005263ccc2d252a31e2757cbdd15322f7c0e787231d5d3d9e6fe8fc4935b119c4d642a18542528a7aec3292b9127964e782a884431d1c110870b13c93d66643929518813b0e7618b871eb22f220f4c6fb03d13d2e0e98a4c9e4727fc8d580229437074c50d4f13917a0b1a70cce19226d3c261718e5a9dc30a7c9164ea597f2434c7844e3d87fa0a3a705d0a1032537f679182e31ead3606315862d1ff933ee14e822699f342c47634a7184323d9a35dc6bb14e133267bc8ca185b2400a613c9d9045d2fee789832c965f33e42898cfa961713d439c49759dc225d47cb852b1f252ba623484671c792a3617d833d06652a0e7bb8777204528de1bb82c686870d941bb834292a33604798492d98c6558a488c6fb1d4a4ae217ac03907421f843ae878f01124ef42f78bfa83ff19540ff428f85ea10b41474899a06a490c74b428f9132177c200828e920728dc773489985ea10b4004813702620bd420281df00124ce4480942f09ca37f42ef840107e20ec47c781d908ca229c2518aab24264cbc2b78c708d6f0ddc585428f85ea0a3ca178901051a14f42b485a9061e160c2bd85590d6e11ec3ac845b0d42518c1948903026e47445c8859917c22bf4a218bcd245e2a5a3acc3890e711ade2ac85830462510406386b728b206643f391d11cde14e484b892c88fb55ac48883c723e10bd617a853d0af6155c2ac85130b0608c4146847d051e0a048b7840107e20ca43ac889919da254409c81370262033c5c8913505920b2c0b0847906ee006445e8487084603124a8d16b273a516244ccc650cd227423accca91132254409b8e310c8205b4080875919912546a2c956b1b66244674383c1203522665418ee68c833c5c6d98f2a88fb14f4a7a8f4a85eb0bd499c434987763a7217ac5dd05e90d0e0e3834306650bd661385df051a004c2d4830f0b9610041f8958f1f3a3d748f1834906ea0d341c3838906b2245c23e84231b7611ec3208edf183e121444c8ad705ea3e645f0464191be282c32091371c16244223ecae9089a3e3c4a88a8d165e15bc650905b293203f21a4d58f065a002409c847d084613d4242834888fb004c2188739083a11f2505d44914153e7679d8c27851a1774613933888fb11f41964f998ce622027c6d1f31f19301e60380bf01860ec27c8c13700113e3eadc90529f1b309c7f2850729093ae675c82d91d353e2e7be8fc5046a3a5a7c3c9f325cd3e160398f8380ae031228dc53d0a353dfe8f182f7019d2ba65428ae515d2588456c42a5856a0a927b3c29f13b13d960e784ee965f2cbc59384b3151d3d8e3168ee29ebb309ca3c48f7a246104447b810c9eb7392c16b8e829d5f3abc2774f599baa2f2a7aacf6d204a090c7434f5385ee37927a6c6d71e8f35243324f3da58a440c9d44f3b849e0ca49d44f1f849e0ca44194f13855a3c02788cbc7252a2f72613d1f31fca21ecae382a48587241c1614a6f989229bc613884b18e137ce103822707ee37cc8914f0d856a0aa2785cf7720a6090c7484ec5a2fe1c3c762494993ae494a161c87b054a06f416182b4910315bc307943512910d261bc83af141610dc88083b10a26015c1a442f985f20bec1a48881038d3c26a3c82272b2e01542104f078ade1a5277dcefb0665281605e8a049e0b00b41784ec3a52a2fac7618b8a9e0356cc1964eff8bd648fa77ec13d030f061c0be81c69df70df43034ef98a7219541024349838e0d246de4a1d955e2a8c50e884b15513b864ba85390a5e429a66fccdf04553b7e16384e1059222f420f94ce9dbb2c3485b8a2c9db7115c8c94ed9a212456a76bcbe3095a2f6a76acbdd153212cc2ef8be29407280c5894ec9a2060cb2762c12108ea1bec7524615840e2fe41fb84770df61852761c5eb23893af60ad84a282330fc408c4eaf8ae23282756cb13252a2c02752c7030e16231a601c5df0cc52fee0348f6483d31c0c385870f118d03c607882ca833307a40cc4bf389c614925dbc221176d2eae5d59602976f047c22c91948e2b08a41be86b30e292e0e28385110a2650744c54715840e0fdc114822711e20df400b80190e292a7e54f8ada95db263c1b14aa182f6467a54fd53b15c92966a3793b321320f0c8534a27955a02145384a1184a201624d6c6b509511d460c791a88473140c2db42238ea2088c129898f0471249e519941717c1088e49385d30446249c1ae8751135a2e0a4e5ce5d2329249e11181d70ea2249c1288059025e54fc0bd898f06260d8c1bc92d510fa23bc37d8a11267126b61298aec86370c6c5db831f0622300a493c14104464e2c0eb919f0c5e2014752492180ea274a275cbfb18890c6e5db8bf3062a30b218bc1750625088e11185d31d5d08f600b843484471d44129898f044608e62eb8eac844710ac3a8825300b211ec4c7842f002654fc11185cf0b863a8c4938e59063613ac4d642238ea2263ca9f825300b211ec75e842f26a221f44938223047a562418b8239010a12cca9d8a68862f2a7c191831715410c6e4938a27010a272a0cac1d30329) (q (ReplayFast.packedGroup 6 0x383419c836491770d6c1aa832d04fe144411582ef289217cc67b480d81ee10bc3664445836e203207bc80d016e02cc0e181bd036e00740ef842f01ee04ec216848704aa092c04b8fc70ab644442ed80e91c66318207bc42d101a034c194832b016e02cc0e181bd036e121c45d83fb080204dc00e80471b220a443f480f7088a119c26888ab06aa540245dc80d017210bc24380d306520cac09b80b7016a02cc00e88bb045e3f9428385110a26158c58f8913008e0a3c6c8829111ca1022489c3fd07da0e94148801113f209fa45dc80d017210bc24380d3065604dc05b80b3038606f40db801d049e419c7e388bb008e0a3c6c8829118c2102407b88e5888a500245dc42f1f8e0ff42a094fd052227cc13f8d2906aa2c2a406d3df00391e9e6ba8c628d9b4814adb42f580920e947f085092945073e589953b1601035695f9110812f25b412a401d803a10bc04b858313fe025c217842d084e073a00ec0d5003a0bd4193842f012e160c1ff8abf0f4e478a06ac01d02620bd421780970b060dd406a832701a60ffc20286cd0f4f2fe499c46cd86ea077ca2a888f2aa2117e4d583c92ae1073e5898b0d162e2a2c58a81cf08bd0bd604b832d003a04c409b807f07fe083406a842f0b0611ec2168427090e0bd46fc94490d6f3f9499c42f5861e0bd417b91e31d59025e04b824b040e0fdc00e80d329a6077c4e68944812f10b400e80d303be0ca421780972a5603c495b813706560c3c2d5c47b05eb033c78842198f9a3ea204bc2550262093c19582f5043200740ef820707ee01b40f9809700521adc1b042f5803a3cec1ff9338803b10b42d5842f05ea160ca2081df01ae04ec05c80b7003a528c288850908c64d9c99c401d83be121c2d5842f05ea160c06b80b513fe02e405b89010d9a18ec7a68abf13fe0074231942908d63444ae046cd87fa18ee7f08abe8b5710bc17a858303be035c05b85ab2946144405c84632672077c06b80b9016e16aca51851108c610bc17a8583016a02cc95891e30a321424332930d141207d4a1783fb074a1d0c0088451163e46a450189ee8b5710bc17a8583026e0c3c17a81df01ae02e405b80b5120211ec217863b0b563f842748c8f1e9a3abc3d389e90cbe0c9c1c48b910cfb228c99c465f9eb23ab22d5c63b05ea2afc99c85ab23c518ee0ef813705ea035c05c80b7120210bc1fe8fe10dce35244f48b4285eb077c06b80b7085e0bd4a5185110a1215ec12a81df01ae0bd405b94a30a2210bc284857b0652239412742f5885a19f40ef80d7016a510409d80f9090e08c405c80b7285e240423d842f018e0954125918b272a54ac95b855b127245cc888880f1fc23474197802b0cbe244c49e88bb07de2dd45488b6f16e62d0c31d94870d9a193c2c682f5101a3fb245dc40907a218ea33ec1df01ae02d405b80b9205e0cac194830f090e50bc480847b06d60d8445d86b3226a2c7c37d867d1e3e45cc818cfe11f5140be8c58f3a927b24f485448f591ea0cca6a4cd490cc52cae59586e4a05b4b54243401d803a296455a465f8cbe3fca7fed1bb15693fee28395a89fdf1af47f74ff396de54ec5ac4ff196fa15bc5bf4fefa5964d3a4cac67313293d36331842f0a86109c7a64eaf9d5e2f820cbcbe1032e2ad21a2c077068a23046de4feb83d211e26a4c6d91a924a8a7f4cf350792392a66dc53119b52b265648ab49fcf11f49ba80088123024404b89c09faf555465486c31131302e188831f1815398e4978bba91f7431ca2c8eb91cc60b641dc8e6e8f7b4dd46038f3a8cbf458c3de83bd0cbd1b9ea1186e711f5007697c801d0506232a52cd54b25f20b7c52c4a8597c22bc4a258a849b2310bca17894903ea07dc45d828f0521126e12781f3129101e6079807883d71c0c37c8d9080f301e424d81ea8cbb0de431488bd0cb91fe63fc8fd69fbb4b141284eaba1163aac1e190829f8b14ac7e24fdb932e3dec2948f789d3b3a4c1e090309cc73a7473147f99fb61fe41e08fdc9faf33e47f38fd71f493f9e71a82d91d3e0f0c8344fdf9ce2361232ec0770cb91ae69a7918704fa1ae425047f98ff23b2a7eecf9b216a0b648354fdb877e0f2c71a8e9d9d3a0b6475f4fd785b241ba0cbcb31167a065c5a347e9987a1fa463046c58ade1b127acc5750ae63d6271ace3507960efc7314fc58d1a194a7e0cac71586120c4af4fbfa4620ffc9294fbd86e6372a7dcc99f091d2d465a88ac294c3298453184ad14d1132e2658f6d0a5e40927dacfdf1ef1008692780209f67085c96d4f099c963c2474b4fb1978e21b45ee4cf58b8e231a664c68d199128de009802919ea029a3b0ca370ec13ebe8288fff05b23dd25f9d03f20ae122c82444dd89ba2fca58ccb4f16e62dd45a1814f16ad230e5168a8b162e2c644618b109f574a545a3448d8cfe1232564cab915922adc0a78ac69f532d6494a8b6e9d5f3abc56f4ec7a1020b6482f4e679d8e3a7c16c8e6698ab135426c84db18a933ee67d8ea29f4f0ff47d1c5d7051d3e761be822e9e973d2c5e44cfb90fe262a443c29d110d128e20083f1094533d64f680f696a71a7c67a415d8df22d4a012c02502b91126049931a82bf057c22449bb80aa33ea4cfc99f137523960db88e48543167c150449f80f2127a408c1f710212786009842f13c11eee31c87ba90ef07cc43b4c2f8d6a) (ReplayFast.packedGroup 6 0x22ee01b93a311752a1601b80311c6d0a8696e82a10665195629c82df0caa080a505d38525424c8a500c7352399230e4618abe894f11dc23986fb0e06129c26949f9800210c2494c20707ee30d420942f98a8a14f4004425984b224a2078c2f901e127ce12a80588cc314fc19989eb0cc127b689a934f25e5275e96d8fd490af404c7948ee520123fdc42b90188c9319242989124939b081c96d49a58d8a259a4b6c7d90741041631680db020923d633186d111e925264a487271e3925265928721164d230616382c9003e23024a2d4c7060e18e429248c9aa6e23220ffc53903fd244e80487771ed5244681487771ef924069ba8fdc91fb530c7a348fb8c362c3a065d0e3019509962178a2c83df00248108f750eee55b40f790211eea361c6d98faf04ca0bdc07494e9001a16b40c2810c8c07261409681330c0639b2475c18d008201c4145801d014d239619982fb09c1232e2158198917700dc867427b83ea270413d4679821604240fa802913da3ada13dc27d04f60ad424a4551851a1ed445d86d30db619e436f82570b52232c3028551084e108c0678b8917be29444948bdc91970a343da88bb03ea111444688cb0b3607d498694a3002e244421046798b3607d42fc88c711964c34a5180170cf21082465cc0721a522ee2128086915f0b6ca164885a0063a0c1218f6890670bc477647a19e2e3cd43b5c2431c951d4e7688e3704863bca2cfc59f16f91c4e2d68674877f1c4c1df83cb1d7d08ce71a82331cd51cfe36695508e2742d41e08eca8e1b15cc6454701a8f2282a34cc0e90ec116d68148e970792416a2cfd29516bd143e2f590b889530ccc17f883289372dc42b78b7288d31bcca3f4395872a1cfa222c6db0da633d21b6c909128e0cca17acab316c108ce1e08f9a842b3a741df8a0083bf11a445741d987aa08cc19940c79fd23caa05cc5310a52416a05ac54f0429026e2c7955e813301ac2d086e4803b007404d8901003a026c04c40b382f60db204ec2df0225026604c801d085e503405980b5013a419c4e9409d803a5034059942f2882077cacc8099085e04f431781d908f60c3ca3184f11f8e1004a7d94a32061026604e801d0132042c08480b926ce143c4a440b98172007404c810902161a644a440b9803a0264084810b018e0074a0689490172145c23140c785ea031c00e80990212042c4a481f303ee478c3fc88ea85eb007404c81090216126a063c01d013204240858137084e50344eb849b03e6536472c8a5911d502660ef958d003a077c04c919f299213c40ec409981320bd4098801d03be10bca06942f0172076427880c70f42133c1fd848709520d3c99c82ef08d61112254c32d06c64ce4340859e81330bd400e842f06a602641ac835f065a2c2c00e81df281a50bc05a80b903b213c43d0848719be5124340913719ee0bbc222d1690b690bd60ef9599003a5034a1780b5017207641fd902f267103de19c8f12813b026c00e40918a6a54946bb401d803a024404e8d8706ee1c4c380870f120226fc202842d134a284a06bc3f7040e093a069cffb228d0276048809d120102de3b58abe812302dc00e80d700b2077c0a180d329a6024206bc09d01a702dc00e9590816f00740ef84a9016e15041ff93672b1902de25481df01a60ffc222804501ee035c1ff80b705e903de25480d307fe109c222801d03be4d9c2839383008a13b468e8b4308c61fe2069c4a9003a03dc9ef80b3016e48c406988e481ef12a400e81df01ee06dc276917a81ef12a407b801d27be02cc05a80b92462034c022810d10220ff49b3938301d610b41fd83ed0a0e3b245f3846323c61fe458d870c8cef462c23e44a9885e03dc2c184a88c1b138c1da44a9803a0022222c1df003a563207bc0f707fe007407b81df01a6273409e9353023a1ef423e40f7888a077cacc801d29ae50bc7df939501ee4d9a222c427003a077c9299599016a40bc23e42b3a8b21d4c47d40f791fa093a063c6dd0eb1007600e809d0566031c07b8445085e160c4ff42b383be5662063c42d090e109c00e809d085e03dc2c1844503be50bc06b8901299202cc05a80c7205a05d48888b8d102214447fd804518c229642d48ed518c61832063c01d013a10b4222942f090e109c21780f70b06031c45d83fb07de1004489835b287a198c26886f90952119446592f9110a29641598676922702740ef80d7016a10b4243840107f62404213842f0b060c4caa5846b1e9e244c4558b0a917703dc00e809d03be035c05a8227085a1114a6480f9090e109c21788bb06b650f438b8663069a111c5788a03128a2a2c5198953211a3f2c83a814b05da2baa4a2c58318c62b5c8458fc905da41ca472c3fd26ce142446848bb813a077c06b80b3085a109c21785831176239449cca031f1d244e0ef80d7016a02cc480842f0b060a447a483131146552a472c5df1aae102245dd4c907fa4d9c14885070a1209fc189846306aa280c755480d86b6198a222c44501ee00740ef842f013a109cacc942f085a035c4808487016602d471e82911176198a308c0692195111600e842f1c7a11122cfd5d111de16d2222c01d013a077c06b80b5016610b42438901084e04c42228611085e03dc2c18137061e0a447a4880d11761d640e491e311ca0c9c468834d088e167c70683330cd62a12472c47b1b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c56f408b8c320204a999491024257f492b8bd126a21cd48e6898f03c20dd40648351069a0db4331808b25ce11e409b9135124613448f18ffd14061e8a045c0c906a2078492b8619010254cc9a885f7069a198c1ba81210e6a47341b695fd17a217e44c7808b026e0bbc54394e923c63f840678ab481171864040953303c24d442fc808a81931864040953302421cd48e681e10f8e5244afe85f90bea17dc9a8898f088e022c23d813701922c7c08a9339237618dc4fa41158c320204afe92572a662f4439a91cd131e0c3c217860917c204541b48281100a23a437f83910aea2ee4a578b8a822b186404095fd24ae54cc2fa85f70e6a47341ad8197022a36a420183fb136d045631b89f52671032630c80812a6617e44698619010254cc2fc8f4f002e00641ba81e10bee0bbc0b380c9022a198c2a483692a6617d439a91cd11a1045630c80812a6617dcafe925717a20d6c5438111a3c618ea064c619010254cc2fb95fd24ae2f44ada8735239a10bc00986450cc645b48f1835b09422a1c6938abe81174b9c9a991231e9d020621582b306b20d3414089c302c22f8492b860901022b9424188e8810310bcafe9257131e0c3c0b08be105660d642128805069a0a044e185690c120e445f6895d177225645e98a9b17821c6435289990296072c05684db0ce60dc4030808b10c221643e48765035245543df8831079e032408a811117ae0cdc2f68039010206921c8c3cd1232120ca4c8391177a2ecc54a893f0be1201650c8a4b144a265452a46ff80c223a2159d2570c32263c60f82b3138649c40f083750c361bfc40283690b7e05fc4d59571078e269c45b8559026237aa402cc1f085e1bfc20192570c320acc4e191d323b605841a793fd084a462c7eb8be28dff186c4c786191386495c8e991db183e49c40b08be10e6a57f40f08375085e3f8486a89850b7e0d041a7833313462014054842b17c6224c5ee8195153111d63f0915f0f1e3da480293c51dc50ace2a084750b021bfc1a082b2983f05845f095fd167a10bc51c9257183e2ad24e1c16117c2495cafe842f06b6270c55a8a39167a307e48c842b168d270e4c7835b06a2186492b81e124e211d41a8835d06ea10bc30d85bf1fc221969fe84252316269a2dfc27904fa16fc2c24475a4e215042c091b50dfe4a6c4e182b387fe3f820b0c61b02c20d44afe886525d6263c1ba835b026e0d7492b927108ea4a6c159937d14662f967d788d780a6180e1e389d0841308241588fb688eb180c71d42b3a4ae474c30d816106a257f443292eb085e263c1ba835b1b2204b409b835d0ad21864187873503c21c542478fe1152211d433589a32c2e0acc2148ea885672f94159447586b60dd419988ab08ea1b4460f8b771f5d21960b092570e6a0dd416281610e6a0d44afe83750c361384067416186ea1cd430d88072bfa495c0b085410b021bfc5c880cf272a0582159cac328962b1a0b0c1e124ae18641ba87350c36201c0b0898f026e04b4afe88651f56141c21582b306b202cc0c7818d0216042446b84091f5e252c6938a1285671cd4212837510ca201c891918b05663eba7d5d27106ea1cd430d8807085e004c3bf842b03323eba0b0c3750e6a186c92b95fd131e07842178fab09c22e443b080f107aa0ce40b0801911b23efe21280c49f570dd439a861b100e033a519c04521c9186630f8fab1f7e18641ba87350c3e174c48b925707fa28cc2da4fbfa4ae2b7a7d5d5fd24ae478c5fc8fa987fa4ce23fcd3170ff13e6e80a80fb18c53d669c792870d66103c2ed4f4d8cbe40526bdc5df06c11ed66bd82548ac3166c14687b51cd911ce23a84730ac20eca7a0d3630105304e60982909e7b0a243bb417780d235dc0bb858d051222ec25880909e3f0a4c79e4f1d85a2401a789c32905913c164598fb50d1a276a77dd02302263dda76ac1b7035e064a764d62f20863bc482b8e911e0a3dda73ed11110fe4b526accb3f0f9a3eaa67ac6011cfa15ea4dec02909ca26f47a084a6996f1ca49254bcd8bfe33d20ddc07f07fe32dc6b880d712fe348c6cf81bb1ad1035e06b8d59179a35aa6acc0d706f20dd41894bcd86f21e541fb82070e1e0dd478040d78e1e356409b8d8701ae4df4a8c917f11951a9e7bb8ef10512415215cc6a705724b0a18ccbe1177a0c645e64ebf843e3a8a6d2c03d1b493ade29e95c10af53acea7f853f0c6e271a150cb4114722cf45a495bd168901ce03982a09d6300740098e5c9d5f01a49c349dd803a004c4ee4a37814228da63dc50926cd29de5d48c7b18fe242c53b488f836a06e44474e999d620b6474c49878a6e196a078c3d501e11d3637d82fb0ec10f76392832328e90236890878d0eb61e143f180370b1a01a41ee9221011a12243a6461d8c3a261a756c54729653aae7fd83b29c73092471c4e9d8b0646d41114e83806e0b7c12086550a064882735c53900620b7c11f82029c7b1b7ca824e07826a00747034df9a1fe04026f5c1891d6634c26c8c18d026604b46f54d57865a33dc6a4d137289134a62d68f8099eb1abc9304cdf8e4a1a5a61ad59721d61892405c5110a124ad44054b7d9b5a2df25f3c20707ee1b4495a8efa912b168c44a4b7d930a064a5bac0cf23e62c9e5a18a5117122f6c5ef8933177d077e0ef81c695d7108ca004ad7ab3a0e82559c17519ed) (ReplayFast.packedGroup 6 0x992431c0d7181107d606b81f48353035c0d441c981ae07221ccc0d70731216606b89049063035c6de482f81ae3952416c0d71179062e06b818a83d7035c0f5480781ae34c2077c0d701dd201606b888c8fbf035c46347c981ae22aa3e3c0d712751eee06b88f88edf035c48b476b81ae220a3a6c0d712691cfe06b88a28e6f035c466471981ae23c233ec0d710d516b606b85ac8ceb035c43b451d81ae1472177c0d705dd139606b84e489c7035c27144e181ae138226fc0d709bd134e06b84d281a3035c068449181ae1242247c0d7091d117606b845c88b7035c22d406d81ae01b222bc0d708ad10f606b843c886f035c21b441381ae104a208c0d70821103e06b840e87ab035c1ea439781ae0e5a1b7c0d706dd039606b80e48667035c19941c781ae071a0efc0d703bd185606b872d0d62103a2ffcaab265e326463a42a185420e2a26eca4f186e294a234cadf17be2a645288bcf0e42072c2be444597c22d245a08c371689057e00f92b50cca057c1f542a18856518c1ad835108461324215842d08d219d41508da90bb2111406b84350e0a1c2c00987370bfe137499c45ffa99e3e3499c444581ae1cdc211867505421c1400b867c8543035c33a846906b60d4421184c9000210b439b82a111ca1174369801f1cf21852150c0d70cea108c21680130542176422280d70e6e1b4c21b93388543132423491a90e6e1b941ad835103ce16bc23d8423085610b4242923b064e04dc15085ff137e1cfa33ac46903ce16bc211842d099210ac39b83fd07fe04dc3728da9235217fe06b835b06a211ec0f38737090a48ec193813109c20a840cb858525b90a8615086e71c1911a61ad835103ce16bc23d8423085a10ac39b86df026e17fc1ff8547074a4ad4984800f04fa3f84242923b064e11a22ffc5ff03ce16bc1ad8351084610ac21692b504f21d322ffc0d70e6e1b442ff83330e320aa415380bf065619d238cc0d70e6e17fc21e86df06b60d442649187113a10222ffc6df06b60d440f38423085a16bc264842b0e3217fc3a68dad11691d361958737090a04dc36f835b06a211ec19393890e7e11a615086e708d11c6606b873711f91c4e06b870f08f2071ca9a83b28e1f06f4a90469b81ae161413f465797be2f6461b8bce8ba341447ba8faf05c619a4798453b801e323205dc0bb16a511a606b8ccb019e1b444ad43f7aa8a15bc23443dd81ae075c417437b81521742129c0d7081e0df412942278c52089a1bcc3ff05210dde040832c86eb1a3479c4261905a1e1211bc0d71cd908362ba83dc838300dc29a8a0a837714d42979058837325cc3c5884105ba1a3c361865683631a3c79c419da6ce142c9bb40d78376035c1068d6b033a367c6f081b907ed035e06b937f0ad2035c6798d23041a06746cf8de11ad20b5c0d8837b06ea11ec95e84cd0d36003c4cf88630faa2a2433192b5167e1b7c60941bb81ae33cc691819d1b3e37846b482d717c106e6103870f06ea093c780419d9a46035c67982e30a7225fc3cf81b91b064e5c0ce8d6881af035c6cf8d230376267c11b8d9519a608346b582611ad20b6431681371b0e1a340e0420d841a365492e8237a72a06c2106c37706f208dc6b49389046e35a4130820d19e508de0d8925d2706367c3478e4c841b342c6cf41b1836208344cf8d231ae20fdc11b8776841b01fc38c41bf803a10c20d8c1b1041a01fc67981bf1ae20ddc1ba93971bc2360c6cf80dd0a6e442c3ee88410a7636949b595728a770b8c69141bf9ae235a4691899f296906c66b881bf03620dec0dd8cd30072348c4cf897f0a76433c3c6875b0e9a36642b08d55212e236c0e58d9506f606c40df874d1b3215846aa81bb19a635c4691853b12fe00e44cf90cf0f1a1d6c46d81690c3e09846b4837706ea0d84389828f12251d366b88d2312fe06ec669899f0a7600e4867878d0fbe0e3a399c01d14b51c660dd820c8e270fdc17682d106f20dec1ba8b85176a23245dd41278ab6049a384c46527951bfe16a93648ccf18e433340ffa82203fa367c6230c36201a322c02f01b518ee31691d88c33102421294008c2b026420445f78e4222fa2f8ce4b0be215043d045f18f4208c48da91528a8b3c5c3b585f107f63ccc2a28f371e2e05dc1ff8ece8be30fb479741c385ba08fc9b840db81b618b49f941b98f1a00ec171876e834b06e40d241778a6a05da039c1c300e517b60db888e8b2f06ec70345178376364224cc70f0e25022e397808a879f1c2c3a643cd80aa221a0aec70902b9089e116851303e6141c4f28226876f010405381830376165a1c8c1d5003a286a0fac1f50e650dc629f87ba86db08c479142c583e61852159c4991209099636c82c48353151c72041a58356351a0cbcd111fc1058628b8b82822b150c367408b8d62548a040c42b0116121c04040c995e211fc5778b21029e2bea040c0810c3254cc2fb85f903c2032409e83b701d70854ab340c9811657f492b86190102263c0f0812d2a662f442fc85e30e6a47341ba91e301920d343e3829108560ffca7994308193478c1329351239a10bc1b689931fc22b1c55b8abd295a2b02045d5fd24ae1864040953317a24d4439a91cd01160d641ae834f29ba0324ae6917f01d633147f091e31591032630c80812a66022c1a7835d2bfa495c5e885f9131e04dc331844723c6)) (q (ReplayFast.packedGroup 6 0x349426d82890fe238141e18cb291eb01a426d84d726de0f6241ac0871b3513961e38cc280f3119420a83b118aa01e427b84e4892f0a2439d43d788ae22348cd8467092e0cca043c3fd010e35ca122cddf078632b2043c0871b4214dc3f5840519a9021e1eb83fd07e209142028da119c2373468380870802380a043c087040337a41de8cb2810f23e469b89770fb21ffca478dfb0fc21e3c360883505f237fc1e28e050c3e15642bf8087046208046af4835a6ee1194289883519fd0f5e1fe83f1048a10146d084d709aa0f5c47e8da1080a09141f883fd11ea14ac1eb87eb12090f6626b84d5277d0f5e26d84d719ba338488587d90f561f8c1ef83d907ae333c032858704fa0cbc19c88af19b123d648b8cdd19c233a429e861f0802442c67387d90fba1f8c40b83df11ea333c3608086922f135c26a891711fb3734200910b1c0623f43ee4917920a14dc3f5490589ae135420093e529be376a47ec16d297d23ee26b84d5196653dc65e48f989ae1354acf89768fd74f943f593e6848b09146d048f78f1e206a122c2811a4a0ff47d38d731aba35b2120c241192e09146a14241848208fc66048f589ae135425a48f18dee3c420d9c6c3036523a667a93f081a7034c331477585ba1dd2472d20f2b7d22d634d82908eeb00ec68c469583a2572a0bec01d00260ad4134817c88e74094665956082fb27040e340578242007400981d72b7e22d4084810b02fa015c502886308e6144c8cd441183c616ba19acba708222e8c19a8081172e120c4724335974e2e8c2418334841b07441064411882249342088ba70d2a2b3c0408ba50e422e6c00e8a49174a15f400081cb1525104634a8ba708561042377c4e5231510465cd801d174a104461b830f22fa2e8234acba70d2a120c2118ba28d2b2e9c4748ba3084a0cd65d288f1174e2e8c19a8b3906b60d341ac8b8917522e543ba8a92866b15bc00e8a490e464cfc4128849103e1efc0e98dd9212a1a541fb8ba90dde0d441ae8b89172a2a4c16a833491e32e5c472c8e5252923a64748429174923a600e8a4911d22e5c9268acf00c218242c18ba70ade3a4a474c01d14922e9c4d288e5863e2e222f4c5e9248122f62678da8912b16b439b47c797be51c463e46ad8c9e4242069c0d30e5a21aa32bc6d1066513ee3e384a98db222fa222c339119910b629a921f219d0cc610f821d0d5a12a2048c65707fe108c215842d01221cbc19888bc885b10ac32b809109920a84397842d03c6108c1ff83fd09f64e0c24295190cca4ad421e8639002611144c5825513fe0c4c3c18abe888b04c44a38fe1088a126c66546ab9eea413c777904b02ee40da354c24b00b1195e04884c90e5e078c215842307fa13ec9b383a50dca36a424280110d661174067865717c11a7e2348be08be30b5c803433582960cd22a2ce85202a0f0c8054411972e2e945cd81e514910e8e54881cd039628fa1bcc58525b9086e082888481df2c5476e8b0081231764264872f0a8e1b941bc81a308460a84359800106c210ac6d4806b0746142c284842d0d82024413f801f1a72134c08680cf0a89024610d854106f203bc14e91e309921cbc0d784fb07460ad40de81b70bb2151c37281a305421acc0008361085636a48d4806b090a2254047869f012233944f4421b89921cbc07781af09f60de414e8541085617642a391a9074600041508d1d026e21f44b783131f3503be1d1800101de078c20840ef899217642a38da905561cbc37280ef019e35d417b8b9081df1cbc28585d90a8e01ac26491a91b521b941bc81a3043603bc15582a10d660004211842b085a1b043548cbf0a8b151c2a085270be21aac2a28f348d57168c9bc8ec88be338c42f887530ad63c2c442816d02091a7e2ec84c90e5e151c372837903460a8435980010d3e0d82354c5d909921cbc2a386e506f2068c15086b300020d842a0825513fe1a7e0488ada86f30a842ec84c90a8e1cbc37286b300020de41b045a394a22f7c5e39311179d13765868b1516024c44516421b8bb213243978547235201ac60384850846086a077c5a301de13dca4943318bbe0a442a3872f0da244c4199829f08560d6ca8c91e3049e2c04048c4c908560d6c21685df052209ac1aa835f0d3e239457c84dd01221aac517409189921cbc54581d10e522bcc3e587bf04ae1b040a5921d06621a8435482af0dca151c8988ffb06660a7c780894506263dac80b80911dc9239657f84c90bbe137459186ab8116151c1088ffb07da1f0a26ecb150bbe0a4412b92390f7e1f2c355835f11ca137490e8a8e91cb54344b381cd142d137618f84c90e5e078c21184fb090a137485b8adc8b7f3c8401e8f9281af035c2df46cf81ae1b3a470c0d71379236e06b8dea8b0b035c2c2489581ae2252469c0d711e9129e06b84a68c3b035c30e466181ae1982468c0d71a51233606b88e48c1b035c30640f181ae03c2463c0d71b4512a606b84a88cf3035c33c48bf81ae23ea45ec0d71e8d02ce06b80b2868b035c1a244ed81ae13b207bc0d701ed076606b81d8916b035c77e409781ae025a455c0d71519228e06b8b8c913b035c7de489381ae2382447c0d715d1223606b8eda830f035c0c3488781ae23da441c0d71dbd0ace06b82b290ef035c6e5446181ae11823bfc0d70efd168e06b85a290d7035c587426581ae) (q (ReplayFast.packedGroup 6 0x912001c1a70006374c1de8cb8800700141ff80030072013467e4039800603749d588010e8223f46a78245007a14fc01c8dc3195a378c6dc8d2f0a6a070a0cdc403000901360cd80031bae10cc1d3800508060774043880910021e3c3a084db09b204dc6568db91a5e013411f82d100620eb427e820283bb0014020803d09ae136426a8da70f2a507c68e8cf7269e0004641419b8006066a0d3c3ff0009066e00283ff078232b2001c3b90005045e29f93088007000c3ec87e10e7a1ffc3c783bd2756066a001c4d709b2045c21d8439000614041d04117901220043c78741077a045c0cdccbb11fa0ef464d8c9103360eec660419b807a14fc01c91b5026e4c246618c970462329c651803f05a2556a08bc8010e8223f41de88090f1e00f41dd8cc1193614fc01c91b51b86330c1188ca70a66333464b4039880a001608b83ef0336069c00280391a1a0f1c6484039866e00146dd819b034e335437a84db084610ac01c81dd1552306c1ef8c4c80730cdc2158423007200146dd8117034e335437a84db09ae2bac60e8c5b07b20f7e0b6920b078a38821ecc1a719aa0e3c3ee881709ae135425b8caf1ac100e60028117034e0fc42728e24800b045c66a81a709ae13546c78005007205b425b8813102e1ffc3ee93ab071e0fc408b8df700f2386a01cc33709ea045c0cd81a7007a340420a94d919220f24689853f0ab2573c2bd858108d6186c3304005834e066c1ec8cd5034e00e426d84d709b213540b684b71026206c40b873d0ee21f749f384fd000a0eb21ecc3bd1921045e1ef819b19aa069c01e84d709aa0f647018d0702da12dc40b87dd022e0e3c70284a11c110f661ef819b19aa069c01c803d27ca1fbc40b8803092e0f64250c61f0dbe146a1ecc1a719aa1fac296819b1c560f6468943df866e12f419b84db09ae108c624433789ae135463783370986198c01e4337866e109448c439f8a861b5c2e384e30a490cde00e81a7073e00f421883e108120cdc0f583df09410cde21881a7073e0f8420485df007a4bfc79f86350941066e01e8663007a066c3ae84c1034e0e7c26183df0811068633e810b1409066e260875d034e0e7c01e819b27621284204863525fd066e3ae84c124aa175426a84c5155a1d7426184ab0baa03e466a803d0c8e1bc426d81a103361bac26a81710ee61de43df88710d92317c60c8427066e29fc12b80851e362e023aed5430bab00f426d84d709b2078c21185d518a612142d786628bab00f40f1875d0c6e464c24285d50cc51d762608423097a12843ae8703090a45fa260c935084613023aec4db09b2311a260c93507de00f426d84d909823aac98f8c468983000489144b9807a150c29f8e2f0792330a220d41f1a3a0d5c33143df8c6e45ba0d3ccd51ae60f7c1f683fd034e110224bc4b91a2d069e01e9383092e341c68b81a719dd125e1fd88fb0972125c69f88f51a6d12e671688f51c11125e26b84d5034e125c701878d02da206425b44419c0a38bc0d38d4287bf35cc1f68d7319aa35fc01e83fb27060ff46cd803d09b6135c26a8d8d034e1fbc6778d3f102e05b425c86c10a3908062078580834f136c6c687e3106e1fcc3c7875d0dea066c0d386eb0a6a0a246bb876d254a447a0eec4c102b607740c940878c62038c220403d807a080404383df19d636841fd83ed19ce4c1467043df87fe00f63f888f710aa00cc41a801d007a245c6d08537010e0fcc1d087e10f1e39ac1ef8e2d1006380a1efcda10a6e0e843ec87e3010e20547048dc107be35941458516807b1fc447b8855006620d40438da1120a24fc1e383bd0ffe24eca4783f31076442c01e8e1b0fc214543c78d531a8a08d43cf493f91ee21540198da10a6e25b249dc0871b4237c440a8df6922f021c6d08d3f102a3512482c0871b42343c40a8d1691ef1fc4100808711ee368242ac7f10402021c6d0885511ef33746f18ddb260a0fcc6e6485591ee1fc404389051c5a34fc01f880310a924160438cc31b42205401f8c9691ef1fc41008835007e331a42ac3f31c05205629b88149077368429b83a10fba205c401945b1c26380c6f880791c4120d66d085370402021c6758ce7102b2b5ca2d403d810e38946868dff007a200ea0a94568fe308042018cd48403368441a85310fe200e48f683a10fd61f7440b945b040237ec1f78e1284031fc46d088350a621fac26c84d510060fbc40a8dff09e2319c2328200902b14c43f583c71965200e01c853107421f7440b945b0fc21e3c3ec90e91a7e448416c8db1226e17cc1978d051ac11fc641a8da1122e24141f683fb0fe203e440a47f19b4220d448b890507f60fb4701945b1032215440b883b0d86200c68393950fe2381469b8dff051226a47e248159a6e380c683945b11ee4f12401c905122e20d46d0893b1bf6523c401881528b60fec701493b87da241648b8dcd106a021c6d084db120a376c361945b102e20ec6a58d5b126a2bac04583e118a124d6aa183e11233136c26a8c4a920b241448bcda1106a35cc1fd84db1b1a1fbc40b9494920b0fbc6e648fd89b61364a3548f98d1e3a0a3f8c8351b421b0c255853100fe136c47c89050fe233bc1f688fc8fe3136c1f693670a164ddc69987f11bd124160438dc700f2102247cc6c30a6235cc1f684db11f233bc47ecd070fe30a243f848f9a72a) (ReplayFast.packedGroup 6 0x102403a80990e5a10c2078c107010d019e08583dc806f019c01b80f1020f007400980010212042c50293f081e3019c043835f00ce075c08580d100b102fe1ce81c8810f061405940798d260022039c01d0026246a01bc35f00ce063401b8357030a01cc7f080b30212042c09682b51f7101ce033818f2352061401b835f003a004c1ae8001157e2dbc5ac930b0f9645543df810701660424085812d056a281419a8b65189e081c1868f60806f019c0c6835f06ba1b040b4835700e62eac7b59019202e3b9401b853903823f448c3900d1d5e43c2039c067031e46a40bd818506ae06341af801d00260d747f087830626047c314949f017e1162033c06700e61cb42c1407380f2133c1af80870dca03c4039801d0026272a078d0771fc2075c1bc407980ce1b6c369840f233a019c369861c80e70d7400e801306ae019c03981d706be021c000832d24e2047c0788541030601e47f088072ba2269a0c1c01d06be0d5c043806703ae0d740098073065a49c42c191d3023e060c780929b235208dc48e418385ee20c4166929b003e00647df40f1823e474c9388013236a25542c082ad196a44dc2ac8011003e2c7c52140738db61b4c29e861724e223348da8bfa80cf021c03386db00e6554439687a706ba021c033872d0db601ccaa88001061e239423d865e80e701cc0bf818906ba0d7c1ab80670df61b74396801d0002461c9bd8dad098e4334288851901e220c4087c0c3086103c606780f1061e494418940f180e20624087829d045a03c4403801100860bf4095845313cd043e5f091e31e02253423d8d8481e30a7433a407380ce1b6c043835f0df61bf436e872d032e4fa40eb8193036e0d146ce406780ce01cc1ab835f03ae047c1bc8585086a069a033c19b01e201cc0438fb5010e323c4ed82eb06ae38c408780cf020a0b8c6fe91371da23d7c72d81ed0a9e3dcc033804b072a4bf2087c35706ba0004360816915b62b9456c930b0f961efc087863b0305066e078807305d6021c1ab835f02d2478c082819b259a276c6478e310c7627fc17b8884833701cc8f1819b05fe27fa0e1c3570b0a0a7421a818b0dc9066e1af8357010e01cc07891e3033604143608169100a3f6c86a8c6d1c62086a0cdc30108ba0ccc0cb801f256503c6039808706ae0d7c00e835d000206240c8817f01e2066c2d69581054618a20cdc01d00e6004c0cd891b1009066e000801d010e0644039835f06ba0d5c0c480f10c4a1b9408281a318c655420c1d0071e4e3da429c879f1a3e1e2c15c8748821f0d5c56c82af226e44ec86d8ae2820b033c17b8d7481e301fc8f181051b521b9431286a10d62068c153810f019e35d43fd82af01e202a40c18a2b15ee2c1c58189331599060e0c18b23164a2bfc90a8ad483074f743e587bf03064d745144183a62a44ec568410f95b62b645739315159504168f1807f002616a40828adb15ca289456c810f03aa225c4498acb24d22b9a082c7fb080e2c4c580844d252901ce00e835d000201cc38281830b52041403f818902fe22548f1810f065a35d2087c5e315b62b94512930b0fa61f443b288492682043c56e85f915cd04161af81830dc601cc382808706ae1b040b4819b0e6e4b34718801913b63ed464782c70a56033c08296188337021c1ab835f06ba00048f181d70326056ca749455041d060e45e8073810e0d5c1af801d00260d7400084e10306066c0e186d50d621abc0f491e300e60a9c107c0cf15b62b9456c8ae3242a2b2a039c703121201cc15541e9810e0d5c1af81e91fc2075c5be41e986be0d5c00e8001031205fc6d6871903bb47cc21841c3800200741af8357010e0d7400984e10306066c0d3c4cf0dc9066e27085a90da62014067819b23c6225c5728a2515ce2b6412c8aca833728542b1822d047a23620c1c625100a17042e680cf03d20c4c19689ff1fbd021e1af800116de0d741af8b5906be021c98587cb0f7e033c083c35716ae0abc89b913b21b62db2043c35f06ba00045f08bab168e510c59f40798b0a09f202dcfb50d1e2754aa0404d941a067c107403d8a7e10f4292400582fe236a001c1c31b12066c0018183007a14fc2ac857b00f2000c21780130306156401e853f000a136c26b84d507e610ac21287c318b1000e001800500b60134001805b066e37d202dc107010e016c26d819b034e07747158dbf1c2e09041228e05082a57641288b0c848b0914019803d10d2200c6da84b92611077619b8086834f021c12283c91a85041e043824503860f2403c8e22810f016c122803d09b207740d38ddf1a5e36e412180871ba611943848515089e09446a783051b4e0bb45774087834e377c1228d2f048614bc02d8db901e633f408380e91b4e0b4404393ad1a11041e0d38cfd198a0012079c2dd020d016e12e805a80f3066c01e863708ca1c2403c844b003203cc90491d10769097612281c304ba0f24711425d807a136c26c8137066e344c12e8e1708ca1c2462380f3075b1074248425d9a864eac3f287dd04b90cde1e48245807a135c26a8245192e066c65e825d0fba205c25a86c10cc50916002803d1d5a32b20eec1c3000a0ffc6eb41c3993e0f1c02d4183800635e20bcc1e126a5016e0d38d72809b0ffc6e3403980b6006402081790306218a001c03d000618dc95b803907760ef46604039834e)))) (q (q (ReplayFast.packedGroup 6 0x408788cd06021fb472c847b039d06a605e835f000e4ad41ab8dac83370d5c05e81d70312001c1ae8001035218dc0e0819b065a4adc08f86d90da205fc0e1868105fe478c58d81ce838702fc78041c1800e0d7c95a8dac833704440cd818906be0d740e083131aa2243c5a141c18222075cae441a986be0d741ab80bd0222075c0cd818921b606a40e095c9062507068078d5103222d0c5ed9013121e122c8c3900c83530d7405e807f03ae066c0c48007003a0004196811f100e02a40db81a909321bec385886b0c4a478c5168b0112924d6a0d4c1b71ff63c0445182a3021d02f608881d7033606241af80070c8e0d7400080bd035212540e3815b02aa560c0e093ff021e251c7f08bab03862d5c5b68b5916de43243e587bf25da2d3c1868b7316b655945b541c386be066c0eb8007022202f40e0810f128e3f845a141c1800e1b8408880bd03ae06a424a819b06be07047f092b516f9070600381d70c66044405e81a9092a20c40c4835f0df6066c385886b0c4a2d0c3738cca835306dc370819282230d7c0c481a7021604240eb8007031a1104088835701f2066c0c4835f000e191c00e801306ba000436c86d1021e05ec05f85e3128e071c152830d1fc228145d581a903822cfc59b8b5504122d2a0e0c1c1148a2d4470a8b3a838343243e59155038228e45988b4117ae2cf20e0d0c90f9e1ecc17382e903820ac459a8c851479070686487cb22aa1cac5a68a3b166622a411a886683532eac55a8ac315762adc55c90c90f623772088c10b000e06341ab835f0312069c08481d703361bec381870b10d605ec0e382b50392123c08841a7825a04bc02c419b8dbe001a0c4c0070dbe00da0c1d0051ef60b5c79b4003800643b2092c00326bd043e36c865681e306347f040ed831a4caa05ec6e120ed025e1ab82cd01da107c403403781e202f43858007012e00dc0bf86d10db2075c00e8013021e093c72e839c821f0ca42af824e81e302f400394ff0c3602f600386d910d6075c01b817f000e0d7c04b86d9087a1b4419980bd038e01b41ab83292712063400e80f12462093c23385ad146d03c600386d90652234a05ec3290242268c3418563049d02ce089893705ba3cda04ccf7b126e3db201dc03b13363db201dc03f00763caa04bc037031a075c9328183006d023e09b8254806f133c0eb835f000e00dc1ab92b5011e2df47f0408f899e00dc1af854d08f60d740008ff2806f075c003801d002604240858037065204dc95a8ffb016605ec15a808f0826005c127853f26fa3b149c18fe6811f023c0038037256a3fec085810903ae02cc15a801d0026281430386fd13a6015445f824e811f00dc00381370db221ac0d480088087075c2c2827a806f001c36c80370e1621ac12a403782f6001c36886d9021611040eb801d002649441998255012e14fc2fd952b139d001e1af84cf011e001c01b8405032d00de00391a906ae026401b913724a100de8d48037000e023c00e8043002636a40c48d7506ae436c5934099803a010c00980371b5246a40c48357000e02646f282c92a56093204cc08f000e0074021835d002600dc6d491a903120004360816901320ffc0cb40999aea2f84a83809914b61f3465281d3090654eca4c8bcb252e2e1a04cd00920323ca40928ff6811f0264047818502f600dc0038da92352010c0788097049609542ad810f017a11242c283e5084204ac1da410f806e001c021808f235203c400e801313a5041e40889c4811f001c01b8255011e1d32078c18502f6389c04b4099803a27e4047c037003a004c396808f29964faa047c61f16c5010e0038037099e0d5c1af80430bf6023c0cb810902163c348c3819b0c3e0952047c35f020e010e00e800103ba00740098037000e133c1ab80f103ae00048c384c703362df40cb851904ea05fc0218451011e00443f6408f83ae043c0ef4043803a00dc00384cf06ae03c48c3819b032e075c5be8275011e25f4021835d0131010e00980431cfd066e0c68409272a09520cbc1d7233e064a078c007006e1b4c36d825504a6176a04cc31b13cd023e0eb84cf000e00dc00e8013023e4b1c047867b0cfe16148d483570b9210d2003c19701e20d7c0038099006e0d7400084cf1b52075c1878193036e5154154821701ee16ac2a6419781e20d5c1af8007013200dc1ae80010652133c0eb90770a9a064c247847b29d23f840678d5881e303c41ab8007013200741ae80010dc61b6c36981970cd61c2c46680cf17c2066c2a685a9061e11ec4408ec31796074452b419b832e1c2c04c80070dc641dc36986db06ae0d7c44b81d70326070c690419781e200741ae835f100a026400386e320ee0d5c00084310bb20fc42a8841b24ee2dd43218479163e06644598ff281e3174c0788037003a004ca6581898f922d8c48f400786ae06240c18405032246a4083801d000210c489b8191037a030c20e84191ea611e458f8199000d06260838099003a00040c1835706be0fcc21884c701864dec5ba4183803a004c72e8806820f174c01b801d0026041c0c88b62820f1cb4857862481e3133c8d44099826e03c40bd818506ae0d7c3a8818d006e0d7400083290212042c09680b3056a123c04c8fe1272a093c79d841325ce144c5bb85d11ab1026607881850212042c059801d00262814267818d0002) (ReplayFast.packedGroup 6 0x27ac0fa830f0446061c7f2861b080612a43ef8cf10ff6161c04c819b016631ca0fac23d085e004c4f5872d24ae121c25585790c3e08c4304861b08060fbc25483330fbe11ac498858703ea11ec09b816b888a033c0b5423d847a08c4304824507f60ffc1f682531cd2390c3838ec084a7187c35382310c1240e42c687671eed0946745858d1c6e1edc72d424587f6187c82a823d895615e42bb842f002609142bc83a500220034266861f085e004c255823d0c8e2d8c9ca857707da10ac21287c3231617fc58f8197079e033c76b423d84a24e542bc84cd074a003400881cf095615e430f8577046210bc009860921aa3df4311861b085610941208487231604847f585870ece08f2128c5792966187c74a8609039e38dc9ca861f0462387474b89b904a220fca8b8e4884a3182471b816d0c3e38749ca8e31137220f43ad87c1273e0b8c1f68e64848b0e9400886230c360906159885909a61d0c233874e847b3cdc823802f1e6e41747bd879f0f1a45c43c287ff05c60bc417284b1220d08b61ea8d38843b35d480481131ed5086e72783b91ca1061e30d818683eb222449587b71f11061e0ef8025084a3f9492b812f272a15e46e1861f0aee08c421780130c12188c27883d7090e0fbc58f8feb156624c41e6876b030e07d4140889083eb161c0fa821b2aad07d61359123045d00962128fe5004a077c92b93950af2370c30f85770462188c30d842b081210bc0098609090e11840fa852505223f842c383e71226035410dd44f0335073e30d81ce82570a443d78aa10b0a059a012c5791b86077c09a842b090e04ac217821b014a04bc03680410c3e15dc00986230c36100c1f984251fca118429280250ed60394447849d0f8609bc2d34025802606dc02a83cd0e86309c4088931004a466c389421b825e04d403680130b2e0edc02a89d2841f2684aaa8ca9113236cc361901f04263a1a104c3e70f8504ae020821d02564444036881083ef440c2f9911083db30bc9ec41e9850203b496888b683bf4e540eed5f908f9073e311886a838714dc1d041c180d222ec9cf84ff1b8906a612b85a9050a19420cdd5551956268209fd11303f5048e00f82bf04fd044617d8301049502de04b86e10db21b7c31c81f7016e0b2c4f6801f0cca202c2a3801d017a10248f084170042234a05bc0970222043c17d8301261214fc50886390dc202dc98485470a7e149c088810f06060bec04b86d90dbe1b441408355283e0b3406c80190c1a007405e813f03c60664808889b1e062cb47a8816d0ee9044636f801d024602f405b80970c724284370844f21f20444166801f082e1022088c35506720cbc6b194b70f3902de340810f012e440c31c86650a8e07dc7598008812f007436f8097002236ac37080bd0246102405b863921421b64368811f02be06bc20c94ed0336044409b804683370c041ce415f8ed6011a05bc01d0c720b2c00886df012f048c05e863921421b8436c86d108124c24284853f012e4e2416589ed06aa0ce41a8801f00320fac20c849123e63e741288d63016d025e09180bd0dc2102431c90a1012e488c21184150c8618fa04bd3090a7e142409180bd0dc2102423d863921421b6404b835506a20afc0af88ab021e0acc181830121f20fac03a81c709ee094472c8d6312bd057e37080bd024610240af80978dc218e41669605012d057e98480bd08f618e4850835506a2057c2158d631fe5057e15f94c308620ad427b8628824718e4091815f0599062631c81230a8e1b6436881f7138e043c164867f060207dc4e388cd0c4a092c2c041238246057e00892848247062431c854703ee057c2fe812282bf18e416583390a8e07dc0af41898c720b2c19c854703ee271c0afc10f07da2492091c091086102f609180bd0db2001c1aa84250c724ff436892b70cca151c39f9338824718e400380bd06aa39e41658351067201fc75693090a7e048c8f9833502be062412682fb26a906268f18adf162e2c0418f91e3157e2c5c58a8b01145a26acaa8872101560f24a98415f800e02f41aa8e790672048c8f993090a7e141c31c82cb27fa0bdc12a822a82474c2429f8007017a0d5473c863905960d4419c807f0db2048c17b830117ce4b1c4ff84dc82470d4429f91e300fe093c26e411b9d0e1ddc72d40c5806210b205ec07f0c721b643688007059a39e41ad80bd018a10ac211811b0a7e103c2bf411b89ba27fc65f91e2818b02f40038639059a0fcc1ff8e7905160312088c9070615031631c82cd00320b2489b86d90da2044406288cd285233dc08d94ff2671046e30d84871d75044636c86d10c7207dc7c68bcd091a434c29291dd0861031631c82cd0592048c00c80bf04460dc418592d50cfe0ed499c40bf86fa08aa05ec639059a0ffc1648019226e1b6436880bd0856109439f8cf7090e18e495b8eba817b18e416480bd017e0bdc12a40bf8652093205ec0070c720b341f98e7905160b24091801921421b6436881f70a7e103c4928525021e2f342fe84df03c610c204bc01f07d614240af4007817a01fc0eb8189000e00741ae8001033618e40d4835727fe4e24418801f0032055408d80a9256e1b6436881110e16025c05f80c510fa45148f1830f145a2c044a486948223044400e800703360d5c9ff863927121b4436c92b7003e00440c4801306ba)) (q (ReplayFast.packedGroup 6 0x20c2158c333067a11720f5c1eb0dae10f41cf42ad85be3c72152c53d04a90a5614a8b6e8547160400d857a818b163406240ff8eb645c40b680fe84fb1ac430c427b8c9625a213cc32f0076358c6398c6d21aa11d41d041438c46050a13acf7d1b6640a20a1c01b028209bc73d90fb0ab657740a181d703c647d430f8b090bf60164922808123a610947f2827504f238041b2806b233611c40cc42798102187c49e801b00b20a0430494591cae2fc48678789221e575c2dd427580360a2c02c426f8a7e4e0c74e425d9ede0f0472d425986d251b435e83e92479094e3638d7c848b14d414488ba84830074009423d8ab208a211cc01d0026141c2888ebe845356ec00d920c843f0ce46b3421da72a088a0fec21d17f207f4695421d8412001c38a421b972253a444a41fd9d4a0d440fe91f3041308a438c95f1142907f62d28985068222520fad43d0ad907c696a821f1cf907a6241933e83bf41743479058839f11b400241b583a60fda0d6c20723c5066e22792d52269061e397926280f3066c2cd930d00ee528c3b5818700f227ca0cdc19b030f187c0c3419b80f209544ff86df1b2d061e29e859b2946282400e8f590e5e23a203cc6db0b36528c986807709220be403c836f1d9a09e435980171f3a093c07a845a80f3166c9868077294612441fe8078827b0d3c0b0411183c2047c69a40f58036093a065c1e122921cc43318d74812f0ef4796407ba12a2d744648b3a80cb032ca4c405fa252207201bc01b04a90096392869480431c8c7a0401b8042006c7ba801b004200dc9ca8f310c3e00dc01c842f002600944f583fb2259009630f801b24ae008401280370af252cc9ca83ed00724cac304823100be4d5c3c4910f209e265c88f903680bf015c37b403989f6198a01bc037004a008492b801b0c3e08c48108f750eee044c140957b27ee141201bc42b0071009600080390c3e017c0eb80210aee006c2178013027a047409083b5006e075c0b482310cc63974023932b14861f9c7379459004a019417181fc80bf15e400d939529660fec2a6402180360084215805f03ae06649ca935280bf017c396861f003615e4010842b085e004c30d819907f60484405877e80bf006c2bc9257004215dc217801300be0ffc311861b084a01ec1d7877f0c3e07c41b5405f80424e5401083fb0036017c0d6917b0af2008446592e70e160e941f68011094d017e00d842b26a60662010c42b0332495c2bc85770036187c2178013046200e476695cd00be27ac396842501ea025c4cc83611426033c0108d6327fa0eca07ad2b50731025e1aa8999088e033a02fc66306d60a044cc8c650eee0f1c72d405786ca30f41b540398072232c00d81df0496187c217803d272a07ba01cc01b03be15e430f842f007200f4125936703dd00f60f4932a807315dc01e805f003615e430f842f002610941d9800d00320e94a7589f700ae00e4204407b836a06b421282ee80bf006c2bc936708f900f61f9801b03be187c02f89d71a4e00f400d85790aee468c20a844280bf006c2bc842f0026017c2d28f8680bf187c7f0803d8522284a012cf4504360f1c1e08f428037073c02f823d0c3e08c4217809700361a9c3d18f7720ae350479982e31df5006e00d823100f6044c2bb861f0af208f402f801b012e01ec311861b01ea10bc0098b63004a033c6ba83d50a4a00f4217801304121094215842f00261aec72e8329000a25f44d340f58462435408982e305b231b407a9005051205ca07ac42f00261a64088889c813f41741428fe280f7025c140861f085e004c02f801b047a15e42bb86091cb63dec7be80331a9a161c2c6858f0a4a3dc47af8a090bf601ec31184570d720fcc30c40978c12187c00d8097013e02ce72d8f7b1efa00cc4dc91130385027e04b805f1eed025e00d82310eed00f6217801301ea4b242fa8240803708f430f801b204d009602f802512dd006e02f823d0af2187c2bb82310c12408c7b68e870a6a00c401e809700361d9c867858f1fa60a2c04f401b8462187c11e805f20463db47438031007a025c29a85790aee10bc14089ab1a82027c101801b18d5027e2178d411e563db429a9023002618243c287890f561ffc88780b30b6e1b049cc8d2d203e31ac7fc9063277612c404f40b39e56140c2c385251b5a18e431b832f18d63fe483182bc812f3db429a842f0c1240a43618481135635047958c650f3e1e2c3c48841221e08e443a403d847a3db474380310a6a017c811861f0aee08c421780130c1231cc3b390cf0c46186c2c38789007a02ca00dc097003505ae3c585030e9102ce88789b92051027e68f8da51ed9026604f804680bf13c4212823d046202640cd851d00be088c0c3821c80bf026428e83ef0806186c311819b090e048411e85790aee10bc0098249026e011c0b586b501660ccc0db89f108d6017a0b5d257090e15e430f8577085e004c268816b17c2543c0fa846708ae0ccc1b985251b160d8a0facbe1095611ec2b481f50cd61a74430882709ce2f720b5c23d026e187c92b8487095611ec2bc842f002609140fa870302d624c2122c4650c8616620fac487024215dc387818a833702642438121047a0c3c1118187232a467c26880b3885e004c2bb85790d6a188c30d83ef135a0cca04cc487047a15e430f8231085e004c30486c10e5a) (q (ReplayFast.packedGroup 6 0x1e4442082ab08620ae485082cb05d61244291841d0f490ae6067811319ae196a155c4f504f30a845954219800a1d34a8c8da9003a4fb4178821909ee13d406b83410dc9086621892db11d90516002801d0e9a4fb4178840309e23f84218898525b60f7a059c0052a3200742c182310e9a4fb417880b3028a08642558137080613c415c8fe108620fbc20592db2936033c089838f1ef508660a280b3000a546400e85830e9a4fb41788139065604c4585836307720f4c000843125b6107411b89a6828b0014a8c874d0b060ffc1fd821881670514059421986562c2c1b1891507710516002801d27da160c187847b09e210c496d832b0b3e0aac17a40b3800a54643a6858308f604dc09c832b1eba2c2c1dc80010431001600d800504ca1b3a002c01b01760c3c23d800501660f6474340b38c12187c00d80050176051405983e7061e11ec13c83d91d2d09e6a44827903861f6c88789b9026e3cda13cc1371e6502ce0598f76828b0c3c23d813709e20d1c72d8e871d2e5224725400581760bc400283e5130a0fa421780bb0c3e051415c82f1000a0f9449e929b0672101c09b8278880f350420180cf1eee2fd408942b998e6100c811414585e202ec00283e5130a187c21783e925360ce42038f6d13a23fe46399029204e05143168d4105723caa203c0bb000a0f94178898507d24a6c19c89d70c3e18241f39555134222641448d4d0a0616340138d3b07e605ca1f5c6bf06650fa614e849087cf00cc01f8e5a87cb187c7c689a6813f027c7be4357aae226ac01983a0800b0f9430f8fe101760f9c4d383570ab200121f3c61f1fc210bc43243e585e226141efd4a309210f663888347885e020460b806111610aae2b4830f1f2e0d1c287864f003a0aaa110c00d04410afe39482be835706ac2f64239865208e21ebcf7f13fd0efe0b28fee866f3cec12a4315855a3b1a119c47b04650c061df8cf883e707cc5db42e1815a3132158c76106020ac216ac2d505c23c620cfcf39200e0b4c6b34195aa823b920a9c19524f2067c0a9882084df27343a5420f83ae24a20d2c1e12991057e03894ee81bf0d8c003836081a7034c06f4147828e520c5c98be0828f2e3c5c383151731037e5fb8bcb062a3102069cc0b1cc50046579921b1b6d003e007813701a60104008800f028e057c11891d31a72160c1bb8281008a00340858133010207bc06f924f1195037e14893752316037ca2491030d0217e40618d3d07be1cb40d2415f828e01140078281001a07bc23e918b02be4b6c1248583085257da0afc00d028e010402280d30522003c099812d08fa462c178869b0f5e10741b74147808a0022095c3c92005034e1eb800e80573fec1148008801f00ac01b82552a3200ac125804103820a44069829d001e042c00e8037008a004400680f901f6083c91d838b03c21c5c218826f02be04bc0a3812b07c210242558a9912a62f72137d14d1fcd083e107802b01a6092c10b804506362352107c00f01f600ac12a804103820a44069824b021634f414e82170ad20114008847b026a057c097812b01162bf40efd53b178d034e007802b04aa092c2ad81c105020114006822f222249449ba86fb0e1608a444680fb2aae3f9c68d820e801f00ac1258041038200440078c3d058e34e410b83d8805700ac4ff8745005627fc00680231f0201040e082911dc248b4008810b01a634f40ef925122220cdc68d91a883bf08b469c872d053500ae022826f09960704140804100560044a9f890326720c5c86787850fc60f9469c8c3d0c720b1c2da817505be102c20a8be10d1e077c6c6903a87cb09bc022933907ca24348d843e584de0114a9f804103820a4412b831302160d6c1a6838b0cc603ec4fe4337801a01142c18337044509be02081c1002209bc8e98d3901f62b7a0e0c04503820f5461881c1808a070418bcf6d1cb60f247bc41c18bae00ac022828104aa27fc020953f12064ce41f8801d062e10c420583e502d2070480e8e8b079240ea1f2c045267209544ff953f062e10047c785df14050c5e1c58423062d03ee07d82ad1b923df21efc2fd053a071a1ecc51918c10f5e0228fa287ab14f474e43cf8102518a1ddc70311ba21dc184426184ea19041308f7b1b66409a130c38f1b66207480e82611dcd0e3e7688f711eda1df41c7402d99da2fc4730802d1da50ee6595836a876f209c9a343b58e4a1c845af439f85ae392a1ccc1051ecd0e56a3b882c86fb02dc33343738ab245ca1b8c03f10b90da62a08bae8423151c108435d8462044a1abc55908d90d162ac82a2867b0e441cd8aa485cb0b942ed4337828648b203ec09500f90c2e29f83058ab60a8a181ce991cbd06160bd8185038d0bc6288850905450ba6178953b05d22a6c0e58a5485e329345e58b8723f22f22174d53b171623245f542ab96622d1c51c91f9169102ee1fe83ff0176150431182e705220aac7148f4885570ff41ff80bb0a82186c31182e705220d049ca801b23a646d438182ab035e06f409d91c3002232d41bb40bb8036474c9388541236a186c31182e705d224241a080ba85d315041d28541003646d48e9887b23de0a8c30d862305ce1c0c2158425085e0044a768487163e11440d280810cfa18541b542e7881e0a8a172cb9f0b050afe392871f19150af61fd900085734ed43cf42b3918e) (ReplayFast.packedGroup 6 0xca401640b3865600b600e812b005a078c00080b30b5e1c442118137028a067a095cfa7025600b405995d300020074211836b119e04dc0cfc6cd13d21a7a095c0b32a09042601d897505d615ac8f18f5505ee0e8444287d90f560aec3d0402d9f4e067c059801d08620fc475282ff0416030c302802d05f2201400a402d833e007405983f10862082c86992c508aa3a948f9859b0026181408482f707fa10143498515005a04ac7aa88850ad6070c3ec87ff26e63dcc7468243208904ae23d80b3003a10c40cf83f11d4a082c8f9859b0026181408482f707fa1a4c18783170b6a0c9c6c2805313a20b64095420b833e0ff43498b1c833f1a4c1fe800901661a4c00e8fa723c62c5421892db061e16a423d819f116230cc105929512162b320cfc38902621a4c00e80b31f4e478c21892db080a0ff420085a9070e158471e8137064e086412c834f033e2b2212cc259118508661a88883019e067c55a420f887a1992059c5d70165082e5828eff15a507f62a0834483cf079c8a440ed83c612149a940b38ba602cc0eb80ed0102174c2eb81ed880a10042b3819281db0ff409b820e80f30204076801d03da1cc42ef830f119e16a41958351064e0784a318e3d086207f48f192db162e2c5403c888307fa10147828911156e2ad46648f9883db03b47d381ed118903b6611820b00b2086407688cf0bae109c0f091490dfa452c12d8e7b0231096e8ba87ba844f51e45fc92c51902440a10cc20b0432175c10c8513069a47442c18c0f129a507407d8be084330204ae040ed803a233c076420b854a48ec39a87b483db187c75b41db816e198a0e4c1c906923a820e4c3bd079241aa0d3c0430a9906861f98420833f3ed448183170506281a0a9c4b302a506360e684af04b5061653a8a5f064628b20bec519058209fa0bdcfd508f9058602195be828b0ff41478e3c81932c5c0648e70827b14d4739411d875e0ec42899464822b155c8b9410d908a503a085c0e900860432084c543022a1782078cd67033e0b7c16a40d18a1614642898f9f0589021e33180ce80cf0004614404986c205141b5404380860d640eb810b02120684078811d0092034402180670bae021a068c1b7056a21e40b0871880cf04240858001003a0aac03380878092010c08e80a50342042408581d7052205ec068813d13b9019e08e806700020074043817d053e04620bec11d0342075c0bd85ad044d021e08e81a103ae05ec3148df28093010c085817d010e0124147408780860474084810b003a021c0098a05079a06320bec11d03420424085817d074a141c43c808682fb04b4021811d014a063c0eb801d0026175c204817d0b5a24841b7417d836e061208ec043023a175c021817d031904760be8043031a00740eb810b02f6042400080490556071c068867d023a3f9a0c6c18d052105f6084810b000200740be894b03374b6c218417d831e0634021828d02fa03c408581d72386478c0cd812d18f61a6a0cdc043033631eca7d419b834200040eb80170b0a19e408f812114b905f607895ee827b05f42c2811f0e3103c61a98043834204240858001003a004c0d3819b0086001c09e8495140a0d3c0e480f1079a39ec23d802311e5072633194391756406209ec19b0342069c084810b03ae05ec0e382b5091e03c408481a1034e010c08581d702f6071c15a800706c604f458c92ef10f9010e0c7804281db02042184043800e04dc0cd81a1034e0424085800103ae010c33180ed056a021a076c00701da03c4a1c8a1320a103b61a7848e8087010c0d0801d0026042408581a703ae00040bd8219038d010e00386630c1200740098109021606840d381d7000205ec0e38a05056a04dc0cd81c901e203b4021858514120f3428885090a3223840f68b1b0aa607e47ab839304160cd20e4c109021606840d381d7000205ec0e382b5000e066c0b4818d06c650e482b8f7d20ba3bdc14a8535150a1ba41298a091fc5066e0038319033604dc17c83fd041e17820cdc1a10212042c0d381d702f6071c00e8013140a000421881a10212042c0d381d702f6071c15a800715da066c6f988dd0c4207220cdc2b9034204240038aed03b60c640c6818f00020074009835703363b641e983130b9e3a8a1e9d01311fe0a521abc663124603ec8d88ed70626404a09ec17b0342075c6f9813d11450c6600081a10212042c0d381d702f6071c00e8013140a170c21842b98342069c084810b0b36010a107c61f0011068600e80130212042c15c8087140a0ad40bd818d031e04b409b81a10002075c003824f066e083c2d683cd0a264b8c4e9919300ea3af418c83fd1d750c6633182911fc22ddc14a9439217907560ea81d314cd0c4618c84eb06220c7c6064347882a1022033d2c50242019a15cc1a104a9019e084810b003a004c02e8fe5140a019a155c0130433281421841a182f6075c00e80130212042c000801b086228140e381a10ed604748e18fe6828b46a41fc40b381020daa03dc0052a3200743a693ed0b0615a423d80b3000e051410c8007061e10c496d832b0746167c03d85eb1f2d086627882aa828b02cc002801d0e9a4fb417881450a820fb41ff80911fc210c496d94a319e905160598145000e1b040029519003a160c118874d2a564fb449e82191fc226ac04f89c90a2e39e41ab87d90fba))))) (q (q (q (ReplayFast.packedGroup 6 0xddc148861914f21f22024c0470026006c1328425080602ec30f861b085e1cb400d86e52352068c153822300f60d6c780815d02720e52023c013008e01ec2ad82290176187c396842b084a01ac7f2801b090e03540408e74808f006c30f804705220d6c009855b045202ec30d872d085610940358fe50c321f24243868106ee39d2023c0130ab608a41aa801b236a02ec30f861b0c12100c21584251fca0a2c71d8049026e0b3c2cc80468093203c243401380260ffc0ee801307fe001c217804927fa109433b40498036186c009828b054e0d540248377192a0ffc21295cf08f9012600983ff0446004c1ff8143003651e423e401385e2187c00d80490286004c9168059002e304a009c0130446012625480130c3e1cb40248291010609f437240838106006c1bb861b0f921a0446540838026187c02486c10c120a0404190208093004c30f86090d820124810932b0107413c6768e888093004c30f8e1f00360ddc009861f0c361cb4a5b924f0d020fe419987c9192a1ac430c8f8c8027186c396854105ce1c0c087872d0a820b9c359870300362c24178861b002601243b4929b06b63c0443b92308093006c009861f0e5a150417386b30e062c2417891d3000e0ddc024835b05223c040918cb480930fec30f861b01020122009c72d0a820b9c381809100362c240fe82f10c3e186c217801300b20d6c0a18c130046007c116830706262b148084065809a2c54041801d14e601943e386630b061b340308eca81072f7c0268b15003a29cc0418aaf039630ac18e837f0fa61d944c68c4d012631fc2118084812730ac0268b1517be0c740498c71015231dca218c7c815312fc08e4093803a29cc0418aaf039630ac0268bdf162a0c741bf87d3104e06340568c76810b00745398083155e072c615804d17be2c5418e837f0fa6209c054406581060194557404d812601340888085249a30aa042c093009a04440418aaf003a29cc5b88085039622b43e9876508460b84066411181062abc5b8801d14e6054c63b404d98fe024c5b8811118ee01341508c2a809b31f40418aaf003a29cc392811d09560132088cc7d17be586caf68c2a8127024c615811106b631fa088c0931856020c557801d14e6277c4f1924d18ee0d340b18c14812704ac04940a981062abc93c8c76812702a46348c7d01261f4c413811118ee11fc0a5411198fa02a4acd8c7d01261f3c42d8725015231a499287c7015b132408e40a981062abc63e872501261f4c41380a903c6044463b40a998fa024c3e980ad18fa1c9441380a918ed04462418f64815b121405685af18fd02b65ef86c1015a03e463e80930f9e216c3d98d030cc60abc07c8083155e007453981cb0ef631c4242914b06523004339814f180a30542b481650d7a0d2c3fc8267066d02b663e80930fa6209c39280a901da31da054c01d03d229ca049c7250106535455740838106000463b408398fa001c63f871d003a29cc241933f1042214c0038c7f010612ac2628c710d4646145ef40838106000463b80ad1856001c63f8043069e30541ac8b71003a29cc0e994ab18e24d1c2569327103e1efc0d49238810702b46158bdf06b22dc40498b1503f2000463b800718fe1c74021834f182a007453981d303ae278403f817f1cba071c05480830ec62094277934708f631c40888c0113da2292049c0ad1856010c1958093032d02b60008c770e56010c00e8a73000e05bc0cf8c71189a52ac056807f26b5067e003800118ee1cac021801d14e627840b78c71295601fc72e88072496030c19a416f98fe007453981d3268e20ac3ea838480cb0a8463b8731003a29cc1ad8b71010a31f400e8a7309060194030923b1629058e0a99622829731dc536801d267e29ca08eca6d003a29cc0e88001030e2abc2428c69023a01fc0428b710bbe0244211812b081231341c183d1015a0ea43e987fd081904760008aaf14da0074539814b16e22834056811c8297078c00e8a7314da061c23d8c7d090a31a4338820d162a000455781d102560e0c3e787d30f721de41aa8c1517be052ca73816f180203e47ae412ba2a231f2049c0930142278473f411d8846313208ac0432329011e49e82810076190413a8047040a52243c490230f02409a023c2811ef63d7c11d8f6c805b3e9c0238007005a0cac02181d703d90266021809907b9011e02385d7008e174c016832b06d503060218a328167119408e4047825600741f883fd08623e9c023853d00f633d41b98115037a030423b8fe6808f02cc02341458d72058c2514047803a04ac7d380472b8210c41fe9339083a0024236836b092a037a023c3fd267200b4127812b003a10c420e85c71f4e0ff4202801300ba05148f98009026e1244023827a828b0cdc016412b803a04ac60181450dbe04aa0a2d50502570ff4016832b051e04ac1d3819f00f611f2095c28f028a132410c812b061e082c15789ed0385086609b818684170c3c2118be91c1e0dcc0cfc02d0846067a0e1c4230002004c2d48a6f143a070c5358a5f0bd229ca0e1c4230396070c60d8c2b16b202b46e7808523ed070e0e584230e5e0dfc3e987cb0eca1efc89d81c316e231340f2c0852559070e0e5837f0fa221243e787b90b8e17642d481e52482183c5fe8c110bc615bc93d86b30fbe315a0cfc6b7049d051614789808257) (ReplayFast.packedGroup 6 0x7920cdc06506322f3c85b8bc6828f034c00a84f509ee08b40a3802d0b5245240328319179e212c5e34147a70208920a2c22d0e99034e462822d035101e612a823880e70054034c02d0715005603c822d00d257048b98fa9002a01e411680692b8210742314015805a09547d4807900d208b401681bf00e6066c8f98c070c0a00540e7868122220be428a8401028a076458581f303c21972039c0691f5251e48f1840508020ff401680cd127101a603c822d0e9a00b412a822d037e160c03491e3039e01cc1fe933908362012034c22d0b0601e40df8b15162e0ff420283f1081600b4116816f267240546c9902520763bcc20d806903d6416c4bb87d90fc60f6c2c88593022d01e6069880d00f1034e03c802d01a6051c6ba80fb069a4baa0a3c3fd0bba0a040a340d38bba172c016828106960ff40698147845a00b43da83d51259034e01681c280f308b40df8079051a47ca03cc02d044e08b42ee8337045a0ff420284010bbe1ce42ee85cb044e01e423d802d0ede08cc06980cd05d215a40f8933881a708b41fe8227046201e423d85a906220dcc3eb80d3028e07546ea4373850200b4489431187fa177c1138231050200b41b9864f0622244a1b9c07908f608b401690190fae1ccc78380d283e300b412681f12751089e1168583005a06fc2e585dd0bbe1ce41fe822706264ce41c1834b0836159443f4227845a160c03c847b005a3d320e1cd750233003c0854079845a01e42c188c480f317740168119049a0dcc17883a500f2089c016831b03850466116802d02320cde3008254823308b42ef80790e72089c19b802d1cf6046219bc5cb1fca4b1402e8565072a106422b833688331814a714239929a27fc58b4227847210642ee802d0b960ff41c182271d75106611c802d04a907c6016824d03e24b1211cc22d22e608e42c14417845a280207ec0fd15c9104e09b88a0881b08b461a43af8956096c1d74407845a004c48f43ad858e0b2400c9328836306c479440298086204401480e729e1041e00789d9003e041a1bac3210ae217dc3798c0485470744151417f82fe0eb2120cf3506ea3cc2053c03b1eda3f4c6358046803b007405340d184820342119c2410465066e00e819a810700740414119803a04621f2c01d1f0502661208098830b00740c241d5803a07520afc01d02bd0cf600e833c87bf0074a3b42e9803a0ba21eec01d0a9507ae12081ea807b007401e43a3803a0e8a1ecc01d144d0f4e00e85a281df0074077433184820cc21e8c01d1f090f3600e8468876b09044b843b3803a29da1d8c01d0a2d0ebe00e8a60875300747a543a7803a0f321d2c2411f0d0e6e1208bfa872b09047624393803a221a1c3c01d1cf10e1600e8c32870709047514357803a4ff21a7c24111bd0d2e120898a8693007445c4345803a0e6a19bc24113f50c8e00e92ce863b09044e04319803a2942186c01d14990c1e00e8a54805309040144305803a290217ac01d147d0b9600e8a4685c3090429242d5803a29f2167c01d14590b1600e8a5e8583007453d42bb803a299215cc01d149d0ac600e8a56855f007451842ab803a2862152c01d15010a8e00e8a1e853f00745314295803a299a0fdc01d14fd043600e8a68808f0a1402381fa817f3df411f8e96817b400c81d810d208901de016837726a20c3201fc03f0d8601da049c403045a024c89680132b69024e39686d1012614fc17340938da208b421780bd01260a54147872d1d5a088c05f8a15001a005c9a889c481270ffc147829501261094116842f017a0ddc3809338852b1cb41168039239907260e4906520c20f0c74d428f803610941ff93391fca03d2141c11f0229077625581dc831308b42178057031244b213ec22d26a102a637980a8839f0fc475240a7a67200240e7846d00da029a13dd05920b61b0c82941cfa672073c004413f83a2065a03bc13f10b901be0378077052109d68028ee3050e3f3a136c605076500465f0947307ee1b140088bc8839b073457942658bce1672131c4250b05096e02194aa845b0ff4116425985ba05b46fc879e847735d407d80e9056108b61169446846700b411c8cfa845b10940168fe507fa088a112c02d01f508365c886e484170b1ca0582c883f30114085413d8a7204f20f6c7e9052209b46e841e983ae19f441740d197f23a0406892e7044a17120eec0a5034d071e30c82908387066461241bd803a16e2046c289011906a601682e4833f00e499c4197aa6e183a0c6c729076a2d820b7c56f0ae62c5a0aece3504663e920a9c5410609053e0db82b50e31052e12a8b168257011413141239bce4eea08ecd3d06d5036606c8708822f1a1c345868f00050446007881081ab0bd41fb8b5d2a1a1b1417a40cd8086065a056c851115d02a666f8e111bd9024e08b808100360cb408f853f12a90216abe8f16810707440e68a20809b393c16b8e9a8093156c151804d04920122026c049046201342a08281122501361aa85410a7a142c284804d0522020c024821718264ee400f8d3922224b1420484c9090e11f2026c0830092085c00d853d0a160d7c2b48403009a46a4928408386b60c6a026c35506b6507419a804d1aea17ac54c920b178d01ae2a082a28093004c2c14047a2520812009c0130176011c02482230e5a187c254806b085602ec30d801b00f6)) (q (ReplayFast.packedGroup 6 0x40aa036c1ad045a026474a4037835a08b401b8e9500da02661e19032806f02640d680370462182403680c7078640ac3838f6e818f3a2c3838e5a813306b471b83c300da3ba201bc3ed01ea059400d9339035208b40d6851f0012240c1f78f8f133a00dc30481370922031c678816d01fe281c04c93b882cb006c20a933881eb006c004822d081200dc215816501ea495c00284d1090e11941df836481eb0594203945d01e9059600d9338813305941f78098838f50041f784a4838b57e412741c187f60ee20dad3c30ebe1d8c8aa8825189e260c62f4025a52a2e7403f8093004a322434a40cd800a06d475880cc836b001408a41ad806e06b41ff822d0036182411881b5038207143839058838b06b400d83ed207507060d6801b03820fb478741c1836a006c722822d1e2a08c4304858d27d21d9a0dac01b1ef106b60d681c7038a08c43bb81c1036a0ec40e381c5003616fc00d860927a60fcc7d041c780363de40e081b5003608b404981cd038e55420e6c01b082e00141b541c7836a01c40e083b1038a024c00d823119a209dc19c93c11c1a044a0e2c01b204907060da801b046208b4304828107e60704852909b1f2616343b38eb483830a0400d8231045a07043bb8fac838308b400d8f95036a0fcc1408609038235f488f828b1fe90706140801b046220fc3c785ef01ea57e497c41b5835a006c8128ef304623cf47bc41ad803608b482c41a980ea0f92033c6c305c6019a0c9c48524c5064609a8392831b073454c418b83ae0004a64414f835e053a0c0c609031903f637c80fc82ff08b471e4017802e08820bec22d2b6905ae11681c482b700b469c41598036182a0abc7bd120103fe1438252806b00d407f4155842e0cc206dc2db01b503f638283ba81e725ac181402189060082054c23f01e5028616d8644813308b430c40879dc606cc77840678a6a44840b59220803b010c008801d22f648c40f4847d07f6028200ec01d0022010c1fd83ff0a9900760048011800e11ec002830f0002019c04c80a107fe0074008804303ae064c19494e9010d00465f094730022541c3628381075102860fe800529fa000402181bf07fe0fb476a8420813304c40028001002a075c04c93ed05e206fc03d92db06a6029445a4099803a019c0988005000200540eb8043037e02840c98ed5081205640ab841507c60d8c04c898929f502860008005037e05fc99c40678262001400081bf07f602840c5841d00cd02860eb800508060d4c00083fb037e04c400a80a127da0bc496d88b481434ce420e818a80cf01ec99c401d803a001418780010142019c15f83810f9e1f4442d8849015215d407e830705820dd40fd40fd80ce01840e881ad0e9502a615f83810fa2212464382d502de2644658806103a22eb41378c5c81430cb400e8005061e255c05081d501521c346458c45054a26441c6806116f22ec42f1837b0e9502a60ea81d70152339462082950eaa01842be8b9918424b6c06182070c52091c0ad879b076e30e2054c043252a11ec47240a1803a00141878001002a15d4a2180a901420644331827a8153310c0da810c8143120ca2189570002028499f81d31046549c00840a180020c341d786ec803b00141878007000256dc58b8b15003a2c5c000806701fa0abc5728a0f03a202a200ec48307ee074c1c24005884a028400e84c5099e010c040800100360bc48e9861b0c460ddc4728487000a1a041a983ea8143028400e819100020c3c02180810956133c1fd8cf10cc606043048015089a16d40638009267212442318fe51f1a144c8f183df124e3ec463c832905b6193c1658ff9200a09d474440a1803a133c1fd8663014216d499c8fe523c6093c49340a1803a060402180810002075c00d86ef06ee23943148487000a0e9c1a98d56803b06a41af8663014200040d4817d0652007402180a503ae064c0aa82c704b60d7c07a95f923763b5c4f7417d8086075c0d480a50326055412d8ed506be0284040830f0002070423d817d0bf60ddc3a390fb165e198c0e38d852bf246ea0e3c3d71dae3c2a0bec04303ae06a4052819302ae3b540008377039e0acc0be81c6839f0ddc0218081038211ec0eb81a9014a064c0ab907706be0a04050801d061e000400a81cf04fe4ee403b8e31278204145f08d850aea564c13d8f79274a40ea0e7c001035202940e3c01505210706021808111c906a600e808101bd058675881608143006c00e808101be02941bb804303ae41dc12d801b000200548e98e0b12aa15040e3401d8086075c0ac800703260d4c758801d000a058200ec04301020d8c0eb815903260ffc00e933900db57e407a401d9d62201c05081d700da02041b1832d07fe109499c801d2ba20f9428389792289051e0218140827f0d141c882a3067901a60348423002901a60a392d7002a08b409f874d045a00b403481a91aea066a09fc147027e070400780011a3907060e081c3805a35d20e0c22d00d2066a09fc069045a034c27b81470386144c67f80011af60cec17781c1045a16a409f41c3845a034c27a85a913021b4c00085d90b8e0b84271813f03830ff40168a588353051c01681c10215025e72580971e5504fe5f081a90ade04fa0d4cb71153a2f2c1588bd50e4a3a3a09fc13f05560c342f482b8827f183c4268765027e2a5c5e28b3f0396) (q (ReplayFast.packedGroup 6 0x1d4c5428647026e3b940ca825505be2c5401085b3008a19540858f62805f006c1448039272a435401082df02e600bc849402780362a14010939501f20fb41fd80270d864e94775903b11f204dc80640278a622a1410287850fc63a44785905320723bc412287570e0e18446c681cb029a05c43b987f50786373a010c01b0a6200847438031004e408c3618033203a011c9d28fd311d631ca019c01b0042009c81186c31d0e00c46b783f31dce31cc89092210f12140c2c58589221e3be44dc8117026e4022013c0210036100c773803307de4072010c0210806009a019c4f10119009e00d81131b66387411f8137212500861f3801b0a6200841d08db308121f74140828909d221048c38339010d008600283e70036019401080271b6623ac3d1402786e2009c3618db30fba189c14088172336165c2448169097500861f3801b0042009c01f862b11d63f62010c01b20863a446d980210b66084c809401b80363a52017c00500423f841408d6301be2304a0e83250535008614083b0803700bc81383ff1dea00840179027270641740228f7b0036413c9ca9059078640cc1fd83ed033a415481e90470066042c802403399c6038c12f8784805f0f1c1e4904f20b23dec00280330072417429b83a10fc21e3c73590170053160c03d823100470a043bb4021800a3cdc01090270046416401c905d1ef60b8c1ae85828047147c010cf371ef60084171818306fa4172010c0051ef6004cac98f371d2a00bc82c87870f1a45c41e190330796413c08190470a2a093cadb401380260fec82a4013800a3cdc009803920ba0b8c2a08e9510de3f0c11a879f0f1a45c4080816d07fe3bd2009ce950026413c00dc3c707960f04813905903fa40ca009c0131e6e3a5480b8f7b05ba08fc00d905903760f0c81983ff07f63bd482a80a904b205b4823905d01b2238a00dc00506d2004e80b8e951e6e409c7bd823f02a100160108013004600e4002808100360ddc17f80290bf6017c1fc804901bd00a6009801b004648b402a947902a60084002808106ee0bfc17e861b0c46101c23e81390685008e01080050102004c00d837705ee0c3c2128fe5004601b407580770ff1008eaef805e8043020400d8023006e024c0099479004201dc212847b0c3608ec0144023806e006c049801328f200842068077084a026423d80292672008c0824077807201dc99c402980da10ac00d8028812717ec04c840700bd008604c8021045a1cb41b58d3d01260266066818f0315024e396801b002651e437d8021045a015c92881270626151202fc021045a047201bc081003601640a38141012600dc0a381410126004c00d812900be10ac0cc89b48127004c00d855b0286448c115405f802610ac00d8b170132024c808831307560a0c3918391028202ec92780a50ab6054c0a1826304525164594805e8177006ca3c942b00ba4b146f7846f020d029600d842b07560e4458b872306263aec9279383084a00dc0ae830105be017a04cc01b00b1024e00d842b163604a40a1827d01a210940ba8092804704d402283928027008c0098223014a01dc04c83fb00363964215802102fa02040668a9f031203ea052c0990026088c1f683fb00463964010822d0d55026600982230036008c72c8b1708f605049c1894c8047006c009822308560084116806b03fa155c05d83ed07f6008c355809388f62ac203bc42b25464a1410885130c662c7c006888a8027024c03b80130102025e00e836a8127020403b801b06ee007408f801306ca23bc00983650072006c1bb830f004208b421286230c36103c19988ab02b21a0469e95cf00da258c23e40778036020403b800506c210ac010822d04fa478c7808d631f8101de002801b010200dc1bb830f00ee1094049806d0e02072475d92f905ae104a049c0772672109400d837705f601dc0408037004208b41488057187a00241e8839717fe124203bc081004201dc0be83fb031101de00d8377023e01da036c42b00362f845e3872528862b9418380611b5d017e5658ae115ba239c5724037804208b404c402980522a7a012c1e30275008601b83ff004a10940bd8021084a0fcc01b8403004a0ffc00d837708fa573c3808e19220500960108137004200dc212840300f60a041ff8039004a3f5402f40258856008401b808101260c3c23d8c792a1e01ec0528349084a01fc19a802501563d04614405f845a18246548097113255544d0805f137101066a49102806f00840408093003600dc753813707fe0cb4020840308563e3c0848a028083001401040378126198a014caf5178d0086014801b006e05041ff822300da43ac4a18041007251e4103847b0102024c03f822d084a100caab9555113232a419a8185114e1b0c0558021036a30fa036c01b006e0ffc58e822280833ac408a40298036010c014859700b100a601b804322460104085853b0102024c00d828b00521c0c0be8127043900de0408093003617ec8df80370082010c7199123063a0c8c073828b06ca45141548029035e05f446e88d0806f18bc8fa828b012618bc040836306d63ac424a401b851e01b401b801b02fa109499c80091f1a301c2328fe521f606dc0e3806d01e90266aef8d3c80db006c0e281ad04621824036852907da02641e1825081333ba47b782891aee1e24887911f07da) (ReplayFast.packedGroup 6 0x34c348909306560e242aa92710136035c1a0840e81a7028489e81e1008e3f845f083cf1cf603dc07d40a19fc2010414080a101a6150407f836706820b9a07fc01d028d034e02390d51fc24cac00d804105024cb43468be106d64fec02180ce8143010414089810131010602382810d82034c00d932b1fc24354298804118e603fc0a5868d27d215040fe8e1d1b8604ec09480a118da04b409980c106f205340a786fb1e0208c412e8289150a0b64419414f81fe0a0402380d3008231cc86a932b02961a349f485411fc2006c29886c11c3a04ec09480a118da04cc0968379029a001c0e0414d86561cc4100413b827603fa0a5c0ff008e001c5f0813b07ba05ca07fc0d3008231cc0238281007a150407f80588083034c00d804721aa14c47f080070d820a0467683a10fba210402086530c5a04a49fb813b1845010602380d321aa4cac00d8411000e1a448498041027605cc24183d88277034c7f080070502358c9fb832711810106069801b008e43549958691212633b429883a10fba21042088fe10d820a044c3957f0c4e04a46b18cbf118201042a940d3802a1b8c0c340478276034c0a5803900ce011c3314123853a08da023cc6d00364cb436086e1016e1a9c0948047078a31ca023c211008e0a240b68f730246122c1f68f70808f011c776414b850205040a1804306d613ec4f941439846198a09dd32b02d622ca094cf6905123b8a093d0491e722fcc814903f200e18c4a09843e823b3dcc1428fd882371cbc13c411785a60b7405b8f68822b3ecc01941098ad2081c1264107805a0ec47f083a301f215a41878b59020e14345b2410796b247cc07c88c90669000e13d8002820b4e0c02291c30079040e0b78100800b00140cd4083800a020a032c00500c904060028b1481ff00143da40f9800a2dc207ac005175d03be00281f481cf00141e940e3800a03ba06ec0050935036600283cc81a300141d940cd800a3fc2063c0052a5502ee002865e8173001436640b5800a3392059c0050dcd02c6002836c815300143ac40a7800a563a052c0052a0d026e002857e8133001439c4095800a2a72049c0051785023600282ba810f00141584081800a30ea03cc00517dd01de002896080db00144b24067a70600e47c8404781ba151c1fe801b1da24c2429a8ee305ae00e43a9937080070ffc779905b007a00b400d80b91ef24cb4033904d00ee011403682d90182400c82280e9025618ac82980031aee08c48f1804705ee0cec0a7836e8007364c016801b0f161e24420910f192616f42dd86890d0a162c2c4800280db01141ff8ef320b600f4016801b224201b43c5884107ea042c82981b3200501de1ff803d005a006c9968f791de6416c79a89e9278a01b43c6803500ed019e7bc83ff1de6416c01e802d0036009c79a89e900da019c03b406d9cee40ea01fc2e3002500f601f8079007a01b41fe801a80db01b482d407787ea414a036c5a907fe0fec779802720a6019c79a403d807e01e41ff83fb00da0ff400d8027007a1a3c0ca81b100ce404a01ec03f00f201b41fd83ff0b52009c01e8ee51de206e4767403d807e14bc4ff807907fe2a142d480271aea080c3c4910f0f0a1f8c03683fb051201dc80989ef007a0fb40599039084606f203bc2890d8620e428181fe80db00fc4ff83ff07f63bdc82b83fd07da01dc00d403f9ef23dac7be868f13fe052a01ed0571d223ccc058904280533a5c3618e90804700f400fd571078e26aa00cc0cf000a008c0098c651aea3c2401683c7077a006c4d889510b0601eca9582f104620a040148f170032100c1f9828b1506026c3618cda803300b40ad8c3d0522007c00c82c904fe3ecc8c54029800a31940118f091aea004c1e3802912a1008e63289e907923c22009c023002616d2011c013205235d47be805f04623a5c01183c720a1008e814802300f5004e0368d751efa00b400980051efa38e41ff83fb07da3e2c01f8ef680ef05dc81f406d9aea00b400d8f7d1e720ffc1fd8ef720ae05b42b5824507da40fa025c105019e0cb41c4821a80630014140835b012a028c02580b700724ad4196831d00620ed48f18547162a2c5c7c8856f08e500c61af804b0db21b447fd835b012a028c18e832d05fe01dc01c80b7051600b43608281003601b47ca803080ef38cc89180e702660e7411540318076029c018858f1ebe3c94a5a8fce80db012c05192848097012c016805f0a91012e145835b0146012c19682c300fe0cd4002806500be478c1678cb71601017e002858280970d6c14580a3009651e400291ab2189012e002832d040e01fc8f9804b07320f4a025c005026604dc2d781be808f0bdc1d64033800a06fa018c533222a2172017c0430321009e018802f004e191c01981f9026e03ea019c033006200bc01382df026e54fa019c005006200bc01382df026e017c9ca8912806300bc00d80310066011c2da80050096017e118858280972444023d3950aba0fb41fd803fa07e00de0bb9056806704dc9c1803913fe00bc08d801b007227fc0178f3d003635dc3c4910f0f0a1f8c29a8033203a163412281770c2216f40b4902309121b04a1240338072409480487910786406caec841502ea3eec3ca804b016a0bb47fc40319dee00e4019402f80360a24017803121aa00ce9c1890280630014017801b0512)))) (q (q (ReplayFast.packedGroup 6 0xdd437985e50bce192434b401d852a011c14f800b05ea023402f8b01002e0c840258295002e0c84046801d06be0434331801e809704fc1fb40479602011c03082c4808f011c0258001154d012e0238065052a0014622871b1602072c2be91ae808f00040328b0115460b140e584932b8501068f18b00801b0034331403b94460c5451a402f868e00ca006c0050db24a142a3821122623fec006820f04da2c7a015c0050cc5008e6ba80178056005c011924d178d00ae00b8be10002108c06c40238046019418c90b7179d008e21180178632008c00b83350bd62f740e98148804b17ac3d4884d10ce04243094017804a00ac00b835900562f7454c84b306b62f8a012c02317ba00943e9882716ce120c5f04025804a001c0118bc717ba1c9c0c64025805e2a64012847b0056077400b402f97ba2f1c91a8be2802f2f74020802b007600bc5ee802323be2094424801515be2f8464e8bcf06b20c9c00b403b822a00be015803b005e2ef41ad8bdd008346945e3402f80762f7401191df10561f54015802f152a0d64020402f80562f7401191df007625044108853229e207c14981d30e4e48d45e3834d17662f84352802f25261b2c8a191190cde19b42ce4041915a2f1a01dcbdd00762f1c497886c805f1efc393802e807700ac1a68bdd0046477c4108853229e207c14981d306b20d6c5f086730f7e2f74011872717c6253c54c8bbf005f4a4c352934b0d9604948a1864d230218b4132402b80162d0a012c1df17b9008e00580f917ba008c5e3835b00f201dc0368087069a0d6404981630129008e5ee8be1090654ea00bc1e105020d348f980c3002e0adc1458269105a19744188dab02220f848e9803d04c1001626480050bbe002c07c8005005a0e2c00083a30b522d6406e8196800b0a8439792630046086400080250dca022c1dc842301220014015840900620ca410680ce8057168424f807509210096211872f032602443688437033d008e01182a10846009401c824d23c6038a012c023004a108c15080910e5e498c372808b041a00ac20485a1093e01d43b5831b10ad00ae000872f00460094211820d0dca36a4150926300fe068c08d80a3054e00bc07880e6804b46c443e80b72351008e00080250046046c02482548047024439784fb0046064c962954a80471cbc01181e70635009639781e700462fe40488e748047047c0118309016e1cbc37280fd0049008e8d4867f0d02008c04892c5241a4ce2011d1a9004614fc12a4023a35219ec332401f8ae21ab2005c00b00e6002c0328023003616cc00f8c23005635d45f1402b8016050c00fc065003616c4011802b18da3f8400581e1003e0a040988389128e16141bc8e31088a04a402390d5256a4f6c331400b80ca00ac011828101be0cbc0058039028a006c6368d6321aa16c42d98129019e02b4abf400b8056008c140800b1fc200b40bf81c311fe016c5f0400b80760a0406f83390046010412a800b1ff6159401e93388017008c14080df067201041a0833f0056577400581e303ae00544ff836b0f0631b456f81170ff5010612691b123c60c4c6a88ade80770a0406f833f06720194015801f004600b409c81310922006c63693e91c6216c4094804721aa4ad4091824f017100ae01d8033007600ac038807f003e008c140804b01864b6c30280410342048428a8807070e021402884030d7102160d1846b066611ec4c28dad09220ce40d2911101320c6c087821f1e21014612b850904e60bc40b3849104aa02c457c8a8b16264a9c588404b88160a04202801b00ca16cc01d802b07fe007c23d8023141233449bd81ab01a2142428c832f0672001c4bd8351070e1144243845505e2199420180cf024e1eb47888be10d1e02f2020c0c30c0a301c0d0403b850200ac00f848503c6068c1ff802309ea108c21b9339033e00644d0805f00f603bc11881131eba0c6c804402b880a00ac01c955107fe117a015c40500565544011801b010a0ffc4d5809f0a6600ec023910b0fb21f8420183f30fc61e3c3d19571294a3d7c7b48f710b2a386408e402b880a027c0118405003602141ff89ab005614cc01d801f008e442c3f0878f0fb21ffc3f1805f0066121c118840b08aa1e7c0288f5f1ed23dcc8dc864307c23dc2015c3ff0502101400f8001090a0d5c02f8157134d007e02083ff00560104202801f116d00ae0158023050201040a0804b019e05840af8357061e00247f383cf01da2664478404b82c225f489e93f6805701040b0828102be00aa011c28100960ec447580430b2e27cc0a286a902a6008a025c069008204d409782811fc2023c02f82f1009625ba047c041026e1e0c00d932d011e0bcc081404b930a048c3b5404780ca16cc06d404180d2011c00d8fe121aa14c40258c7319da010404b83a10fba210404d87830dfe04a46b18281227a230204dc041079e026a04bc0410136011c86a932b00361a441e790928083011c86a932b0036010414080a10d22025c84940a1809631cc676804721aa006c2988fe100820a041d087dd108202843c186ff27f604a2050c0410502025a04dc04b18e64cac00d83c52659012e02390d51fc24cac00d8041050202840f0809b265a00f4346832b064e0e245f08b1723c6012c4dd820900860114138409b8142078402390d51fc24cac00d82810a82) (ReplayFast.packedGroup 6 0x309c0fb807c801b0074006802c803b000c00a802b00330f1c010400d8046093a001c0030072000c00b80230031000e014801f005e0084001824f07960f0c2a3802b003a0034331945d29621b640aa4029802e033c00f802f00320ffc010824f079601ac015401f802e00a46ba801f022e198a01dc0391ae900de0218334801b003419a400380060c5a01acf8d066900c64148334805f000c7bc402d80063db2015c0031ee900a60018f168043000c72d401f80063daa00ec0031edd006e1548334800701a400f801b003a00540108017000603ec11e847c8043007c025801c803f006c082801d8036005c00180468037002c01080150036007401181ef00ce000c46b8016803b019c00188850ad60b6400b401b8042019c00a801b004600da00dc02100ce005401b8021003a0ec40338017003e2c5c00a80031f5e332400d40218016007c00e8017016600b200ec021003e005c033801d0006014c121805f0051008600e8017007a00e4001802d110a090c1cf401d803e00ac018801d0016005c0178067002a0084033800b0006180c0f7402f8cc600f400b402b803a005c0158067002a00d2015c017003a00f401c916d005600bc99c401d87fe005c00e8067003e008c0818028803b005c00e803d22da151c00681a7101a0a44135826904ce007c0018d3d0da21b64196839b0a420d3a00ece31002e0a4412b8023003e0c3c0018335037600b4067916d07da00ec0d38505007e00741ad82b7069a21cc0bc80c8807f002c867878d0eb61e143f1801f020217ac98380410f96455414c82972532016c057806300b100ee187847b0cc600ac1ad80ba804f03e42b78b6105ca42dca9d8b690846033200fc01f04aa008c125830b002e000c156805101e600ec1e380268043005c00187771d71007e010801f00ce005401bc017006b000c5f2401f803e005c016c003019e00e46654021803e005c011802100ce00a600180568043008c00f80170006332a00fc01700060084016801f00ce00a475c83c51ccd00a6033801700060f244e8401f805a008400b803500520f1400f403580060f24635402d87fe005c01f82d9006a019c01682310037000c00d817307da0fec01b8d3a807f00d40608067004200b400b803f0006013a021c02d05220a74538813301c900fe005873b0f16210400190070ad2006c6c08fff1992324c15e403587fe08c400b803d001638c432c87850f1a1e243f1910f006a0b5c016800b0a5e006c76783ed005606f4797403580060fec0058ee31e4e00d48004021802e008400a800318d60f247ad4021802a00b400b803d0cc645b410892a3000a1b645bd8633004210f201ec003019d00a6001804c803f000c00f8e52804300340538b1e800700a4011800306fa00f2001c02906fa00b4010800b0052008c01f812b023202cc001403f8042005c01480231e1227a41218102804300840148023113d008601083ff00510086014837d0052008c01e802903f2008400b80430052008c78489e9007e090c1208b16804300b400b8043001600a40118015065a38c41eb80210f0a1e44175802900463c244f487930731010e014804306fa0ffc03640438052008c12a824f05ee53a402280e900860152036c0290046095400b824f05ee00b4118800b1c6200843c290e900da00a40118255049e0bdc0168c3d041501b606f8061065e006c01f8f251a0a3b3a035c2f729d200b40f683e90521018619c88c080b702ac057808880b3391c68a8e3e809700540044043856a0dba014c04b0086012c01486690c7a44d400a917f22463f9a02ac6690a2653a4117805506dd00a602580430052012c00a913d00b24fdc083800880b3046402540298052012c00a811900b100a602580430652092c10b83350016012c00a801704aa092c2b482070216003c89e80f903020e8c2f580290c25015e650905a80a30b8c2f8404b802e076c00c40479aa20b4416e8f2680830dfc9ee8082805317ac421884f22aa1f5443382f505ca0c7ca86402596ce209c0124027a022005479440238052008c002802707f60ffc6dd81a706d5008e0148023001600b401383ed07f60ffc02f81fd00d608c42ab87c50d5500a601c854101ea031c9ca85410052005c06780e1059900a60169395002e033c2668c3c804f008c01383ff00724e542a0802d00be0a44063804700520b9c1a08040808f031c013805f00724e541aa8041802e3c4c06740298712005c01680a909e613e40678e0b00ad009e03d802380724e540114021827a433a00ac015026e27fc12a8103002a002c7bc813713fe00849c187772049008680a803d20b602748124015a72a008427880150066100c1f7801b0816009c1c7402180d24e5402380290042010401389a080534e5401c8137005100861f99395003600e4005804b026e008480c8e97017e031481f4021a72a006c1f9804b026e002c01082df201240343fb93ce8097002c7b68f7107ce4f3a023c137009600e49ca89a11132555c16f80468053006c0058fcd0052475411f89110d862a0a025c1370846017c7f2824a808f00e49ca889900422682020c015005d007e16b8e9e803b02d402f80471602002c00e8017185a0294190804b010226bc4d980610082081c8f287990f2e217c423801f0c1d012e616801d002e2c040e9832107ee019200fc3210c26)) (q (ReplayFast.packedGroup 3 0x9a01bc00300c100d6001836a8067000c06a402d800601ea014c00301f1008e00183a28043000c059401f8006284a00ec00316ed00660018304801f000c5c0400d80062dfa004c0150075000e001800780be02e40174003800e00e400380230006002400a80c7002e509c5f24009801a001c024824a800f000c00a80eb001a0014019800700060054007813300121074276400f801e0932006c00d00060054015821500460064016400d8cc60032007c003002a003c12a800901823c7c01a828b006d00360068003002a00ac00e824900420f2c017401d802a005c03485651fca4b1402e800f01f603a4088806f28ba) (q (ReplayFast.packedGroup 2 0x2c002802b0656453400e400580ca000491d87310dfa1c5c195801708f6005400280250c5e00c400d80370cc603c2002c00b002e0054007800d0c9e198c0094003804200ba000c003000a000401a40038006002c004c01f0055000e0058003061e11ec01480330022008a001c00b002e002423d802f0006) (ReplayFast.packedGroup 1 0x38003249a0002001c00300160062001c00b0012002c00b8005001a00b4001400d8002005406540058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34066 : (runProg 6 (evenMask 217) (s34066,get4 s34066 0) p34066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h68 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R (R Z7497 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z887,Z4708,Z887,Z887⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5635 u42 42) u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2849 127),Z6612,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3910,Z7651,Z249⟩,⟨Z1076,(R Z4903 u124 124),Z1076,Z1076⟩,⟨(R u36 Z2250 36),(R (R (R Z5852 u42 42) u106 106) u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3063 127),(R Z6790 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4246 u124 124),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1382,(R (R Z5261 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z6135,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4462 u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5414,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6372 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3465,(R Z7218 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R (R Z7526 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z960,Z4765,Z960,Z960⟩,⟨Z2029,(R Z5730 u124 124),Z2029,Z2029⟩,⟨(R u104 Z2899 104),Z6675,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4022 u42 42) u106 106),Z7761,(R u102 Z291 102)⟩,⟨Z1171,(R Z5125 u124 124),Z1171,Z1171⟩,⟨Z2342,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2342,Z2342⟩,⟨Z3124,(R Z6815 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4292,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1409,Z5302,Z1409,Z1409⟩,⟨(R u113 Z2538 113),(R Z6176 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z7050 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4510,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5488 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R Z7269 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7552 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z985,(R (R Z4792 u42 42) u106 106),Z985,Z985⟩,⟨Z2109,(R Z5750 u124 124),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6726 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,Z7847,(R u79 Z344 79)⟩,⟨Z1274,Z5202,Z1274,Z1274⟩,⟨Z2378,(R Z6019 u68 68),Z2378,Z2378⟩,⟨Z3177,(R Z6859 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z4371 u90 90),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u94 Z1482 94),(R Z5332 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2570 113),(R Z6220 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4632,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1827 36),(R Z5528 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2781,Z6487,Z2781,Z2781⟩,⟨Z3591,(R (R Z7317 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3863,Z7588,(R u36 Z160 36)⟩,⟨Z1038,Z4854,Z1038,Z1038⟩,⟨Z2212,Z5836,Z2212,Z2212⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6754 u68 68) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4186,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1304,(R Z5229 u90 90),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6071,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3222 94),Z6937,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4409 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5371 u124 124),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2634 113),Z6335,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R Z7192 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4662 u42 42) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1899 102),(R (R (R (R Z5570 u42 42) u90 90) u106 106) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2801,Z6562,Z2801,Z2801⟩,⟨Z3641,(R (R Z7409 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,(R (R Z7502 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z922,(R Z4716 u124 124),Z922,Z922⟩,⟨(R u102 Z1975 102),(R Z5648 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2859,Z6623,Z2859,Z2859⟩⟩,⟨⟨(R Z270 u38 38),Z3931,Z7680,(R Z270 u38 38)⟩,⟨Z1095,Z5062,Z1095,Z1095⟩,⟨Z2295,(R Z5871 u124 124),Z2295,Z2295⟩,⟨Z3083,(R (R (R Z6797 u24 24) u68 68) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z486 76),(R Z4258 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1390,(R Z5266 u124 124),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6140,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z7004,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4484,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1645 94),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2701 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,(R Z7229 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7530 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z965,Z4772,Z965,Z965⟩,⟨(R u104 Z2064 104),(R (R Z5734 u42 42) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2914 49),Z6688,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z300,Z4032,Z7768,Z300⟩,⟨(R Z1179 u88 88),(R (R Z5165 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z5984 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3139 63),(R Z6824 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4300,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1428 76),Z5309,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2542 49),(R Z6184 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4528 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),(R (R Z5493 u42 42) u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2753,Z6412,Z2753,Z2753⟩,⟨Z3542,(R Z7286 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7556 u24 24) u88 88),Z88⟩,⟨Z1005,(R (R Z4806 u42 42) u106 106),Z1005,Z1005⟩,⟨Z2128,(R (R Z5818 u42 42) u106 106),Z2128,Z2128⟩,⟨Z2969,(R (R Z6731 u68 68) u82 82),Z2969,Z2969⟩⟩,⟨⟨(R Z375 u40 40),Z4160,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1283 u90 90),Z5207,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2388 102),(R Z6036 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3200 u30 30),(R Z6881 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4378 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,(R Z5337 u90 90),Z1492,Z1492⟩,⟨(R Z2593 u82 82),(R Z6232 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3324,Z7136,Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4642 u124 124),Z758,Z758⟩,⟨(R u36 Z1834 36),(R Z5538 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2788,Z6536,Z2788,Z2788⟩,⟨Z3613,Z7392,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,Z7600,(R u1 Z201 1)⟩,⟨Z1052,Z4858,Z1052,Z1052⟩,⟨Z2219,(R (R Z5840 u42 42) u106 106),Z2219,Z2219⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z6760 u68 68) u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4197 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1314 u30 30),(R Z5234 u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2476 u40 40),Z6091,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4418 u90 90),Z671,Z671⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5395 u124 124),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2647,(R (R Z6350 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3412,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z811,(R (R Z4670 u42 42) u106 106),Z811,Z811⟩,⟨(R u102 Z1906 102),(R Z5576 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),Z6571,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3658,Z7450,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R (R Z7507 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z934,Z4728,Z934,Z934⟩,⟨(R Z2002 u40 40),(R (R Z5680 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6658,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z277 102),Z3978,Z7686,(R u102 Z277 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5081 u42 42) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2304,(R Z5959 u68 68),Z2304,Z2304⟩,⟨Z3087,(R (R (R Z6802 u24 24) u68 68) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z524 15),Z4266,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1395,(R (R Z5293 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2530 113),Z6156,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7028,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4492,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5436 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,(R Z7252 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R (R Z7536 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z970,Z4780,Z970,Z970⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5740,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6713 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4122,Z7790,(R u15 Z320 15)⟩,⟨Z1236,(R (R (R Z5176 u42 42) u106 106) u124 124),Z1236,Z1236⟩,⟨Z2358,(R Z5996 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6828 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4310,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1468 u30 30),(R Z5313 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2546 49),(R Z6196 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R Z5508 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2766,Z6435,Z2766,Z2766⟩,⟨Z3564,(R Z7292 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R (R Z7560 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R (R Z4819 u42 42) u90 90) u106 106),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z2134 u106 106),(R (R Z5822 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2983,(R Z6739 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4168,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1290,Z5217,Z1290,Z1290⟩,⟨(R Z2397 u106 106),Z6044,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3210 94),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1530 94),Z5348,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2608 49),Z6264,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3328,Z7164,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4650 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5560 u90 90),Z1871,Z1871⟩,⟨Z2792,Z6546,Z2792,Z2792⟩,⟨Z3617,(R (R Z7399 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3878,Z7626,(R u65 Z226 65)⟩,⟨Z1063,(R (R Z4885 u42 42) u106 106),Z1063,Z1063⟩,⟨Z2236,(R (R Z5844 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u63 Z3024 63),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4210,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,Z5243,Z1363,Z1363⟩,⟨(R u104 Z2491 104),(R Z6104 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3239 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4438,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5400 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z6362 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3420,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4680,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5591 u42 42) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2824 63),Z6587,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3668,Z7458,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R (R Z7511 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z949,(R Z4754 u90 90),Z949,Z949⟩,⟨(R u104 Z2007 104),Z5704,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2888 104),Z6666,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z287,Z3998,Z7740,Z287⟩,⟨(R Z1153 u24 24),(R (R (R Z5108 u42 42) u90 90) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2338,(R (R Z5964 u68 68) u82 82),Z2338,Z2338⟩,⟨Z3094,(R Z6806 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),Z4284,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,(R (R Z5297 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z6164,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7040 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4500,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5462 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3512,(R Z7260 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R Z7542 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z978,(R Z4785 u90 90),Z978,Z978⟩,⟨(R Z2104 u42 42),(R Z5745 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),(R Z6719 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4134 u90 90),Z7841,(R u79 Z335 79)⟩,⟨Z1254,Z5196,Z1254,Z1254⟩,⟨(R Z2372 u38 38),(R Z6007 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3164 127),(R Z6847 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4352,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u94 Z1478 94),(R (R Z5320 u42 42) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2550 49),(R Z6204 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R Z3316 u124 124),(R (R Z7094 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4624 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1820 36),(R Z5517 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2776 u38 38),Z6455,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3575,(R (R Z7308 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R (R Z7564 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1025,Z4827,Z1025,Z1025⟩,⟨Z2192,Z5828,Z2192,Z2192⟩,⟨(R Z2989 u42 42),(R (R Z6748 u68 68) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z406,Z4176,Z406,Z406⟩,⟨Z1297,(R Z5223 u90 90),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6051,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3216 94),Z6920,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4405 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1540 94),(R (R Z5366 u42 42) u106 106),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2623 113),Z6310,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,(R Z7175 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4656 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5566 u42 42) u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),Z6552,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3632,(R (R Z7405 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,Z7643,(R u65 Z238 65)⟩,⟨Z1071,Z4893,Z1071,Z1071⟩,⟨Z2241,(R (R (R Z5848 u42 42) u106 106) u124 124),Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4230,Z459,Z459⟩,⟨Z1370,(R (R Z5251 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2499,Z6122,Z2499,Z2499⟩,⟨(R u127 Z3248 127),Z6972,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,Z4454,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5405,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2686,(R (R Z6367 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3456,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z875,Z4694,Z875,Z875⟩,⟨(R u102 Z1960 102),(R Z5606 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),Z6596,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3683,(R (R Z7491 u24 24) u88 88),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R (R Z7498 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z888,Z4710,Z888,Z888⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5636 u42 42) u106 106) u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2850 127),Z6615,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z258,Z3911,Z7656,Z258⟩,⟨Z1082,Z5057,Z1082,Z1082⟩,⟨(R u36 Z2259 36),Z5853,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3068 u124 124),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4248 u124 124),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1383,Z5263,Z1383,Z1383⟩,⟨(R u49 Z2518 49),Z6136,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z6996,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R Z4464 u124 124),Z708,Z708⟩,⟨(R Z1629 u30 30),(R Z5415 u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6378 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3467,(R Z7222 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R (R Z7527 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z961,Z4768,Z961,Z961⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5731,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2902 104),Z6679,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4024 u42 42) u106 106),Z7762,(R u102 Z292 102)⟩,⟨Z1174,(R (R Z5141 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2343,(R Z5979 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R Z6817 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4294,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1412,Z5304,Z1412,Z1412⟩,⟨(R u113 Z2539 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4512,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1757 102),(R (R Z5490 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2744 113),Z6402,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R Z7281 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R (R Z7553 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z986,Z4793,Z986,Z986⟩,⟨Z2121,Z5751,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6727 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4144,Z7848,(R u79 Z346 79)⟩,⟨Z1277,Z5204,Z1277,Z1277⟩,⟨(R u102 Z2382 102),(R Z6023 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,(R Z6875 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4372 u90 90),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨(R u94 Z1483 94),(R (R (R Z5333 u42 42) u90 90) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2572 113),(R Z6223 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3321,Z7128,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4634,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1828 36),(R Z5529 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2782 102),Z6490,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3593,(R (R Z7318 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,Z7591,(R Z162 u12 12)⟩,⟨Z1046,Z4855,Z1046,Z1046⟩,⟨Z2214,(R Z5837 u124 124),Z2214,Z2214⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z6755 u68 68) u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R Z5230 u90 90),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6072,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3223 94),(R (R Z6946 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4410 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),Z5372,(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2635 113),Z6336,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z7193 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4663 u42 42) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,Z6563,Z2806,Z2806⟩,⟨Z3642,(R (R Z7410 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R Z7503 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z924,Z4718,Z924,Z924⟩,⟨Z1977,(R Z5650 u124 124),Z1977,Z1977⟩,⟨Z2860,Z6624,Z2860,Z2860⟩⟩,⟨⟨(R Z271 u38 38),Z3943,Z7682,(R Z271 u38 38)⟩,⟨(R u94 Z1110 94),(R (R Z5066 u42 42) u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2300,(R Z5872 u124 124),Z2300,Z2300⟩,⟨Z3084,(R (R (R Z6798 u24 24) u68 68) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u76 Z496 76),(R Z4260 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6148,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z7006,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4486 u42 42) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1657 u88 88),(R Z5427 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2705 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3493,(R Z7233 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R (R Z7531 u24 24) u88 88),Z35⟩,⟨Z966,Z4773,Z966,Z966⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5735 u42 42) u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2920 49),Z6691,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4034,Z7787,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z5173 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R Z5990 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R Z6825 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4304,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1437 76),(R Z5310 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2543 49),(R Z6186 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4530,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z5498,Z1783,Z1783⟩,⟨Z2755,Z6418,Z2755,Z2755⟩,⟨Z3553,(R Z7288 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7557 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4813 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5819 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2972,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4162 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R Z5208 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2389 102),Z6040,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3201 u30 30),(R Z6882 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4390 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5341,Z1499,Z1499⟩,⟨Z2594,(R (R Z6238 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3325,Z7140,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4644 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1838 36),(R Z5539 u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2789 102),Z6538,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3614,Z7394,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,Z7602,(R u1 Z213 1)⟩,⟨Z1053,(R (R Z4876 u42 42) u106 106),Z1053,Z1053⟩,⟨Z2223,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2223,Z2223⟩,⟨Z3018,(R (R Z6761 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨Z2477,Z6095,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z686,(R Z4420 u90 90),Z686,Z686⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R Z5397 u42 42) u106 106),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨Z2654,(R (R Z6354 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3415,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4672 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z5581 u90 90),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6572,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,Z7451,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R (R Z7508 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z935,(R Z4730 u124 124),Z935,Z935⟩,⟨Z2003,(R (R Z5689 u42 42) u106 106),Z2003,Z2003⟩,⟨(R (R Z2884 u24 24) u40 40),Z6659,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3982,Z7687,(R u102 Z282 102)⟩,⟨Z1129,(R (R Z5095 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2318,(R Z5960 u68 68),Z2318,Z2318⟩,⟨Z3091,(R (R (R Z6803 u24 24) u68 68) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z525 15),Z4268,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1396,(R (R Z5294 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u113 Z2531 113),Z6159,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7030,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,Z4494,Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5441 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3500,(R Z7254 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R (R Z7537 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z972,Z4781,Z972,Z972⟩,⟨Z2083,(R Z5741 u124 124),Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4124,Z7794,(R u79 Z328 79)⟩,⟨Z1241,(R (R Z5177 u42 42) u106 106),Z1241,Z1241⟩,⟨Z2364,(R Z5999 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z6843 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4312,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1469 u30 30),Z5314,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2547 49),(R Z6199 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4539,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),(R Z5509 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,Z6436,Z2768,Z2768⟩,⟨Z3566,(R (R Z7293 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R (R Z7561 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4820 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2135,Z5823,Z2135,Z2135⟩,⟨(R Z2986 u42 42),(R Z6743 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 Z383 104),Z4170,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1291,Z5218,Z1291,Z1291⟩,⟨Z2401,(R (R Z6046 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u94 Z3212 94),(R Z6907 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4400 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1534 94),(R Z5350 u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2610 49),Z6287,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4652 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,(R Z5562 u90 90),Z1885,Z1885⟩,⟨(R u102 Z2793 102),Z6547,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R (R Z7401 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,Z7627,(R u65 Z232 65)⟩,⟨Z1064,(R (R Z4886 u42 42) u106 106),Z1064,Z1064⟩,⟨Z2237,(R (R (R Z5845 u42 42) u106 106) u124 124),Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R Z6767 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4224,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R Z5245 u124 124),Z1364,Z1364⟩,⟨Z2492,(R (R Z6114 u24 24) u88 88),Z2492,Z2492⟩,⟨(R u63 Z3241 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4442 u42 42) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5401 u42 42) u106 106) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2666 36),(R (R Z6363 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3451,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4684,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5601 u42 42) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,Z7459,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R (R Z7522 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z950,Z4757,Z950,Z950⟩,⟨(R u104 Z2009 104),(R (R Z5725 u42 42) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2891 104),Z6667,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u102 Z288 102),Z4002,Z7745,(R u102 Z288 102)⟩,⟨(R Z1154 u24 24),(R Z5111 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2339,(R Z5967 u68 68),Z2339,Z2339⟩,⟨Z3095,(R Z6808 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4286 u42 42) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1403,Z5299,Z1403,Z1403⟩,⟨(R u113 Z2535 113),Z6166,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z7043 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4504,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5481 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3514,(R Z7262 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R (R Z7543 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z979,Z4786,Z979,Z979⟩,⟨(R Z2105 u42 42),Z5747,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),(R Z6721 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4136 u90 90),Z7843,(R u79 Z340 79)⟩,⟨Z1259,Z5197,Z1259,Z1259⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6011 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6851 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4360,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u94 Z1479 94),Z5323,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2551 49),(R Z6212 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7097,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4626,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1821 36),(R Z5518 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2777 u38 38),Z6460,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3578,(R (R Z7310 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R (R Z7565 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1031,(R Z4836 u124 124),Z1031,Z1031⟩,⟨Z2193,Z5829,Z2193,Z2193⟩,⟨(R Z2990 u42 42),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4180,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R Z5224 u90 90),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6062,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3218 94),Z6929,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4406 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1541 94),Z5367,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2624 113),Z6311,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z7176 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4658 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5567 u42 42) u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2797,Z6555,Z2797,Z2797⟩,⟨Z3635,(R (R Z7406 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,Z7647,(R u65 Z239 65)⟩,⟨Z1072,Z4898,Z1072,Z1072⟩,⟨Z2242,(R (R Z5849 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3057 127),(R Z6783 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,Z4240,Z465,Z465⟩,⟨Z1371,Z5252,Z1371,Z1371⟩,⟨Z2503,Z6130,Z2503,Z2503⟩,⟨(R u127 Z3249 127),Z6973,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4456,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5406 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6368 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3458,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z878,Z4696,Z878,Z878⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5607,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3684,(R (R Z7493 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R (R Z7499 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z889,Z4712,Z889,Z889⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5637 u42 42) u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2852 127),Z6619,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,(R Z3919 u90 90),Z7658,Z261⟩,⟨Z1083,(R Z5059 u90 90),Z1083,Z1083⟩,⟨(R u76 Z2275 76),Z5861,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3074,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R Z484 u42 42),Z4250,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,Z5264,Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6138,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4470,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5418 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6380 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3488,(R Z7224 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R (R Z7528 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z962,(R Z4770 u90 90),Z962,Z962⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5732 u42 42) u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2907 u88 88),Z6683,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z293 102),Z4026,Z7766,(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),Z5144,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R Z5982 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R Z6819 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4296,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,Z5307,Z1425,Z1425⟩,⟨(R u113 Z2540 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4522,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5491 u42 42) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3538,(R Z7284 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R (R Z7554 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z990,Z4795,Z990,Z990⟩,⟨Z2122,(R Z5752 u124 124),Z2122,Z2122⟩,⟨Z2961,(R Z6728 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z349,Z4146,Z7850,Z349⟩,⟨Z1280,Z5205,Z1280,Z1280⟩,⟨(R u102 Z2383 102),(R Z6028 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,(R Z6876 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R Z4374 u90 90),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1490,(R Z5334 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2573 113),(R Z6227 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3322,Z7132,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),Z4636,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1832 36),(R Z5534 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2783,Z6534,Z2783,Z2783⟩,⟨Z3595,(R (R Z7319 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z7594,Z194⟩,⟨Z1048,Z4856,Z1048,Z1048⟩,⟨Z2217,(R (R Z5838 u42 42) u106 106),Z2217,Z2217⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z6756 u68 68) u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1310 u30 30),(R Z5231 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3224,(R (R Z6947 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),(R Z4411 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5390 u42 42) u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2636 113),Z6343,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z7194 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4664 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1901 102),(R Z5573 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2808 63),Z6566,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,Z7444,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R (R Z7504 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z925,Z4720,Z925,Z925⟩,⟨(R Z1999 u40 40),(R Z5652 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2880 u40 40),Z6628,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3959,Z7684,(R Z272 u38 38)⟩,⟨(R u94 Z1111 94),Z5070,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2302,Z5902,Z2302,Z2302⟩,⟨Z3085,(R (R (R Z6800 u24 24) u68 68) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4262,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,(R (R Z5285 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z6151,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z7007,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4488 u42 42) u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1659,(R Z5428 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z7235 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R (R Z7534 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z967,(R (R Z4777 u42 42) u106 106),Z967,Z967⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5736 u42 42) u106 106) u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2921 49),Z6695,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4036,Z7788,(R u15 Z309 15)⟩,⟨Z1181,(R (R Z5174 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2351,(R Z5991 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R Z6826 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4306 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5311,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2544 49),(R Z6188 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4534,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,(R Z5504 u124 124),Z1791,Z1791⟩,⟨Z2762,Z6428,Z2762,Z2762⟩,⟨Z3560,(R Z7290 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R (R Z7558 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4815 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z5820 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2976,(R Z6735 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4164 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),Z5211,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2390,Z6042,Z2390,Z2390⟩,⟨(R Z3203 u30 30),(R Z6884 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4392 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1528 94),Z5344,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2597 49),Z6248,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),Z4646,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5541 u90 90),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2790,Z6539,Z2790,Z2790⟩,⟨Z3615,Z7395,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,Z7604,(R u65 Z221 65)⟩,⟨Z1057,(R (R Z4883 u42 42) u106 106),Z1057,Z1057⟩,⟨Z2224,(R (R Z5842 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u63 Z3019 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4199 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6096,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4422,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5398 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2660,(R (R Z6355 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3417,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4676,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5583 u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2820 63),Z6578,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,Z7452,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R (R Z7509 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z941,(R Z4732 u124 124),Z941,Z941⟩,⟨(R u104 Z2004 104),(R (R Z5690 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6660,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z283 102),Z3986,Z7736,(R u102 Z283 102)⟩,⟨(R Z1150 u24 24),(R Z5102 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2319,(R (R Z5962 u68 68) u82 82),Z2319,Z2319⟩,⟨Z3092,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z529 15),Z4270,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1398,(R (R Z5295 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u113 Z2532 113),Z6162,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z7034,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4496,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5447 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R Z7255 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R (R Z7538 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z973,(R Z4782 u124 124),Z973,Z973⟩,⟨Z2096,Z5742,Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z6715 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4126,Z7795,(R u79 Z331 79)⟩,⟨Z1242,(R Z5194 u90 90),Z1242,Z1242⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6000 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6845 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4342 u42 42) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1470 u30 30),Z5315,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6200 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4550,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R Z5510 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2771,Z6439,Z2771,Z2771⟩,⟨Z3572,Z7304,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R (R Z7562 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4822 u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨Z2987,(R Z6745 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u104 Z394 104),Z4172,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1292,Z5219,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3213 94),(R Z6908 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4402 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1535 94),Z5352,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2621 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4653 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1886,(R Z5563 u90 90),Z1886,Z1886⟩,⟨Z2794,Z6548,Z2794,Z2794⟩,⟨Z3619,(R (R Z7402 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,Z7629,(R u65 Z233 65)⟩,⟨Z1065,(R (R (R Z4887 u42 42) u106 106) u124 124),Z1065,Z1065⟩,⟨Z2238,(R (R Z5846 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u63 Z3036 63),(R Z6776 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4226 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,Z5246,Z1366,Z1366⟩,⟨(R u104 Z2497 104),(R (R Z6116 u24 24) u88 88),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3244 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4444 u42 42) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5402 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2667 36),(R (R Z6364 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3452,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4688 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),Z5604,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2834 127),Z6591,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,Z7465,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7523 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z951,(R (R Z4761 u42 42) u106 106),Z951,Z951⟩,⟨(R u104 Z2010 104),Z5727,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2896,Z6668,Z2896,Z2896⟩⟩,⟨⟨(R u102 Z289 102),Z4006,Z7759,(R u102 Z289 102)⟩,⟨Z1167,(R Z5112 u90 90),Z1167,Z1167⟩,⟨Z2340,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2340,Z2340⟩,⟨Z3096,(R Z6809 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4288 u42 42) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1405,Z5300,Z1405,Z1405⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R Z7044 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4506 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7263 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R (R Z7544 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z980,Z4787,Z980,Z980⟩,⟨(R Z2107 u42 42),(R Z5748 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6722 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,Z7845,(R u79 Z341 79)⟩,⟨Z1260,Z5200,Z1260,Z1260⟩,⟨(R u102 Z2376 102),(R Z6015 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3166 127),(R Z6854 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4364 u124 124),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u94 Z1480 94),(R Z5327 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2568 113),(R Z6216 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7098,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),(R Z5520 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2778 u38 38),Z6472,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,(R (R Z7315 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R (R Z7566 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1032,(R (R Z4842 u42 42) u106 106),Z1032,Z1032⟩,⟨Z2197,(R Z5833 u124 124),Z2197,Z2197⟩,⟨(R Z2991 u42 42),(R (R Z6751 u68 68) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4182 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,(R Z5227 u90 90),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6063,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),(R (R Z6932 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4407 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1542 94),Z5369,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2632 113),Z6316,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z7185 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4660 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5568 u42 42) u90 90) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2798 102),Z6556,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3637,(R (R Z7407 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z244,Z3886,Z7649,Z244⟩,⟨Z1074,(R Z4899 u124 124),Z1074,Z1074⟩,⟨(R u36 Z2247 36),(R (R (R Z5850 u42 42) u106 106) u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3061 127),(R Z6784 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z476,Z4242,Z476,Z476⟩,⟨Z1375,Z5254,Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z6131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6977,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,Z4458,Z704,Z704⟩,⟨Z1606,Z5412,Z1606,Z1606⟩,⟨(R Z2695 u124 124),(R (R Z6370 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3460,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z885,Z4700,Z885,Z885⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5625 u42 42) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,(R (R Z7495 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R (R Z7500 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z917,(R Z4714 u124 124),Z917,Z917⟩,⟨(R u102 Z1969 102),Z5640,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,Z6622,Z2855,Z2855⟩⟩,⟨⟨(R Z269 u38 38),Z3927,Z7679,(R Z269 u38 38)⟩,⟨Z1086,Z5060,Z1086,Z1086⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5869 u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3075,(R (R (R Z6796 u24 24) u68 68) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4252,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1389,Z5265,Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6139,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6999,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4482,Z710,Z710⟩,⟨(R u94 Z1644 94),(R Z5420 u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2700,(R (R Z6382 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3489,(R Z7228 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z7529 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z964,Z4771,Z964,Z964⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5733 u42 42) u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2912,Z6684,Z2912,Z2912⟩⟩,⟨⟨Z294,Z4030,Z7767,Z294⟩,⟨(R Z1177 u88 88),(R Z5146 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z5983 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3137 63),(R Z6820 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4298,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1426 76),(R Z5308 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2541,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4526 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R (R (R Z5492 u42 42) u106 106) u124 124),Z1765,Z1765⟩,⟨Z2750,Z6411,Z2750,Z2750⟩,⟨Z3540,(R Z7285 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3828,(R (R Z7555 u24 24) u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z995 u24 24),(R Z4797 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2125,(R (R Z5817 u42 42) u106 106),Z2125,Z2125⟩,⟨Z2965,(R Z6729 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4158,Z7852,Z353⟩,⟨(R Z1282 u90 90),(R Z5206 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2384,(R Z6035 u82 82),Z2384,Z2384⟩,⟨(R Z3199 u30 30),(R Z6877 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z618,(R Z4376 u90 90),Z618,Z618⟩,⟨Z1491,(R Z5336 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2575 113),(R Z6228 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,Z7134,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4640,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1833 36),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 Z2787 102),Z6535,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,Z7340,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,Z7596,(R u1 Z200 1)⟩,⟨Z1051,(R Z4857 u124 124),Z1051,Z1051⟩,⟨Z2218,(R (R Z5839 u42 42) u106 106),Z2218,Z2218⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6759 u68 68) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4192,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1311 u30 30),(R Z5232 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2475 u40 40),Z6087,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3233 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4412 u90 90),Z669,Z669⟩,⟨(R u94 Z1550 94),Z5391,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2645,Z6344,Z2645,Z2645⟩,⟨Z3399,(R Z7198 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1905 102),(R Z5574 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6568,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3656,Z7448,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R Z7506 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z926,(R Z4724 u124 124),Z926,Z926⟩,⟨(R Z2001 u40 40),Z5660,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6656,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3971,Z7685,(R Z273 u38 38)⟩,⟨(R u94 Z1122 94),(R Z5071 u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2303,(R Z5954 u68 68),Z2303,Z2303⟩,⟨Z3086,(R (R (R Z6801 u24 24) u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z512,Z4264,Z512,Z512⟩,⟨Z1394,(R Z5290 u124 124),Z1394,Z1394⟩,⟨(R u113 Z2529 113),Z6155,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z7013,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4490,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z7248 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R Z7535 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z969,Z4779,Z969,Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2926 49),Z6703,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4046,Z7789,(R u15 Z314 15)⟩,⟨Z1235,(R (R Z5175 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2352,(R Z5992 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z6827 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4308 u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1447,(R Z5312 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z6195 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4537,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z5507,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z6432,Z2764,Z2764⟩,⟨Z3563,(R Z7291 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R (R Z7559 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4818 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z5821 u42 42) u106 106) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2978,(R Z6738 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4166,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1287,(R (R Z5215 u42 42) u106 106),Z1287,Z1287⟩,⟨(R u102 Z2394 102),Z6043,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3208,(R (R Z6887 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4395 u42 42) u90 90) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1529 94),(R (R Z5345 u42 42) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2598 49),Z6255,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7144,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z4648,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R (R Z5559 u42 42) u90 90) u106 106),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u102 Z2791 102),Z6540,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3616,(R (R Z7398 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3876,Z7624,(R u65 Z225 65)⟩,⟨Z1058,(R (R Z4884 u42 42) u106 106),Z1058,Z1058⟩,⟨Z2229,(R (R Z5843 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R Z6764 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1361,Z5241,Z1361,Z1361⟩,⟨(R Z2479 u40 40),(R Z6103 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4426,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5399 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),(R (R Z6361 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3418,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4678,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5585 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2823 63),Z6580,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3666,Z7456,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R (R Z7510 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z948,Z4751,Z948,Z948⟩,⟨(R u104 Z2006 104),(R (R Z5692 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2886,Z6663,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z286 102),(R Z3994 u90 90),Z7739,(R u102 Z286 102)⟩,⟨(R Z1151 u24 24),(R Z5104 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2327,(R (R Z5963 u68 68) u82 82),Z2327,Z2327⟩,⟨Z3093,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z530 15),Z4282,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1399,(R (R (R Z5296 u42 42) u106 106) u124 124),Z1399,Z1399⟩,⟨(R u113 Z2533 113),Z6163,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4498,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5457 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,(R Z7256 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R (R Z7541 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z974,Z4783,Z974,Z974⟩,⟨Z2102,Z5744,Z2102,Z2102⟩,⟨(R u113 Z2946 113),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4128,Z7816,(R u79 Z334 79)⟩,⟨Z1248,Z5195,Z1248,Z1248⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6006 u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6846 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4344 u42 42) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1471 u30 30),Z5316,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2549 49),(R Z6203 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4622 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6442,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3574,(R (R Z7307 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R Z7563 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1023,(R Z4823 u90 90),Z1023,Z1023⟩,⟨Z2191,(R Z5826 u124 124),Z2191,Z2191⟩,⟨(R Z2988 u42 42),(R Z6747 u68 68),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4174,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1296,(R Z5222 u90 90),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6048 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R Z6913 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4404 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1536 94),(R (R Z5356 u42 42) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4654 u42 42) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1892 u38 38),(R Z5565 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2795 102),Z6551,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3620,(R (R Z7403 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,Z7631,(R u65 Z237 65)⟩,⟨Z1070,(R (R Z4888 u42 42) u106 106),Z1070,Z1070⟩,⟨Z2240,(R (R Z5847 u42 42) u106 106),Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R Z6777 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,(R (R Z4228 u42 42) u106 106),Z455,Z455⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨(R u104 Z2498 104),Z6118,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3247 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4452,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5404,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2680,(R (R Z6366 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3455,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4692,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),Z5605,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),Z6595,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3682,(R (R Z7489 u24 24) u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7525 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z952,Z4764,Z952,Z952⟩,⟨(R u104 Z2013 104),Z5729,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2897 104),Z6672,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z290,Z4018,Z7760,Z290⟩,⟨Z1168,Z5116,Z1168,Z1168⟩,⟨Z2341,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2341,Z2341⟩,⟨Z3097,(R Z6813 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4290,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1407,(R Z5301 u124 124),Z1407,Z1407⟩,⟨(R u113 Z2537 113),(R Z6172 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z7048 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4508 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,(R Z7264 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R (R Z7545 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z984,Z4788,Z984,Z984⟩,⟨(R Z2108 u42 42),Z5749,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),(R Z6723 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4140,Z7846,(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5201 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2377,(R Z6016 u68 68),Z2377,Z2377⟩,⟨Z3175,(R Z6855 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z614 76),(R Z4369 u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u94 Z1481 94),(R Z5329 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2569 113),(R Z6219 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,Z7102,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z4630,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1826 36),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2779 u38 38),Z6483,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3589,(R (R Z7316 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3862,Z7568,(R Z139 u68 68)⟩,⟨Z1037,(R (R Z4852 u42 42) u106 106),Z1037,Z1037⟩,⟨Z2209,Z5834,Z2209,Z2209⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6752 u68 68) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4184 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1303,(R (R (R Z5228 u42 42) u90 90) u106 106),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3221 94),Z6936,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4408 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1546 94),Z5370,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2633 113),Z6319,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4661 u42 42) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1897,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1897,Z1897⟩,⟨(R u102 Z2799 102),Z6559,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3639,(R (R Z7408 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,Z3895,Z7650,Z247⟩,⟨Z1075,Z4900,Z1075,Z1075⟩,⟨Z2248,(R (R Z5851 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u127 Z3062 127),(R Z6788 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4244,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1376,Z5255,Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z6132,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6979,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4460,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5413 u124 124),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2696 u100 100),(R (R Z6371 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3464,(R Z7217 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z886,Z4706,Z886,Z886⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5634 u42 42) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2847 127),Z6611,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R (R Z7496 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34066 ok34066)
