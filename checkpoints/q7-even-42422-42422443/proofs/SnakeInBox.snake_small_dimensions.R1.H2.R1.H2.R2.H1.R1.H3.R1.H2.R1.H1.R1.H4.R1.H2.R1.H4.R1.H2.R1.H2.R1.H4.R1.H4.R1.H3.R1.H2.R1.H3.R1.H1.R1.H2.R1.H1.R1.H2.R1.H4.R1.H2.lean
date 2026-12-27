import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s30499 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211625) (lf 846770192460890148) (lf 155653)) (node (lf 64324987412517) (lf 1008926174237950042) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 9150566944242804670516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 846774592856358962) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 9002812839971183280166) (lf 14161207443)) (node (lf 136902151184565) (lf 8265060165114212745244) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608357357895706) (lf 8265069198701746569292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 1044943972181205062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12684861589) (lf 918841538044854318) (lf 8560262125584258891826) (lf 12684861589)) (node (lf 1135011022429913244) (lf 981896874993221672) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6510321697) (lf 9298240000213807661152) (lf 6510321697) (lf 6510321697)) (node (lf 2023647) (lf 127550328438792) (lf 2023647) (lf 2023647))) (node (node (lf 57727112224777) (lf 1008908582051905594) (lf 8560280149878373056580) (lf 57727112224777)) (node (lf 860249) (lf 112155823800364) (lf 860249) (lf 860249)) (node (lf 136905372803303) (lf 1004421474092253204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522863) (lf 1098999263142838280) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335443) (lf 3252619) (lf 891813885987192868) (lf 1335443)) (node (lf 103916265447573) (lf 1135039058432458864) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076821) (lf 981884780365381686) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028021) (lf 860290895269298232) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 113260637044776) (lf 7305793449980110340134) (lf 1237015)) (node (lf 138001394393243) (lf 9150593952646429409308) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 9150593979034708475980) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1044950575089516626) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 1135014320159031342) (lf 8560181064089500958776) (lf 1269911)) (node (lf 11806492703664705568800) (lf 1008926169741606952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876163) (lf 122605478772744) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 882798990016725000) (lf 17249050873) (lf 17249050873))) (node (node (lf 1053937981793255562) (lf 981891934036115520) (lf 9002956974950468698186) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 1117010363385823276) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 107764957872164) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 747678909252026388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 972885277557686308) (lf 13355901063)) (node (lf 93696104730989123407855654) (lf 837755296490553372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 1008908577555513402) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 945860937725395004) (lf 16712130743) (lf 16712130743))) (node (node (lf 14496743572) (lf 100066497314860) (lf 9002812842170206535722) (lf 14496743572)) (node (lf 68723570860085) (lf 136347495268392) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 9298140911126400680014) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 1044956066809110620) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1466531) (lf 1008913530995081268) (lf 7969885255928744820796) (lf 1466531)) (node (lf 46734412128261) (lf 864790088797028396) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 115461539381256) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 945857082320945160) (lf 3211529) (lf 3211529))) (node (node (lf 16040452267) (lf 1008918479804039244) (lf 16040452267) (lf 16040452267)) (node (lf 59929625468997) (lf 9297996778346138517550) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 860285396503117862) (lf 7449927727) (lf 7449927727)) (node (lf 3244363) (lf 7305793440084505690132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1286277) (lf 819744752848519196) (lf 120953527566372) (lf 1286277)) (node (lf 35737953558569) (lf 819740899725983772) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 8855365002464456196160) (lf 6510288983) (lf 6510288983)) (node (lf 113643491687329514818043960) (lf 945863680263340100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111115) (lf 123156241842220) (lf 8560262121186212380714) (lf 14698111115)) (node (lf 95509714816837451367415836) (lf 1080963973643681832) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135030266232520908) (lf 1135043453861691476) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007727) (lf 882786895388639240) (lf 1007727) (lf 1007727))) (node (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 7748524331441874059332) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 864793387331960876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 1044942872669356040) (lf 3178789) (lf 3178789))) (node (node (lf 100617462112403) (lf 1135020366734786638) (lf 100617462112403) (lf 100617462112403)) (node (lf 647245) (lf 9298023803242437673012) (lf 647245) (lf 647245)) (node (lf 13577380161132323242088) (lf 860285396771553322) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 9002983966861419020308) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 972870983906312228) (lf 1106053)) (node (lf 33538661720085) (lf 1080983764853276739) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 9298167918430513791028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 909832140035276850) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 7969822193439333613606) (lf 1220629)) (node (lf 1531963) (lf 981870486714220572) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 963882476215369804) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 1004423676739420234) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282651873428) (lf 95663149309998) (lf 7231970454783723536440) (lf 990895282651873428)) (node (lf 516155) (lf 113255335444520) (lf 516155) (lf 516155)) (node (lf 123709958095064) (lf 105014501302310) (lf 123709958095064) (lf 123709958095064)) (node (lf 9445859000902036996286) (lf 828753594659684360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 32438747504683) (lf 1116994973108994106) (lf 9003056050843736145988) (lf 32438747504683)) (node (lf 50033081294923) (lf 1135019264605519916) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582820) (lf 1044940126843371540) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375413) (lf 801722100888141844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1044936275599491108) (lf 1409359877)) (node (lf 846777897163571348) (lf 810733698323644444) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327672045637) (lf 8265105215404137693238) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513076) (lf 972882535221231672) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1499287) (lf 119857706909736) (lf 9002893904764476096550) (lf 1499287)) (node (lf 7010609527555859234970) (lf 95660598984744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 981897974504915022) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 115455969452114) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826967) (lf 878304193998700596) (lf 8560262128882793775160) (lf 1826967)) (node (lf 1153027620231151800) (lf 1117024657037197352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 105014500835336) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 990885382684229640) (lf 17249018097) (lf 17249018097))) (node (node (lf 59926403964965) (lf 1080971125838446656) (lf 8560280157574954451026) (lf 59926403964965)) (node (lf 8634058123378647646346) (lf 1135026961187029036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930605) (lf 122609103093796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375425) (lf 6936777493816350752788) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3441023) (lf 1098986069003108388) (lf 1138699)) (node (lf 135802102669491) (lf 85767544471580) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 8265123232001670463546) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 990896933999181884) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 105564055535660) (lf 8560118005998136262698) (lf 1269787)) (node (lf 35738221977645) (lf 837768490630152232) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718491165) (lf 9150666037728258162766) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224522429) (lf 122610311331932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414894044227608610) (lf 1135014320561684532) (lf 8117477222917199183932) (lf 88255274414894044227608610)) (node (lf 112163408068740) (lf 1080962874132037676) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852564549) (lf 120952655151112) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 101162317971464) (lf 3178773) (lf 3178773))) (node (node (lf 1974447) (lf 1135019267223158860) (lf 1974447) (lf 1974447)) (node (lf 14832738501) (lf 1116988373153251374) (lf 14832738501) (lf 14832738501)) (node (lf 16175194319) (lf 882796792805621798) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 8560172037099036901396) (lf 3162451) (lf 3162451)))) (node (node (node (lf 3154239499) (lf 864780749122306076) (lf 134148204101668) (lf 3154239499)) (node (lf 66524816023605) (lf 8264979100320919928860) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 1135012667535818816) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554777) (lf 1004421477313478724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025429) (lf 136350381572140) (lf 990885383758381098) (lf 33537051025429)) (node (lf 139101174472891) (lf 102260219002920) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135030266232406172) (lf 9298140915524447191126) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 909407) (lf 81371108376584) (lf 909407) (lf 909407))) (node (node (lf 1035927981531652258) (lf 1135007172595253302) (lf 891820485607211076) (lf 1035927981531652258)) (node (lf 7047012421) (lf 1008908577555300396) (lf 7047012421) (lf 7047012421)) (node (lf 16577781959) (lf 846758100181942292) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 972886377069330440) (lf 3309861) (lf 3309861))) (node (node (lf 133603213631667) (lf 119859854393428) (lf 133603213631667) (lf 133603213631667)) (node (lf 925775) (lf 9150503893848021368884) (lf 925775) (lf 925775)) (node (lf 1990771) (lf 882798991828877354) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 9003056024455457079316) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 846774590507466788) (lf 1597573)) (node (lf 93091568025198314593337380) (lf 1135026965952036954) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 7527136373262611120182) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329169461) (lf 972882534818578482) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 98966985670696) (lf 9002839861568947552294) (lf 10182981059645083369476)) (node (lf 32439015923739) (lf 8043744272225569259548) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 8043744298613848326220) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 111057922941002) (lf 2056315) (lf 2056315))) (node (node (lf 516129) (lf 981891932828155950) (lf 7748515317645549535288) (lf 516129)) (node (lf 1564859) (lf 119852807913512) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 105015977697340) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 972868784883023880) (lf 8658067553) (lf 8658067553))) (node (node (lf 58827831894059) (lf 918839888039215168) (lf 8560235114981610897478) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 1135020364117164076) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 81371108990996) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 945837291111481364) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 972880879511109668) (lf 4630814725)) (node (lf 1098981675319574676) (lf 85767544438812) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762974726248130400632900) (lf 9150593966940080570422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135043461982748852) (lf 990893079467360312) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12282159239) (lf 131954482479144) (lf 8560280133385698639910) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 105557411594280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 8043744299713359953998) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 1004423677678944344) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092321) (lf 918841538447507508) (lf 9003056044246666379320) (lf 6510092321)) (node (lf 680003) (lf 837765192095219756) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 105015708942344) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 882803388063301640) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351139265865949226) (lf 1135014321366990912) (lf 9003056058540317540434) (lf 1351139265865949226)) (node (lf 6241755211) (lf 1135039055815114796) (lf 6241755211) (lf 6241755211)) (node (lf 110016824881924623630630956) (lf 120959097602084) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506497) (lf 8560090972305744085012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1269899) (lf 107212853018652) (lf 111057922768932) (lf 1269899)) (node (lf 9076653869361651925158) (lf 1116978477548273692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 8265060184905422045248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122617) (lf 1044938474623066172) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107389979) (lf 112163272884268) (lf 8560136020396645777450) (lf 6107389979)) (node (lf 68723839311917) (lf 1008905279020367912) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890977949) (lf 1080981565829988436) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 127558314983528) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 878307492667850806) (lf 8560262131081817030716) (lf 1368103)) (node (lf 1630279) (lf 864791188308672556) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 127558314950664) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 972880879511109640) (lf 3326229) (lf 3326229))) (node (node (lf 32439284441139) (lf 981897979403911246) (lf 32439284441139) (lf 32439284441139)) (node (lf 7449731147) (lf 819754093865517108) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 972882534013272102) (lf 16040911055) (lf 16040911055)) (node (lf 3342675) (lf 8117459186528457113620) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5570207763) (lf 89620667334684) (lf 7231889380094826070054) (lf 5570207763)) (node (lf 11511308769138242388008) (lf 7896071240443822080028) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101272279) (lf 9298122889031309770816) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 1044942872669577284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164982626875818004) (lf 810743601377476654) (lf 7231952437086679138354) (lf 10478164982626875818004)) (node (lf 106115557138589) (lf 927847081589604392) (lf 106115557138589) (lf 106115557138589)) (node (lf 778327) (lf 9150666042126304673878) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 97859890610184) (lf 2105583) (lf 2105583))) (node (node (lf 31338833174565) (lf 918836589504331834) (lf 9002920942854914785348) (lf 31338833174565)) (node (lf 581641) (lf 927847081589604396) (lf 581641) (lf 581641)) (node (lf 8121032807) (lf 891817739512496148) (lf 8121032807) (lf 8121032807)) (node (lf 3162411) (lf 111057922768904) (lf 3162411) (lf 3162411))) (node (node (lf 8929061900174174208146) (lf 136352529055828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7584096333) (lf 981883680853753908) (lf 7584096333) (lf 7584096333)) (node (lf 8255332403) (lf 990896932791222314) (lf 8255332403) (lf 8255332403)) (node (lf 3440993) (lf 846767993437601828) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 1044932977064558628) (lf 1597575)) (node (lf 134702591025331) (lf 1117015865977405536) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 7896125297933001785398) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 1044932977064927282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312389) (lf 102265520603176) (lf 8117414160427787976742) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 8265123215508996046876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 9298122895628379537484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 1004421478253002834) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 1080971124630487086) (lf 9002893914660080746552) (lf 778267)) (node (lf 11806208975238779568160) (lf 138546787287080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 127556167467103) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 1098969576328445960) (lf 8658034753) (lf 8658034753))) (node (node (lf 90068884532266470469812234) (lf 105564055699520) (lf 9003002008747719229510) (lf 90068884532266470469812234)) (node (lf 113813212455051) (lf 136347495596076) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 105015306240036) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 1098959680723779604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1098981670956531748) (lf 1105927)) (node (lf 31339772796951) (lf 1134992876326158364) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 9150449853951027707962) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 882810542942093372) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860629) (lf 95668450738220) (lf 1098969576329019430) (lf 14563860629)) (node (lf 35738222026781) (lf 117653515894824) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057749) (lf 9298122896727891165262) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 118760074477656) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 352291) (lf 963877534721294388) (lf 8117450201319434911804) (lf 352291)) (node (lf 1728707) (lf 1008901980485435436) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 122608700391432) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1098976173398310920) (lf 3219847) (lf 3219847))) (node (node (lf 61026049810471) (lf 112163272949836) (lf 1098999263142969436) (lf 61026049810471)) (node (lf 59929625469003) (lf 810743596075876398) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623227781164) (lf 12818677796) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3260741) (lf 9002839851673342902292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624369291) (lf 783715955829489692) (lf 1044953867785797668) (lf 13624369291)) (node (lf 1515577) (lf 6715425576528734748700) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 927847081992372288) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 891820484734795844) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698127515) (lf 117658683621420) (lf 8560172049193664806954) (lf 14698127515)) (node (lf 68723570810909) (lf 864791188308672552) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218701) (lf 1080987063388209236) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056891) (lf 134153237332076) (lf 1056891) (lf 1056891))) (node (node (lf 56628540153895) (lf 963877534855512118) (lf 990895279363031100) (lf 56628540153895)) (node (lf 127008023044231) (lf 963870381587218476) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 134148203995144) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 891820483057057800) (lf 3522845) (lf 3522845))) (node (node (lf 92487031319406406334308386) (lf 1080977171206242382) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 122059683872966) (lf 9297996781644673400884) (lf 122059683872966) (lf 122059683872966)) (node (lf 1974385) (lf 1044940128051331110) (lf 1974385) (lf 1974385)) (node (lf 3408215) (lf 9002920916466635718676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10403094675) (lf 981891931620196380) (lf 9002776811174164250662) (lf 10403094675)) (node (lf 12953526455) (lf 9298023790048298139676) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 9298167925027583557696) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 1098986074036666436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020239958036) (lf 837765199141748782) (lf 882803390747803698) (lf 10478164998020239958036)) (node (lf 864795044787683484) (lf 1116998268757737512) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827031) (lf 9298167939321234718810) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 108856349065224) (lf 2056431) (lf 2056431))) (node (node (lf 57728185999399) (lf 102265520816186) (lf 9002956971651933814852) (lf 57728185999399)) (node (lf 860229) (lf 1008911876090232876) (lf 860229) (lf 860229)) (node (lf 66528037642281) (lf 945860935041040404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 1098993765584617480) (lf 3359023) (lf 3359023))) (node (node (lf 33538661834789) (lf 1008923977362178134) (lf 33538661834789) (lf 33538661834789)) (node (lf 102157552558725185994768402) (lf 1135006070466052148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 105014769844266) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 1044926379994693668) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155659) (lf 3178861) (lf 882798990016725028) (lf 155659)) (node (lf 64324987412501) (lf 1008926176385433690) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380672499858) (lf 9298140896832749518900) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 882810542271004722) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 1116982328255512604) (lf 6936804525309719674918) (lf 12013756563)) (node (lf 16711622837) (lf 7896134290838605381660) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 8855365009061525962828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 1044957722384859206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14832345237) (lf 927837191689322542) (lf 9002983983354093436978) (lf 14832345237)) (node (lf 1135012671898681500) (lf 1008918473160097832) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 106390194929471084095537184) (lf 9298276029010826690656) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 7248052232) (lf 2023615) (lf 2023615))) (node (node (lf 57728185999369) (lf 1008913531397734458) (lf 990899677409542212) (lf 57728185999369)) (node (lf 729097) (lf 981896874993221676) (lf 729097) (lf 729097)) (node (lf 136905372803301) (lf 990896931314827284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 127550597431304) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3375481) (lf 909828284765110308) (lf 1597587)) (node (lf 134702859493557) (lf 1135039060579942512) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 1008906378532257846) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 882810542673657912) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921751) (lf 113262784528424) (lf 7748515307749944885286) (lf 5838921751)) (node (lf 102816351084699) (lf 9298167905236374257692) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 9298167931624653324364) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 1044950569250971730) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 819754099167117364) (lf 9002902921859335503928) (lf 1564827)) (node (lf 12953559225) (lf 1080987063388209192) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 12818087944) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 891806189405683720) (lf 17249050865) (lf 17249050865))) (node (node (lf 1053944578863022218) (lf 1008911880586788928) (lf 9003002010946742485066) (lf 1053944578863022218)) (node (lf 8634058124478226456770) (lf 1135024762163740716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1126030764498567338) (lf 107758515421220) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522875) (lf 9002758786880050085908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 990899676335603748) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 864776894657429532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 8043744288718243676218) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 945859282216828988) (lf 16577880279) (lf 16577880279))) (node (node (lf 118759605059732) (lf 107214597963820) (lf 6936804527508742930474) (lf 118759605059732)) (node (lf 33539064438813) (lf 138546786959400) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556749) (lf 8855446074954330406990) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067049149) (lf 1044957723861254236) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 29140078370853) (lf 1080962877555081268) (lf 8560181066288524214332) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 98961684070444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 115455096930312) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 972878680487821320) (lf 3260681) (lf 3260681))) (node (node (lf 16040452263) (lf 1080976071694614604) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 864786791604420654) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 860288695038050342) (lf 7449731119) (lf 7449731119)) (node (lf 3260747) (lf 7453367392674450538516) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1679493) (lf 878301993364799516) (lf 1098999263142838308) (lf 1679493)) (node (lf 66524816023607) (lf 7896026204447548293148) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 981890277923520576) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 1004418178778546244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 123158389325868) (lf 972870985248866346) (lf 14698373275)) (node (lf 95509714830349899516968988) (lf 1116992771199516712) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1008927827197264028) (lf 8265123247394833252438) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007711) (lf 945837291111350280) (lf 1007711) (lf 1007711))) (node (node (lf 100617059360903) (lf 1080963977066709046) (lf 7969885260326791331908) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 918836583665713196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 860285395295158292) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 107759387836424) (lf 3195173) (lf 3195173))) (node (node (lf 133602945179827) (lf 1135020368882270286) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510207053) (lf 918833285667848244) (lf 6510207053) (lf 6510207053)) (node (lf 16175194345) (lf 860288695306485802) (lf 16175194345) (lf 16175194345)) (node (lf 3440987) (lf 8560280123490093989908) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 990885382684229668) (lf 1138821)) (node (lf 64325524299813) (lf 1080983770423492698) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133264076883) (lf 9150666023434607001652) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 1004413779524010034) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 10939105320) (lf 8117396146029278461990) (lf 46732801187861)) (node (lf 33539064487979) (lf 1008892084881096732) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 981896874993287244) (lf 121510733373595) (lf 121510733373595)) (node (lf 9187586568371679461560) (lf 1044946171204460618) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270363) (lf 107214061338670) (lf 7305757431078695960632) (lf 270363)) (node (lf 516151) (lf 1008919572671741992) (lf 516151) (lf 516151)) (node (lf 140752589668572) (lf 105014769737770) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 846767993437601800) (lf 2105473) (lf 2105473))) (node (node (lf 32438613270539) (lf 1116999922454822970) (lf 1098986069003436100) (lf 32438613270539)) (node (lf 58829040082955) (lf 113255335444524) (lf 58829040082955) (lf 58829040082955)) (node (lf 136355080093924) (lf 1044916484390510612) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359031) (lf 846758097832935444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 101162317971492) (lf 2483101701)) (node (lf 1098981675520925874) (lf 819740897712603164) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995510293) (lf 8855401025763917086774) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863540) (lf 972878680957845560) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1761431) (lf 123156241842216) (lf 8560181054193896308774) (lf 1761431)) (node (lf 9224227824150620029098) (lf 98959536521256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 1008919572671791182) (lf 51133398294605) (lf 51133398294605)) (node (lf 9298289549712696230074) (lf 122609640243282) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 122058542629014) (lf 864790095440904244) (lf 972878681830260792) (lf 122058542629014)) (node (lf 1597507) (lf 1135039055815114792) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 122606686879752) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 1044928579017981960) (lf 17249018081) (lf 17249018081))) (node (node (lf 59927477723179) (lf 1116998271643877440) (lf 990907373990936658) (lf 59927477723179)) (node (lf 8634058124478159274122) (lf 1117015860944044076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 115461539381284) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408193) (lf 7231925398996240449556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885902347) (lf 3506559) (lf 1044943972181000228) (lf 2885902347)) (node (lf 135802102669479) (lf 963856087935975452) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9298167921729048674362) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 990895278490615868) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 105557613084716) (lf 7231970447087142141994) (lf 3959660571)) (node (lf 35738221977629) (lf 864790088797028392) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726983244) (lf 9298276019115222040654) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104664395965) (lf 1098999268176199772) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274378863047984037892) (lf 837769597188259894) (lf 909830486070214716) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 1116991671687872556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 122610311200776) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 1098979471933243400) (lf 3227925) (lf 3227925))) (node (node (lf 1974465) (lf 1135019269370642508) (lf 1974465) (lf 1974465)) (node (lf 120960038027460) (lf 8265105211006091182126) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 891817740720455718) (lf 16175194287) (lf 16175194287)) (node (lf 3227987) (lf 882786898073387028) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5301985295) (lf 878307490923020316) (lf 6567806593440074252326) (lf 5301985295)) (node (lf 66524279119913) (lf 9150422815860589019164) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901717) (lf 8043744292016778559552) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 990899682979577924) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537319477269) (lf 136352529055788) (lf 9003001993354556440618) (lf 33537319477269)) (node (lf 103916399665309) (lf 1008908577555300392) (lf 103916399665309) (lf 103916399665309)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 1098959680723648520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1035923583015338118) (lf 1135014320695902262) (lf 9002902928456405270596) (lf 1035923583015338118)) (node (lf 4765294601) (lf 1116994970222805036) (lf 4765294601) (lf 4765294601)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 1044943972181000200) (lf 3326245) (lf 3326245))) (node (node (lf 6863008549520194945170) (lf 123156241842260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7584096335) (lf 8265069185507607035956) (lf 7584096335) (lf 7584096335)) (node (lf 7852679251) (lf 909832139498405930) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 765703198936973348) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 882803388063301668) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 1080987066810892384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 864791189650931766) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389300) (lf 990896933328093234) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371454885892) (lf 107214463729704) (lf 7453331373773036159014) (lf 83418980840616371454885892)) (node (lf 67623924949035) (lf 8265105201110486532124) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 8265105227498765598796) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 122609103372362) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 1008901984982138926) (lf 7969876246530466807864) (lf 778273)) (node (lf 1564855) (lf 123151745450024) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 107764958093380) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 990883183660941320) (lf 8658067521) (lf 8658067521))) (node (node (lf 90067113590792198824411146) (lf 918841539252813888) (lf 9002956972751445442630) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 119852807913516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1098983322371915796) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 972858889278357524) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3219847) (lf 990895278289027108) (lf 1220741)) (node (lf 1098981675520925844) (lf 1008892084880736284) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762089264516544363790356) (lf 7527136375461634375738) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1044940129259290680) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 136350381572136) (lf 990883184735125542) (lf 14429642887)) (node (lf 1548349) (lf 112155286667304) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 8265105228598277226574) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 1044953873624399960) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 927840490224205876) (lf 1098979471933669432) (lf 1335331)) (node (lf 1614019) (lf 864786790262095916) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 105015977410568) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 945853783786012680) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351139265865949220) (lf 927853684363739212) (lf 1044953868054364248) (lf 1351139265865949220)) (node (lf 7315497035) (lf 1135043453861691436) (lf 7315497035) (lf 7315497035)) (node (lf 110016382146554406048989228) (lf 122610311200804) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522881) (lf 9002812830075578630164) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1400971) (lf 89620667007004) (lf 990907372917112868) (lf 1400971)) (node (lf 9076653869361651925142) (lf 1134992876326191132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 8855355995265201438784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 105015977803836) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361555) (lf 113260637044780) (lf 846770195682263082) (lf 10537361555)) (node (lf 68723839311901) (lf 1080962874132037672) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766861) (lf 1008926169741606996) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606779068) (lf 1099005865245966440) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 918841538581725238) (lf 972880880853516348) (lf 30239724216359)) (node (lf 5839118407) (lf 918834384642424876) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 12818677768) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 1044938474622779400) (lf 3375389) (lf 3375389))) (node (node (lf 32439284424723) (lf 981897981551394894) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028197556295) (lf 9297978767246163886132) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 990896932522786854) (lf 16040911023) (lf 16040911023)) (node (lf 3391829) (lf 8560181044298291658772) (lf 3391829) (lf 3391829)))) (node (node (node (lf 3422740499) (lf 107212853379100) (lf 8117333095634495160358) (lf 3422740499)) (node (lf 106115288719541) (lf 8043645193033766928412) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885015) (lf 8265123235300205346880) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 1044957722250641476) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280084) (lf 878300895061114926) (lf 846774593728774194) (lf 85837127663781805736280084)) (node (lf 139101174472885) (lf 105558753935400) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 9298239994716249522262) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 101158828146696) (lf 2105567) (lf 2105567))) (node (node (lf 22542605918217) (lf 918841538850160698) (lf 7969939303522319876164) (lf 22542605918217)) (node (lf 5973270537) (lf 105558753935404) (lf 5973270537) (lf 5973270537)) (node (lf 7047274537) (lf 891794096455729172) (lf 7047274537) (lf 7047274537)) (node (lf 3309867) (lf 990907372917112840) (lf 3309867) (lf 3309867))) (node (node (lf 8929061901273685835922) (lf 138551552344148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 925793) (lf 1008905279020630068) (lf 925793) (lf 925793)) (node (lf 7718199347) (lf 1004423674591936554) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 882796790993436708) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1098976173398310948) (lf 1204363)) (node (lf 103915996995733) (lf 1135030262339436640) (lf 103915996995733) (lf 103915996995733)) (node (lf 46734814781461) (lf 8265060179407863906358) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 105015306715186) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147990677) (lf 105564055535656) (lf 8560136018197622521894) (lf 12147990677)) (node (lf 103916399648939) (lf 9150566931048665137180) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 8265123241897275113548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 990907379560972370) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 1116988376039227438) (lf 7748524324844804292664) (lf 188431)) (node (lf 11806492703664705601592) (lf 981902372551442472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 12818677855) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 801734195516096520) (lf 8657969249) (lf 8657969249))) (node (node (lf 102816082649227) (lf 107215269298240) (lf 1044943972449714246) (lf 102816082649227)) (node (lf 129207314784459) (lf 138546787287084) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943787) (lf 122607492284452) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 6272640663966070390804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 891820483057057828) (lf 2617319431)) (node (lf 65424767508531) (lf 783712100156801052) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 9298023806540972556346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 882808887433527356) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139159) (lf 95662008287276) (lf 6936777505910978658346) (lf 14564139159)) (node (lf 68723839311931) (lf 119852807585832) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767837) (lf 8265123242996786741326) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 118754504335448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 417827) (lf 981883685752750132) (lf 8560172059089269456956) (lf 417827)) (node (lf 1613893) (lf 1116988373152940076) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 108858027065352) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 846777889042399240) (lf 3285391) (lf 3285391))) (node (node (lf 11142328850567594852366) (lf 963882483530252364) (lf 1099005860212736104) (lf 11142328850567594852366)) (node (lf 6241755205) (lf 9297969756748374245422) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 134153237332004) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 8117414150532183326740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624500363) (lf 878297595318222876) (lf 118754504278052) (lf 13624500363)) (node (lf 35737953558581) (lf 7084360458003596869660) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 7896134310629814681664) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 1004411581708681284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627475) (lf 117660831105068) (lf 882798992701292586) (lf 12550627475)) (node (lf 68723570745373) (lf 918834384642424872) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890863261) (lf 1117015860944044116) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056887) (lf 81366276538376) (lf 1056887) (lf 1056887))) (node (node (lf 30239724199943) (lf 981884785264377910) (lf 9003002003250161090620) (lf 30239724199943)) (node (lf 1035945575865442498) (lf 1008906378532012076) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 105013292859412) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 909834881834975240) (lf 3359007) (lf 3359007))) (node (node (lf 92487031301390908245950482) (lf 1080977173353726030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130856783569098) (lf 864790090139303988) (lf 130856783569098) (lf 130856783569098)) (node (lf 62129856946281) (lf 1044926379995160614) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 7969939277134040809492) (lf 3424599) (lf 3424599)))) (node (node (node (lf 12013707411) (lf 1008895937198424092) (lf 6789203551122010554406) (lf 12013707411)) (node (lf 136902151184567) (lf 918820091528314908) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 9150666030031676768320) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 1098986069003329604) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361557) (lf 864786796906020910) (lf 9002893911361545863218) (lf 10537361557)) (node (lf 1135012671898730676) (lf 1135012667535654952) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1827023) (lf 9150666044325327929434) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 115454224138248) (lf 2056415) (lf 2056415))) (node (node (lf 57727112241161) (lf 107214866645050) (lf 8560262135479863541828) (lf 57727112241161)) (node (lf 565257) (lf 1116998268757737516) (lf 565257) (lf 565257)) (node (lf 7584161833) (lf 945837291984273428) (lf 7584161833) (lf 7584161833)) (node (lf 3408175) (lf 1044953867785797640) (lf 3408175) (lf 3408175))) (node (node (lf 33538661834773) (lf 1080981571400237142) (lf 33538661834773) (lf 33538661834773)) (node (lf 102158438020455122562727954) (lf 8265105214304626065460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 1098983323848310826) (lf 16443662515) (lf 16443662515)) (node (lf 3260771) (lf 91266713174052) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 286739) (lf 3244397) (lf 891806189405683748) (lf 286739)) (node (lf 31339638464533) (lf 1080983764853276707) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771729391762) (lf 8855446060660679245876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 882803389875388466) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 7231952430489609371686) (lf 14161240211)) (node (lf 16711688377) (lf 8265069172313467502620) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 9150512914241415659596) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 972888583004946506) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121508719730837) (lf 927848737299611694) (lf 9003001997752602951730) (lf 121508719730837)) (node (lf 1564735) (lf 1080976068271767592) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 12818571272) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958111) (lf 134148203511816) (lf 1958111) (lf 1958111))) (node (node (lf 10920940896786378440740) (lf 1080966176089964602) (lf 9003002007648207601732) (lf 10920940896786378440740)) (node (lf 860169) (lf 1008918473160097836) (lf 860169) (lf 860169)) (node (lf 1117024664621465828) (lf 990873288258060308) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 134148204101640) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 972878680487821348) (lf 7158066364012550996100)) (node (lf 134702591025301) (lf 1135043458626453624) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1116992771199762486) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 1004410481391730744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237139) (lf 13086916648) (lf 8560172046994641551398) (lf 1237139)) (node (lf 138001260109979) (lf 9150666010240467468316) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817037) (lf 9298239989218691383372) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 1044957723190165586) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 878301994975412276) (lf 8560199078488010473528) (lf 1826971)) (node (lf 17248559293) (lf 1117015860944044072) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 6375637000) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 945849385739436040) (lf 17249050849) (lf 17249050849))) (node (node (lf 8633913991695749628042) (lf 1008913531800387648) (lf 1098989367538319434) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 1008926169741606956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792478765) (lf 122608700391460) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277117) (lf 7231889370199221420052) (lf 3277117) (lf 3277117)))) (node (node (node (lf 108862792450183) (lf 3383707) (lf 1044942872669356068) (lf 108862792450183)) (node (lf 93696104730989123407757334) (lf 918820090991181852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 8265105217603160948794) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 1004418178241675324) (lf 16577880247) (lf 16577880247))) (node (node (lf 14497022102) (lf 102265520603180) (lf 7231952432688632627242) (lf 14497022102)) (node (lf 68723570860077) (lf 1008901980485435432) (lf 68723570860077) (lf 68723570860077)) (node (lf 51132995575837) (lf 9150593980134220103758) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719069) (lf 120959097733212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 24741763391493) (lf 1135006073083625524) (lf 891816087560699964) (lf 24741763391493)) (node (lf 125907840311429) (lf 963869282075574316) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 122609640030216) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 990893079265738760) (lf 3293449) (lf 3293449))) (node (node (lf 1071961176664260774) (lf 1080976073842098252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 981880382318870574) (lf 13758980293) (lf 13758980293)) (node (lf 16175194347) (lf 860290894061338662) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 7748515297854340235284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1679517) (lf 837759151358033948) (lf 127550597431332) (lf 1679517)) (node (lf 66524279136297) (lf 7084387479601361141788) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901719) (lf 1008911876090396736) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955257345633878072) (lf 972885284470063172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618171440365453450) (lf 131952334995500) (lf 9002983978956046925866) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 1135007169977434152) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135030266232520860) (lf 8855419057754612645974) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 990873288056143880) (lf 974959) (lf 974959))) (node (node (lf 127005875298439) (lf 1080971125167358006) (lf 8117459212916736180292) (lf 127005875298439)) (node (lf 581701) (lf 102260219002924) (lf 581701) (lf 581701)) (node (lf 16040911047) (lf 860288693830090772) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1098986069003108360) (lf 3227941) (lf 3227941))) (node (node (lf 102816485367955) (lf 117660831105108) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583948877) (lf 8043699249423435006004) (lf 7583948877) (lf 7583948877)) (node (lf 17248952553) (lf 860290894329774122) (lf 17248952553) (lf 17248952553)) (node (lf 3490139) (lf 9003001981259928535060) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1044928579017981988) (lf 1204357)) (node (lf 64325524299797) (lf 1117012567442522202) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369477) (lf 9298276004821570879540) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 945860937054306354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 13086588968) (lf 8560118003799113007142) (lf 10182836931262867980292)) (node (lf 67624059232307) (lf 1116978477548601372) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139035) (lf 1008918473160163404) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 1044957722653294666) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270359) (lf 963877534318641198) (lf 8560136028093227171896) (lf 270359)) (node (lf 516143) (lf 1080977167783411752) (lf 516143) (lf 516143)) (node (lf 140752589668568) (lf 105015306608690) (lf 140752589668568) (lf 140752589668568)) (node (lf 8658067577) (lf 882796790993436680) (lf 8658067577) (lf 8658067577))) (node (node (lf 58827831877675) (lf 1135009371618508858) (lf 7748542346939895201862) (lf 58827831877675)) (node (lf 99740291233317385855918146) (lf 1008919572671741996) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355549880550) (lf 1044957719029415956) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408183) (lf 882786895388770324) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 882808885621522468) (lf 2483200005)) (node (lf 9002857885867424759956) (lf 837755296490520604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045589) (lf 9298122883533751631926) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498612) (lf 1004421476508172344) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159251) (lf 123158389325864) (lf 9002956955159259398182) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 100059182366760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1117005965339295822) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 1098993770618060882) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 878307492533633076) (lf 8560280143281303289912) (lf 4362346525)) (node (lf 565315) (lf 1135043453861691432) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 105014769303560) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 93465736462344) (lf 17249018049) (lf 17249018049))) (node (node (lf 59927477723173) (lf 1116999922857476160) (lf 9003002015344788996178) (lf 59927477723173)) (node (lf 1679437) (lf 1135030259721961516) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 122609640030244) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440961) (lf 7305712375291212873748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033517067) (lf 3539327) (lf 1098987168514752548) (lf 5033517067)) (node (lf 135801968418967) (lf 981870486713892892) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 7600977398250670227520) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 1004423675799896124) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 107215269134380) (lf 7969840210036866383914) (lf 6107144219)) (node (lf 68723839311925) (lf 98961684070440) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890977997) (lf 981902372551442516) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 1099000919389798492) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88255274414891845003001860) (lf 878304194132918326) (lf 9002920938456868274236) (lf 88255274414891845003001860)) (node (lf 125357547602052) (lf 1135006070465789996) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 127556167467016) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 882808885621522440) (lf 3277077) (lf 3277077))) (node (node (lf 16107700398) (lf 113262784577614) (lf 16107700398) (lf 16107700398)) (node (lf 1695823) (lf 6863008549512073887796) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 909832139229970470) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 9002893894868871446548) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1204243) (lf 927831143905607708) (lf 6789167522324991524902) (lf 1204243)) (node (lf 66524816023593) (lf 9297996768450533867548) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 8265105220901695832128) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456441) (lf 990899676537126980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 138549404860460) (lf 1044928579286925354) (lf 51131384569877)) (node (lf 139100906021045) (lf 1135009369000722472) (lf 139100906021045) (lf 139100906021045)) (node (lf 794719) (lf 9150593984532266614870) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 91262015537160) (lf 2105595) (lf 2105595))) (node (node (lf 1035927981061849222) (lf 864793393975787578) (lf 7748542345840383574084) (lf 1035927981061849222)) (node (lf 729159) (lf 1135009369000722476) (lf 729159) (lf 729159)) (node (lf 15503777959) (lf 882786897200971796) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 108858899480584) (lf 3162407) (lf 3162407))) (node (node (lf 8929061901273753084066) (lf 123158389325908) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794701) (lf 8855364995867386429492) (lf 794701) (lf 794701)) (node (lf 7852679219) (lf 945860936517435434) (lf 7852679219) (lf 7852679219)) (node (lf 3375457) (lf 801731996492808228) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 891810587452260388) (lf 1204359)) (node (lf 103916265447603) (lf 1080987068958376032) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327672045651) (lf 8265006136212335362102) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 1004423675128807474) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312403) (lf 100066497314856) (lf 7748479278952925855782) (lf 10537312403)) (node (lf 94905178124558541550665770) (lf 8855401011470265925660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 8855401037858544992332) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 1098989372571549770) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 1008913530592428078) (lf 8560172056890246201400) (lf 221207)) (node (lf 1564847) (lf 131948912214056) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 115461539487826) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1044926379994693640) (lf 8658034801) (lf 8658034801))) (node (node (lf 90068884532267570048622626) (lf 927847087293972544) (lf 8560262136579375169606) (lf 90068884532267570048622626)) (node (lf 120410416455883) (lf 123151745450028) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 105014500835364) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 990873288056274964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1044938474622779428) (lf 1613957)) (node (lf 1499191) (lf 1080949679992406044) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 864793388674187322) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 1044936275599810616) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 138549404860456) (lf 9003001991155533185062) (lf 14429905047)) (node (lf 35738222026805) (lf 113254932512808) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 8855401038958056620110) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 1044953867785855064) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 927848737702264884) (lf 7305793462074738245692) (lf 303139)) (node (lf 1630403) (lf 918829986595848236) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 107764957872136) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 1044932977064558600) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1433647) (lf 927853686511222860) (lf 1098997064119713880) (lf 1433647)) (node (lf 51132458688581) (lf 6715425586424339398702) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623630434348) (lf 127556167467044) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3547567) (lf 7231952420594004721684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1663115) (lf 85766403620892) (lf 1044950569250865188) (lf 1663115)) (node (lf 9076653869361651826838) (lf 6641611578635998052380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9150503900445091135552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 103361341546556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 10939433004) (lf 7305793452179133595690) (lf 10537361547)) (node (lf 33538661785629) (lf 1116991671687872552) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733389981) (lf 1080983764853276756) (lf 121510733389981) (lf 121510733389981)) (node (lf 1139548161054572732) (lf 1099005860212703327) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 56628003282983) (lf 927848737836482614) (lf 9002983988851651575868) (lf 56628003282983)) (node (lf 127008023109831) (lf 927841584031383596) (lf 127008023109831) (lf 127008023109831)) (node (lf 134155989721284) (lf 7248535560) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391773) (lf 103361341259784) (lf 3391773) (lf 3391773))) (node (node (lf 63225878470707) (lf 1008919577168183374) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717255) (lf 837768492375031860) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 990883183862710310) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 9002902902068126203924) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5570453523) (lf 963877533110681628) (lf 8560054953404329705510) (lf 5570453523)) (node (lf 12416639157) (lf 8265006121918684200988) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 8855446067257749012544) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283577) (lf 107764958199876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164998020239958042) (lf 819750800632234030) (lf 9002857882564526833714) (lf 10478164998020239958042)) (node (lf 139101174472861) (lf 1008911876090232872) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 8855446081551400173658) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 103358119837704) (lf 2105535) (lf 2105535))) (node (node (lf 57727112241189) (lf 927843788759089210) (lf 8560235113882099269700) (lf 57727112241189)) (node (lf 7047012361) (lf 963875879145439276) (lf 7047012361) (lf 7047012361)) (node (lf 8121032805) (lf 909832138022010900) (lf 8121032805) (lf 8121032805)) (node (lf 3391789) (lf 1044950569250865160) (lf 3391789) (lf 3391789))) (node (node (lf 1482805) (lf 981902379597906006) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1080962874132299828) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 1044940128319766570) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 972868784883023908) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 846777889042399268) (lf 1335435)) (node (lf 134702859460787) (lf 1135030264486920288) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158293) (lf 9150503894947532996662) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 97863783407666) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 107215269134376) (lf 846767996659007526) (lf 12147925125)) (node (lf 103916399648923) (lf 9298140883638609985564) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 9298140910026889052236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 1116999921649516590) (lf 7969885253729721565240) (lf 778263)) (node (lf 96718788228421268288241696) (lf 1008923970718318632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 105013292728328) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 828755793682972680) (lf 8657969217) (lf 8657969217))) (node (node (lf 837765199679471754) (lf 963877535526600768) (lf 9003056051943247773766) (lf 837765199679471754)) (node (lf 120410282221707) (lf 981902372551442476) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 105015708942372) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 7231871355800711905300) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 909834881834975268) (lf 4765048839)) (node (lf 30239992635415) (lf 810733698323677212) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 8265060181606887161914) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 909832140706365500) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139157) (lf 98966985670700) (lf 7231925411090868355114) (lf 14564139157)) (node (lf 33539064504365) (lf 123151745122344) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057741) (lf 8855419053356566134862) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658288700) (lf 1098997069152944216) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 981891933230809140) (lf 882808888305942588) (lf 1368227)) (node (lf 5704884293) (lf 819754091852234796) (lf 5704884293) (lf 5704884293)) (node (lf 7852597349) (lf 122608834625544) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 882806686598234120) (lf 3293443) (lf 3293443))) (node (node (lf 11142328850567594819598) (lf 981896882039767116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7315497029) (lf 819750795330633774) (lf 7315497029) (lf 7315497029)) (node (lf 7584211023) (lf 134155384815652) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 846758101054357524) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1286283) (lf 810737553593761820) (lf 1098997064119549988) (lf 1286283)) (node (lf 31339772813353) (lf 9150395794262824747036) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 8043708263219759530048) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943288) (lf 909834883244310596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 119857706909740) (lf 9002893906963499352106) (lf 14698111123)) (node (lf 95507501207548606221221916) (lf 100061195714600) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103322218653) (lf 1135030259721961556) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 765693303332175880) (lf 1056863) (lf 1056863))) (node (node (lf 56628540203047) (lf 981891933365026870) (lf 1044938474891575356) (lf 56628540203047)) (node (lf 963883583311200390) (lf 1116992771199516716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 122605478903828) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 945863679390810120) (lf 3473695) (lf 3473695))) (node (node (lf 92487031319405306755432466) (lf 1117005968225271886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130856783569094) (lf 8265006135112823734324) (lf 130856783569094) (lf 130856783569094)) (node (lf 70926084186217) (lf 105014501408806) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490135) (lf 8560235087493820203028) (lf 3490135) (lf 3490135)))) (node (node (node (lf 14161191059) (lf 1008913529384468508) (lf 6936777503711955402790) (lf 14161191059)) (node (lf 16711622839) (lf 7896125283639350624284) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 927853679062138956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185305) (lf 972886377539240006) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684861595) (lf 878307492130979886) (lf 9002902918560800620594) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 927853678659469352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 9298276025712291807322) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 118753161674760) (lf 2056383) (lf 2056383))) (node (node (lf 31338833158153) (lf 981886984287633466) (lf 972885278900027460) (lf 31338833158153)) (node (lf 5973254153) (lf 1135012667535654956) (lf 5973254153) (lf 5973254153)) (node (lf 8121032745) (lf 1004418175557320724) (lf 8121032745) (lf 8121032745)) (node (lf 3440943) (lf 118754504278024) (lf 3440943) (lf 3440943))) (node (node (lf 64325524299827) (lf 1117010368419266646) (lf 64325524299827) (lf 64325524299827)) (node (lf 102158438020456222074355730) (lf 9150548929844295155764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 860288695843356722) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 1098969576328445988) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 909820588183601188) (lf 77978150488493595035746308)) (node (lf 64325255864357) (lf 1080983768276009050) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089990970752647314) (lf 9150593965840568942644) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 1004410480989077554) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 7305739406784581795878) (lf 14161436819)) (node (lf 1116998273120780468) (lf 8855364982673246896156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733439131) (lf 9298086866831360507980) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 990902975072010314) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832607389) (lf 95668451049518) (lf 9003056040948131495986) (lf 14832607389)) (node (lf 532543) (lf 1117004865827602472) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 105013293342740) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958079) (lf 765703198936973320) (lf 1958079) (lf 1958079))) (node (node (lf 10920940896786378440712) (lf 1080971125435793466) (lf 1044942872938086468) (lf 10920940896786378440712)) (node (lf 1663051) (lf 1117004865827602476) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1004423673115541524) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326259) (lf 747678904554389524) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1089541) (lf 3424633) (lf 990893079265738788) (lf 1089541)) (node (lf 134702859460757) (lf 85764860084252) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 8043744286519220420662) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863588) (lf 909832140437930040) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237127) (lf 117660831105064) (lf 882796793678037030) (lf 1237127)) (node (lf 138001260044443) (lf 9298275991627431346204) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 963883575726997582) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 115461539594322) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 837768497676632116) (lf 9002956965054864048184) (lf 1564823)) (node (lf 17248559289) (lf 1135030259721961512) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 14965571592) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 972870983906312200) (lf 17249050817) (lf 17249050817))) (node (node (lf 33538124898341) (lf 1080969474624847936) (lf 9002984000946279481426) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 1117012562409111596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 111063492804644) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 8560054943508725055508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972292462395396) (lf 3408255) (lf 107759387836452) (lf 1188972292462395396)) (node (lf 101717107957927) (lf 927827290380140572) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 9298122885732774887482) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 972882535489667132) (lf 16577781975) (lf 16577781975))) (node (node (lf 14497022100) (lf 107214866432044) (lf 7969822195638356869162) (lf 14497022100)) (node (lf 68723570860061) (lf 819754091852234792) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 9298167932724164952142) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 120953527591004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88253503491431971867082756) (lf 1135006070465912884) (lf 7748542341442337062972) (lf 88253503491431971867082756)) (node (lf 125358017388738) (lf 1008905279020367916) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315693605) (lf 118753631862792) (lf 7315693605) (lf 7315693605)) (node (lf 3457291) (lf 1044936275599491080) (lf 3457291) (lf 3457291))) (node (node (lf 1581231) (lf 1117004870861127756) (lf 1581231) (lf 1581231)) (node (lf 14832738507) (lf 1008901980485746734) (lf 14832738507) (lf 14832738507)) (node (lf 16175194343) (lf 882810541465698342) (lf 16175194343) (lf 16175194343)) (node (lf 3342667) (lf 7969876226739257507860) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112160656146564) (lf 878304192388087836) (lf 1099005860212703268) (lf 112160656146564)) (node (lf 35737953542185) (lf 7896044218846057807900) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 1116998268757901376) (lf 6510288981) (lf 6510288981)) (node (lf 136905775554793) (lf 972885278027612228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 131954482479148) (lf 8560280135584721895466) (lf 1286173)) (node (lf 106115557187741) (lf 864793387331960872) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135028616763637916) (lf 9150566962934502342742) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 974943) (lf 1044916484389896200) (lf 974943) (lf 974943))) (node (node (lf 819750800901554310) (lf 1116992774085738550) (lf 8560181070686570725444) (lf 819750800901554310)) (node (lf 5973270597) (lf 981886979388424236) (lf 5973270597) (lf 5973270597)) (node (lf 16040911015) (lf 860290892853379092) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 945864778902454280) (lf 3260709) (lf 3260709))) (node (node (lf 133603213615283) (lf 119857706909780) (lf 133603213615283) (lf 133603213615283)) (node (lf 794703) (lf 8265060178308352278580) (lf 794703) (lf 794703)) (node (lf 140753663541480) (lf 882810541734133802) (lf 140753663541480) (lf 140753663541480)) (node (lf 3244381) (lf 1044916484659019796) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 828760191729549348) (lf 1335429)) (node (lf 64324987297813) (lf 1135026963804553306) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610195) (lf 837769591886659638) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305913909) (lf 1004418177570586674) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981046450943836164) (lf 95668450738216) (lf 828753598149492774) (lf 10182981046450943836164)) (node (lf 67624059232299) (lf 1134992876326518812) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855819) (lf 1135019264605585484) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854496202495295672) (lf 111063493083210) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270351) (lf 981880387217866798) (lf 7305793459875714990136) (lf 270351)) (node (lf 1581247) (lf 1135020364117164072) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 105015709261880) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 945847186716147720) (lf 8658067569) (lf 8658067569))) (node (node (lf 32438747488267) (lf 1135014320964337722) (lf 9002920943954426413126) (lf 32438747488267)) (node (lf 99740291179273090748661770) (lf 1117005965339246636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880548) (lf 105013293449236) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424567) (lf 891794094777729044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 909830483788398628) (lf 4630683653)) (node (lf 1098979476296319124) (lf 864776894657396764) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 8265123229802647207990) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 990896933730746424) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642899) (lf 131952334995496) (lf 8560262118987189125158) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 102258474057768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 1135020364117213262) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019261) (lf 990910678095855704) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6509830173) (lf 918833290969448500) (lf 1044936275868319800) (lf 6509830173)) (node (lf 614467) (lf 819750793317302316) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 105015306240008) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 1098971775351734280) (lf 17248952545) (lf 17248952545))) (node (node (lf 1351112876580225060) (lf 1135012670153392192) (lf 1044950569519480914) (lf 1351112876580225060)) (node (lf 5167996997) (lf 1117024657037197356) (lf 5167996997) (lf 5167996997)) (node (lf 110016824881924623630630988) (lf 118760074313764) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473729) (lf 7969795161945964691476) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9814001136677396004875) (lf 89620666974236) (lf 990902974870536228) (lf 9814001136677396004875)) (node (lf 7010591510958326464662) (lf 1008892084880769052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 7896125303430559924288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1044940129527726140) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 112161125400620) (lf 8117414162626811232298) (lf 3959644179)) (node (lf 35738221912093) (lf 963869282075574312) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218715) (lf 1008923970718318676) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975676) (lf 127550597431391) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 9002956967253887303740) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 837769590141796396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 127550328922120) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 891816085010481160) (lf 3293461) (lf 3293461))) (node (node (lf 1466419) (lf 963883583041880142) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 7084369478396991160372) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 945860936248999974) (lf 16040943791) (lf 16040943791)) (node (lf 3293523) (lf 7748524305053594992660) (lf 3293523) (lf 3293523)))) (node (node (node (lf 3422724115) (lf 927848736091652124) (lf 6936741474914936373286) (lf 3422724115)) (node (lf 11511308765289750364200) (lf 864776895999770652) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136904298930391) (lf 8855401031261475225664) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 1004423676336767044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10478020867438799962132) (lf 138551552344108) (lf 9003056036550084984874) (lf 10478020867438799962132)) (node (lf 139100906021021) (lf 918839882200645672) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 9298167937122211463254) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 93461307228168) (lf 2105591) (lf 2105591))) (node (node (lf 8486322024707295297670) (lf 878307492936286266) (lf 8117477227315245695044) (lf 8486322024707295297670)) (node (lf 860231) (lf 918839882200645676) (lf 860231) (lf 860231)) (node (lf 1908841) (lf 1004410478975811604) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 1098987168514752520) (lf 3424553) (lf 3424553))) (node (node (lf 8929043885775664726162) (lf 131954482479188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 925773) (lf 9150512901047276126260) (lf 925773) (lf 925773)) (node (lf 7986896947) (lf 972882534281707562) (lf 7986896947) (lf 7986896947)) (node (lf 3408225) (lf 828753594659684388) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 972875381952888868) (lf 1335431)) (node (lf 101716973740181) (lf 1117015863829921888) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995624981) (lf 9150449851752004452406) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 1044940128856637490) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12147925139) (lf 107214597963816) (lf 7969840207837843128358) (lf 12147925139)) (node (lf 94905178124558541550665754) (lf 9298122869240100470812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 9150548943038434689100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 972892981051457618) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 1080959579020197934) (lf 882806689282687032) (lf 221199)) (node (lf 1581121) (lf 136347495596072) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 120959097626716) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 91266713174024) (lf 8658034785) (lf 8658034785))) (node (node (lf 90068884478223274941366282) (lf 927848738507571264) (lf 972886378411655238) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 131948912214060) (lf 129206509478091) (lf 129206509478091)) (node (lf 7181262891) (lf 105014769303588) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 1044916484390027284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 103361341259812) (lf 13221666949)) (node (lf 31339772796967) (lf 1116978477548240924) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 8265006138411358617658) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 105015709368376) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376981) (lf 138551552344104) (lf 1044926380263669798) (lf 12416376981)) (node (lf 35738222026797) (lf 5637505064) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767885) (lf 9150548944137946316878) (lf 53332555767885) (lf 53332555767885)) (node (lf 68726792364093) (lf 1044957723592818776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 107214463991860) (lf 7453367414664683094076) (lf 319523)) (node (lf 1663171) (lf 95663149137964) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 107758515421192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 97863783038984) (lf 3162371) (lf 3162371))) (node (node (lf 25841409253391) (lf 112161125466188) (lf 9003056064037875679324) (lf 25841409253391)) (node (lf 59928551710789) (lf 6862999539014284247086) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 127550328922148) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227973) (lf 7748461254658811691028) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476885643) (lf 107212853051420) (lf 1098993765584617508) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 783712102706954268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 9298077853035035983936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 1098983325056270396) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 13086916652) (lf 7969876238833885413418) (lf 12550643867)) (node (lf 68723570810925) (lf 837769590141796392) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766813) (lf 1135026961187029076) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204125884) (lf 1099005867393450088) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 30239321546759) (lf 107214598209590) (lf 8560280145480326545468) (lf 30239321546759)) (node (lf 118211393151111) (lf 100061195714604) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 134153237331976) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1098981670956531720) (lf 3490077) (lf 3490077))) (node (node (lf 92484965266054652776169490) (lf 1008919579315667022) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998051014) (lf 9150422829054728552500) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 1004423674323501094) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490133) (lf 7748542319452104507412) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10134659219) (lf 981874339434151964) (lf 765703203366191142) (lf 10134659219)) (node (lf 136901614297269) (lf 9150449837458353291292) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007638) (lf 9150593972437638709312) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 107759388057668) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020038606868) (lf 878301994572759086) (lf 8560172053591711318066) (lf 10478164998020038606868)) (node (lf 139100905971869) (lf 1080969471201902632) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827035) (lf 9150593986731289870426) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 107756703219720) (lf 2056439) (lf 2056439))) (node (node (lf 31338833174537) (lf 927848738104918074) (lf 945863681135755332) (lf 31338833174537)) (node (lf 729157) (lf 981890277923356716) (lf 729157) (lf 729157)) (node (lf 8121098345) (lf 1004413777510744084) (lf 8121098345) (lf 8121098345)) (node (lf 3457325) (lf 115455969345544) (lf 3457325) (lf 3457325))) (node (node (lf 31339638579237) (lf 1008923975214694486) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020456222141603906) (lf 1116991671688134708) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 1044928579018416170) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 990883183660941348) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3342709) (lf 882806686598234148) (lf 1597579)) (node (lf 134702322573461) (lf 1117024662070427760) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133264076869) (lf 7896134305132256542774) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 1098983324385181746) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810733704834072708) (lf 112161125400616) (lf 9002857875967457067046) (lf 810733704834072708)) (node (lf 103916399583387) (lf 8855446047466539712540) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 8855446073854818779212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 8117459206319666413624) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 1117010363385823272) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 81370235961352) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 846770192460890120) (lf 8657838145) (lf 8657838145))) (node (node (lf 1053944579064422562) (lf 981890282822516800) (lf 8117513259410799607882) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 1008923970718318636) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 105015977410596) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 7748380189865518874644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 945863679390810148) (lf 11208417415)) (node (lf 65424633258023) (lf 819740897712635932) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 9298077849736501100602) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 1004413780195098684) (lf 16712130775) (lf 16712130775))) (node (node (lf 12349259924) (lf 107214463729708) (lf 7748434245155675324458) (lf 12349259924)) (node (lf 33539064504349) (lf 131948911886376) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555702301) (lf 9150566958536455831630) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672121417788) (lf 1044956072647655516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400995) (lf 1008905283517022260) (lf 9002893916859104002108) (lf 1400995)) (node (lf 55531042086981) (lf 837768490630152236) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 111057050353672) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 891813885987192840) (lf 3318163) (lf 3318163))) (node (node (lf 11745452199) (lf 1008918477656555596) (lf 11745452199) (lf 11745452199)) (node (lf 7315628109) (lf 837765193840148526) (lf 7315628109) (lf 7315628109)) (node (lf 7584210991) (lf 860280998456541222) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 9002857866071852417044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1679499) (lf 878300893853155356) (lf 1044956066809085988) (lf 1679499)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 8265069192104676802624) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 945863686705791044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 119859854393388) (lf 8560181056392919564330) (lf 12550627467)) (node (lf 95509714830349899919687724) (lf 1008906378532012072) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139103053652125) (lf 1117024657037197396) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007735) (lf 801722100888010760) (lf 1007735) (lf 1007735))) (node (node (lf 56628540137479) (lf 1008906383028650038) (lf 1098981670956924988) (lf 56628540137479)) (node (lf 1035941177349128326) (lf 1135007169977434156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 860278798225293332) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 972885277557686280) (lf 3490079) (lf 3490079))) (node (node (lf 102816619602099) (lf 1117005970372755534) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998051014) (lf 9150449850652492824628) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 1098983323579875366) (lf 7584194665) (lf 7584194665)) (node (lf 3359067) (lf 9002956945263654748180) (lf 3359067) (lf 3359067)))) (node (node (node (lf 12013723795) (lf 1080953531236483100) (lf 801732000385220646) (lf 12013723795)) (node (lf 12953526453) (lf 8043699236229295472668) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357961242) (lf 7896134317226884448332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1004423676470984774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345243) (lf 918829992434565166) (lf 945853785531105330) (lf 14832345243)) (node (lf 1135012671898730652) (lf 112155823800360) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6510321753) (lf 9150666047623862812768) (lf 6510321753) (lf 6510321753)) (node (lf 2023663) (lf 120952453365768) (lf 2023663) (lf 2023663))) (node (node (lf 57728185999397) (lf 981891933633462330) (lf 9002983993249698086980) (lf 57728185999397)) (node (lf 7046995977) (lf 927853678659469356) (lf 7046995977) (lf 7046995977)) (node (lf 108807751488355205487820840) (lf 972882532805312532) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 1044956066809085960) (lf 3457327) (lf 3457327))) (node (node (lf 29140480991253) (lf 1135024766928781398) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361377491) (lf 8265123228703135580212) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 860290894866645042) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 828755793682972708) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p30499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7be0a081ee88130ce420444038672100a0b3c13d02cd0d8619a836088af13e422b445589f21152229c4f908a5093e189824e84a70c4c12941f3828207ca0f6c14103d907c60a081f0834b04fc0d24363866a0d8a1afc33506bd0d6e19a835a86bb0cd41ae43a7866e0e9a1d4c3370751101e19c8406889f13e4227445189f21142194c30f06514ace2e491d2893f13dc24f449b89ee126a24cc4f70931127627b849ca39b0cdc8e6450989ea1422283c4f50a0d142e27a850aa2e70cd48b94fc784fa3f1a93ec33924f9498e09f9262a41b050490651f7862647da958c0370f891dbe414876ea55f1e4c3eec7f50fb91e3e414878ea5574aac30a52ad85a22d2a955c7bb103942a67cf90a8a2e7010c2b68362a14714a400c816a9f8f0c4c32080a904a53f16276871f0a05103e7e3840f084e108c7e24fdb85724a9a7e3cfdb083a10647e34fdb9fb610bc8b94405867210127cfd2ab1f3e10bc85152ab883a10647ce52a9859e4a9e25d9286a54b04b415c92a3819603ca950c42f083a45d294fc0e102554a7638b84f125320fd43ef87e1108a20e43f687d9249e043421d529b8e2e11a425d90ad025e1fdc07987598f6a1d62943c131250d4a66068869707ea11fa94bc69f05553e567ca903f1f1a105c821529589f213d423b52938ac6162a948c5c70b8a14da947c3130152093a946c0d300494a2e09784bb09da1c5c927865b229f1fc4413c829104d42b6276812f0976140a7f2c1c30bc60732208cfcd22fe10448bc4b6b9fca461420d91ac94ef1bbc37b86cc880b18142024a6b96d629dc53582b714a142a67d190ad083642a289fcfbf229e106c89f4405810e1012944c723242249ec29b528789da1c7c281921f063d4a164d682b9131530e619b85a10a6d2dae61c8b7b05722daa1a7c035069d0ab618882aca507048405f5281825202fa93fc07d080d49f627b84f9080149ee2b585670e11076e09d81da98730b0c1678c38a4f32e841fa8ba6a4ef0ce403e8404a4eb1a7c1564f95a4ea3e442098f94a4eb10ac20d9052a4231c8c90852738e4e0ca2938c33908091d163f58744a4df02a412a526d866a15841af526ba2d60f3c8b85269827a158c0b45267861e0bcc19442af86220aba932c3110d3e0aba931c5a100b6068a930c5d30b9e14da286c72f0a19497e37b86ed0d19497638786bca4b702ac229438f865e165c1c79256a4b304840605257827201340cc52558a8a0d0a3ddc7eb0f75494e09080c4a42b01c4016820f083a47c47c0d1ef01211d3e3f5874e9ee717942f187088fe71b2c31547518f4e1d423aac755085a105c7bc47559ee610747c046ab8a4a149c355422d8e3e0ae409680d106121fb43f787f3108a20e43fa87990eaa1ec490a80f3237a073c0448259045947562b691d4a4a3022c079524f88d2140a1edc4f507b5493618787330651492e399850aa49320dc41c880ea48f1c4c18e52098a8600ac90452458a861acc2db52438f061d22920c6990e421c2291fc33509f613e41b1523d8e6616e233fc66d0cfe1c2291dc42701211e0e4188782a47348e40be81771fe548e68428173203d48de91b854b0a8e462a91bd0470a86412291ac0870811090e1858242a4370c1c90d523380aa0e92918c4f923b60094069812aa45f1ea43bcc8450ef148b63f7922b90721d52914c0ab0189046e31b811a8d331a6c34c853682d704f40b5522780aa0e9a8eac13d23a9489634e84d70da5488e0668480a01713ec805522180aa0ea290fc7b1243b1fd43f9521b82620c8208dc30b02a616fc0de811b0489486601980770049485e05482790189485634b80d1052d484e18886a724231714384520f89ee0c443548708869700dc1a5520d8c0a021c0f7520b8bea14dc31e862c90671d8c3a0c8330e81482609a9207841606b40a752058bbe16c2347c69f0e111a2e34786ef0d15480e39186cca40320143b251ff8d3a1b328fec181029547ee358842d0c2d20164108804a3f31acc30b51f78c9602d412951f58a9200bc2178342869f0f241a751f38c061aa40f851f18a96083c0a751ef8ece1d36405874c8ce3199c3388708a3db198c3c58845104547ae34e849aa3d304fc77745b989ea14322dac66b0cfa1c22287c5b90a1e16d28f3c593077216da03cc053037e068203bc07900ee04aa805c5d507b51b5e0d5900a86930ccc1a446d58daa1bb436b51e5808200928e8c141043e47428f1c0a904ea02fa8f0c4fb07b520068ec812a8f7f20c43df47cd86660d3a3e2c3330f891dc641887708ee702ac095473b8e761f3239cc73910010d36199834c871f0e3c39f8772a3bf1efc4188802a3bb153c2a890488f8b154c1a7473f8e7e1f123b6c8310ed9476e05780b3004902b605880ad0049476605380a50049475e34e80d909354756021816ca3a713dc1ca83da982f1e644228834863f0c1c18f4631842e01ec0f7462b8c62147c3154ad995b209a412d826715c52b6656c8c1704ba2be256cc25f04d62b628e8c07b0bf607ba8e7c0a90189473606a80d907510f7e37986f1066a0cdc1ef51c781ae03548e3414b826a052a8e5c3f51375472637a86ed01ae0ab28a6c339066e0ccc89f914d229e456c1da847b1379471e03d80250a6607c28e2c3f307d232028e1c03f025546fe01a91bea38300cc04f51bf878a0d3a8dec1310639) (ReplayFast.packedGroup 6 0x2f5e9658a5d907a136c26f8c07181a29741f98c0b15ab072c9568bde94bb20f426d8c0717ee128452e8bdf08ce4a1a52ec83d09b6495241ecad5249e301c285872f18164b2452e883d17be493c6038ad50a161c9460682d30e5e302c37892dc95ab20f45ef8a5d262a297441e8bdf15aa2f5c605924f180e133c60080cd25fe2fa4250812d264203d436c875307c21f7c5f787e50b920e1c1ed52a9859e4c82927cbf7107a2f7c52e846725522d2a5ebd2c915aa136496a4ad58942297441e8bdf025a3034169871325ca1ec43ab8ad517d2493c6059321262e03240668bd725c63002995c5a123c14b8e27b831107da0f846038bef0e5e17242dc812b07ba483c0208445251315a41b0524fa5922b5652e883d17be04b460682d309424b8c944483d8396302c9278c0715aa29749278c070396302c41e92c895ab4bfc964483d9696072c6058c0d0b520b6c56a87330a1612842668c01019a0fa42bd883d17dd4bd60d0819d0b424bd2971d2e50e261ec43d587a70eae206c97153298a9e18b2993d26307954c963f087eea647136c9865321863e03d43ab87b0a57b1c9495e530f8156115a918c06124610356065930e81a7034c06a8024a61f0b1c987531f8bf249da932c0d724c94c7632187088bff17fc384531b8b86065298cc73f0eb54c5e06582b901e94b9616992e4a62b0b3c5a553138dfe0712988c0cb261f1a5414c530d8e5e142a985c55306991dce27c8772a6131c4c983c31f0d7e026640d87aa812b026404a530583120a62981c47124514b6606c92d8a60300d41a452ff8e4a136428552fd8ed61ef297dc6970712120297cc6a9093d4bde0548252a5eb038c24e52f38eb22102978c0d10d2e0a62977c3ed17d14bb60688480812b025401252eb87da301a974c10b05314b9e2b1816aa5cb1c4c18f52e3894213346008bf7019a1a4c23f80f3083a1af2970c0d909394b7e2b68360a5bb29745ef92c70f621e9c1f48bef07b60e1c1ca8c01019a12d496dc693090111f625084d118022fdc34983f50d7e11f43d3883ea5b30e5424e52d7a40216da96ac3f3180d4b4e1ca900aa5a3136c285483d8d261c3c35f883f107a1e9c40984810bc20e1c2dd83daa59f0e54966c0e30d521272965cc0b25930fbc5f452c7825a4b1638e831ea587134428552c180ca2fa295fc1310e3e0c7c3d58775035d4af626e850aa5771c7c18f529fa45a03d294ec54f0b154a6606580f4a51701540335289980e4a1c2338bf6a4df033434983f508fd4956603924f83960fcc605524b8b8606f2923c5610b151ee639d87b8a4771a4c23f47db8fe21f6c21d522390361fba90ac7f90fd9001e003875aa423047c3fe51fb8b920f728f8c5c90bcd471e38884c10a0546f63cc8296909b04f4944422d895208b2425c63525392126189926e8237099408d484788d24a2a208c40f08212116014923a90871c5c92748398a8647ea41bc141238d20c627b929e905313bc94c469b8d3648421c7c04d071d208627a924a902b0c1c92347f5826a48523f5c32d24a91f962779222864300b48f84079827e01e20ebc13b03ad051e09a814683770c1c1904195861a06ea09cc1390329066609c8198832f04e40cb4393865e0e4a122c30b0489058609b8160837b0c340de42418616090214ac3090529053609a814c829304d40a441938272064a0a7c135029d077609d81dc83b304ec0ec47b5860e46f218ec30706390c6e183831a86330c1c18c4343865a0d0a1fbc33107ed0ff619883fc87f30cc41fc448189de120223ec4ef08f91ece3da87b28f471ed43d147958f6a1e523c0c7b50f01047e3fa811e8faf1fd43eb47578fea1d5a3d3c7f50fc91dae3d3876a8f0f1e9c3c340078fd6001a3e7c7eb0f9d013e40a804e90272054409477f902a1dfa3bbc8150eed1f5641487d48fb720a43ed481b907220da3f0c8390fc11f4e41c87d28f3720e43cd477590721dd23fcc8450ff11cf6422873c8fbf21143ef4799908a1e623c5c8450f15202e405881a8fd3202c3f447a590161e923cbc80b0f2d1f9e41087e68f8320843e0475f90621d7a39bc8310e6d1f2641887c88dd7213437547ff908e1baa3fec84b0dd51fee42486ea8ff3210c37545198ff614623afc7f90a311d763ff85188eb71ff428c411f8ebe047a3a3c75d023d1cf63ad811e809f1d1c02740078e7a001a39bc737000d481e09a8543240d0a5e184829685330c2414c448389de120a23fc4ef08fd10ee278843a887b13c421e51c587de47121c8c32f07210e36197838c87f70cc41fd450389da140a7e2c1311f894a5e1889296a3d713dc8f5450d89ea1432939c30f24e50d3e199834ea4b713e492d4c39827e30e293ac31124e949fe19c927ea57309fc93352b78aa2411a90dc71f2435495e2cb9256a4670cdc91952358c0a48d2910c337244147d619691f4a3e705048f95227866e489a1a5c33306954ad62a8834ca3af135c8eb41c5862a07120cec13f0339068609f81a0833f04fc0cf51bf866e46fa24bc4f7092d0d1e199834687570cdc1d543a5866e0e921d1c337074518c60a0863087b313ec1ec43d789f60f5a1eec4fb07b90946189825084ab0c4c12a42578626095a200c33908010ac618882b085570c4415542a986220aa20b6c13d02d905a609e816882df04f40b741a3827e068a0f5c14103d5)) (q (ReplayFast.packedGroup 6 0x12149104511a6d608ec6ef842f1b8e10b49b2423ba65e36540168089047207d4093823b1ba6370c3b4874f011a03b46e28223017d08ee9b5932f1b2a00b411d823903ea2b4417187610ed21e0c3a7808d1ba24d7c6e58223043219ec6e28dc105720b4c0ee85110bd24d9c313535f8a9e154c6ec8dc706fe34a26e5cdd105c61d843df936b011208e418883151a12371c20d8dcf0bf2194411486cb26be37641b48dcb087e10049388479090a006c00a8dcd06c214940d28dbf067a0e460268597072137469b58dd1084a34246e3536ba65e3654016823903ea3e04171cad11b2a00b411c81f505c6053a568cad11b294d6608382fe9b8734a46ca802d05c6365411c81f5029e05349ac817d1b8a088c6e15363820e0c44187935b8d960bfa309c0e70c2534262a9834e847708ec38386f5159f0c541878ace8477365411d8ad1a6ae36fc0d48ddc8477365411d82e38a8e377211dcd95047600b411c81f5061e053c3b487670f4a2b446ef854f1a124d6c9b1936705c6371417b8a42a6cf365411c81f5005a053c3b2880526ce37140768dd3069e37746e3935326d30ef42db53678d9637746e99353098a16da9adc74f26b5342635693631a114d961a78dd2a6c708ec5688ddf26be371c2a79361806a0d329afc54f084a106c6e88dcf0cee17e43134d09861e2dca568cd95047207d411d802d029e1da43a7932f15a2374c2168d0895a3365411c81f5047600b40a787690f762b448fa8dc726bb15441a7535b9a124cbe038806f1b9e19446e04ad19b2a08e40fa823b005a053c3b4874f075a2b446e0806f1a1210bc2e08dc69a133654016823903ea0242568cd95047619443fa8dce8ca30c4418980870c0a07ca309c6ad05fd17062a883468477357c0198d5f1bba4d4c11c8ad1043637041138ddf0bda36542a582211b860acc0fa8d090dfa0c4437a830506260c54187810126ae0bfc6df86ad0d9a06a42508b3311962d845a88a4305260a4411d80f70ea61704309881f0ed64ad40a780311b8d17062a581350ca209943fc81490b824cba568cad11b820c44189807b03e6147c2f485271b2a08e410f8ddf0a9637149ac81f51bba4d4c359935b0ece1d9440588050c2616c432785d90b0d4d6e6ee8d951bbe37149048d28a6a716549a98dbe95a3371456893599b2a06b46ee4ad186220c3c5b08ad126af0c4418a8bdca6ab17ec0f6535386220c542c88593034a016c6e6535182064702957d2af26654d3e188830f05f54d2601691ef812247bc0a647db8aa2049c3ed5347887e49da11cd3491b824d1c11c534d90161d9a9a4cd9506220c3c11c81ff03f2357c6e28bb582020be211cc313062a08e45da8311179a2cf40c48dbf17bb014c0ce4ad1851636fa567c5e7039908e611c8dd1070634a2566c55109ff00dc1a64239847209646ca934909fe116434184731bb234a40c08375159e18e40519333255e10f211cd349024e1bd43818bdd0d0e08e46e385510fb70d3401b80be84730c3c27f8dc326921bd43818bdd0d122b3423a847308b2377c6ca8311062610bc20c84291abe301c6e08d29047208ec0be8acb159e1f6c5684acd959a09845ed4bdd9b8636549a484ff0dea0c3c9a6826102fe376433b8dd10b722f742338bdaa69b13fc37a934d269e16e4568534f9ba213fc2338acca69b4d2433b8dd9070a34a29a5c127017d1f6e3ed8fc4a69313fc189830f08fa0a1c6e1826304ca2b2a27fd349268e37041888313061e36540fb81ff040207e46e18d5f1bbe3714143867b1a524d2c5748dd106221bd49a686cb0a0e374c27f8aeaa69b0c4437a830f15da0bf408285071ba612e4575534786220c4c9a3534b830208046ec86791bbd4d26188831303a237049a3c1ed180e17ec6af8ddf041e36529a2c2cd10294d0e18486950ff117fe30185fea6831a5435f4147805a051a99fc553068d4cf631a84650cb54cee090849ea67302ac0604833906605328f2c12b25e2479299bc0e30d52126a5fbc71117ed4cd60658695052d4cce31c80a304894c4616d818926214cc626080f4a65f1dac3ae532d89822c6294fc0ad004a0784129521980a604fc90c5133896a12bc66e4cc987e63322543c3f307ce2a1a32cc12f019a12a432bd29f0a05194e329912f0cae46ea329c6530cb244ca995d32b175212a4529532b894e130452653178aee2cb298ac0b508ad4bd631a865ea5e30214040812aa5df09fc05f52eb8622035c09552e381ae0aba664c3e719914b760d085cd26554b562ea83dc97bf028c5ef52cb856e062497852c985324b0418f52bb8262062415b869701a24aec14c92c18f361eaa917d22f032949961779264a55b04c495d525581ae49d2927c5fb0c59163e06684af24a10e761ce80e325ea0aba2c6c58d0a36163a606c6930d7d297652e80f298171bdc8f98252980f01ec0f54c01816a11525fec0ab08a92fde28192230d792fbe3ca86ea89330ce419b849897d3035c0844bdf8c72090a1cec39d01c212725ebc39516971bc48f04ad5a5e603d252ec7570f4120f6066847e88fb297423e930d180e4bbc032883c94bb302c41e83ef258111f641e8a5d17d22f5c23e8ad5169511f652e8be9107a11f45a5cc0d257a4baa23eca5d17d24bac41e8a5d17d22f5c0e58bdf0e262d2c2d683e117de17248f083870e5e11f42dc847117f9) (ReplayFast.packedGroup 6 0x145c1c581388e8f07d4188830f0e8a02321c5c23902a60c4455740e9806215340fa80690eca20140749357084a10ac20d854d1bda37c46f785f90cf60e2c31386ad1bf24da42c885931b8237aa1c5c54f06f237d2074c1ad26ae37e2027c1f50a9a00c48f78ca5009e01a60a68dd3029d013e03781f5065a08e409b830506260c5418787610ed21d3c3dd8093068603ac0748bdb0572304c5e1823d03aa05740ad875f0e6e16441c580691bbe013c685874697b708e41888313062a2f6a652c23906220c4c18a8ca4a3df08e41888313062a4d5c6b08ca585162f6e6078bbf02a62ba22bfc3110afe2f6c6b181f917aa0a2c72f4bdb86220c3c1048bd517b60adc5a1457f86260c3c6528d63085e109470f8e110afe37f439cc67b050d15fe6b1842f1c3e109470882090a9a00c411c8171029a1d943b188050e72372c0d3857f1d4f1ab470d8e278b2a4da22bfc2390c56193c33b8e171c3615642ef857e9b974d5c6f04ca584720c44189830f03f2372c72f841b085e10ac2128e27046e3292713c54d00620c441878e271d4e06b42c983b7029e1d9440285b7167e0aec5a04ea79db238dc7538eb91bf217e433d91ef1bbd389e9008d951bbe3a547428e270a3a14b433d862ca40337ec6f68de31be237bc6f585f91b8219ec8f7c51d0c59397e9ab8d609b9707e411c831106260c545db4bcd8f6620ba5dbc28b176e2f340a98ac89b830f1c6e04dbb83ba1e1c3ae4db9905e1ecc0dd4dab969e2cc65988153155d365e6cb8da09ab7089c17e4ca5979a2f3c15b8b3c986b17cc03a88030f06076a52cc31106260c3c5e68bcf05722962403c43f06c1185632886151cbe36846d58ca503ea201c6dd821f043a356c6e5841b1869365e1bd8d22986b356c6cf93571b2e36e42ca81ab077a00bc188830f06861ef43db8751100a024c2db82d3058e30d26d8c7bb23e936663de88198ea20242403c6151b7218543288dab0bd6397c65281f51b4210644038dc51ab60c4418981f3001a01b400d88190c2e1ab418791f9107236c240cc02f083220743a787bb012647d407383ad00cd201e6dc852d1bbe365c3288dab0832165440c80011b32356c10d8d9f0d6606ac4038da78f760ef41a148198a5a377c6cb85950ca236ac20c85eb03ea47bc6ad821b1b3e1acc0d58617100e20643e7880507f6491423c83ad1b4d47be29686511b5610642f581f523de207430b86ad240147be2f591eea4030c4418786b30d6236c66cf93591b613296328831106260c3c0f58c0703da01b42fd8ca505f61bf418886f5061e0be408386cca3df1eec8f783ad23e9201e4039368a3df106c3e787bb07f647d423c8da7876e48846d34ca59b7636ac6d08d5b1b3e3b4c6528db89da71bf437a86ce994b10bc0178311061e083435991f917b22f8440e82b91949397e30a8da10a8a36e230ac6150a9a36fe2a38e749a8316542d94acf8a4e147c2c5474585a62b9a30acdbf0c2a4d7c11c8acf02e236fc0188651040a05343b4874f0e8a3b4c72f91ef083635028f7cdcb047200c40b8820523dd372e0368dca9cbf19442178dcf1a812b3e6df8615159e397c018865126be4d94900935306f63502900d32f24014d961bd8d30a6a7083c9a9814ca6bf0dec68e4e5f847205cc72f8d1ca65f0c44189935e9cbf08e40b9932f041e397a9afc5fb043207b2997c313061e34c46ab8d4d0cf208641434e5f847205cc01886511ba6053c9a98d409ba74d5c11c81731ba536fe30a8651039e08e472f8d6b005a4cbc6df9353029a4d560b98d34a6a710740388f809b7f073c997802d047236fc73c82191c4605c40a687690e8a3b4c69a532f83ea083c6df51f9883a17ac8fc4615959e08e418883131b8a301c29681f5042e086c30a8e231c72377c0b88de7034e05243b487451a6a00ac11c8ed38076011a750c15d03221d7a30ac3130622301c10b81f50062185440f876b1da605326efc311062a067a30ac3130622301c10b81f51b8a17a48e886511da63a8430a837b1bbd185630a920186f6355a769c23902e205cc6984ea18c9e0c4c1888c070436371428f85e90a4e4744328858b03ea0c447508ed31c9e106430b920105762ba2900c30f15e5377e6a084191aad377620c86149bb30dfc68e4acf86f20e1469a42398e0e1bd411c8ace9ba734b40d48d529ba3379c0d48e74871f0f3c1c74dcf80e202426e6c6770b09372e0388311062619440f985fb1d59366603780711b3219446d54dc78e8a011a6e2c3110626370e03d81f2984b09846124dbf86220c4c73c93551c05365618883151abf168402d81a484770ecc2d94239847608e2694c0090f9932963a780928a231cdc3b0814c85c7152c100814c84770c4c18a9268847314446e98239077e377211cc23b1abe0b8c6e38239006e1f3411d8d5f05c6371c11c92b10a221bf438386f50aa237642f38ddd0d9a177c6e18ca48473365411c802b1a5108e66ee82e31b8e14446e98d95047207d41e28dcd1b8637149ab81a91b7d37162a3814f2402479a6e1c5111ba608ec6af82390d621adc6e145118a220b8c6e34dc39b8a089c6ef45118a2208ec6af8ad1806e0d22288c2e30792371a171c37b1a5108ee9b5823b1bbe10bc6e385111bba4d4c28e842d1ba62b44171935d1bb21d94402841d1b9e36542a585df0b660eb41d98dcd1b83))) (q (q (ReplayFast.packedGroup 6 0x1bc0ff82390622081411b8e2302ae0b7c2f681d51cf2088c5ea41578c2a380c11c8205046e388c9ab8de700de07fc188831517722efc11181d502ad062e9ab8de70c2a380c6b5806f03fe0c540eb81d30332081416f8bb90446055e73c854b062a24241888bbf005a08e459b82dd031a062c0ab42df840a4d5c6f382390622054c16e8e7904460b7c5ea42dd805a152c16e814c840b4d5c1028de683a735ac188830f084e10840e98e7883af35ac188830f0bda39e40eb842103a7074c73541d78bda39e418883130332088c5e881d517a9066622c8127018502360258d970c2a02320abc13702ae05640034193844619ec3f9408d86220c3c0c9808d1ac610ac2178e1303a6387a046c1930a9a00c411c81d7011a066421584290826107c6c48d931af235fc2a785f90cee18b431381f504461ab46b28d8f02e206a42ca83c125ae05320ccc19303ae0234159823906220c4c187819908361094217838b1d963afc74d8eaf0a9e17e433b862d0c4e088c17b8e2f1d8a08dc0d48b4f16a228fc5ae8291025a1c64990438b885e109420d806f03fe075c2a68031065a08e409b8707071605343b093631d5a3af46ab803b0e6e013474a83c7090a3704919852d08020e4e21f83dc8717041c11c8311061e05cc9ad8d56833308e46c193630332364c1c581731a390e2e2118d7f083235e42a68031047205341c587610a26155c2ad87bf1ae210fc1ad8361079a00542018479090a35d40268392811b02346ec438b8a9a00c41968239026e17b41008419029a35e43b0875f0b22165c6e08d74811b08e40ba854d006207fc037842b085e05343b4874f0716039c046438b847205d42a68031029a1d9440282b306220c4c18782f905fe1ab41c582230d9638bc7628237035216542d88b4f16a228fc2ee829107f704b4990438b861e0c4417f86ad1db206a42ca920484df04b438e932083af4d5c188830f1ac210ac2178df11bf6074e083935a83274d5c0c98d6106f24d5c6f0806f03fe15340188239026e37d40eb8de303a637ec2f682dd04de0c8216ec311061e1da43b3874f1016024c309861684df4d5c2a680311ba637e40a683bd1b621da20ebc239062608dc0b88adc83a70c4c18782230cf20a1a0c9c19306f634ba0c9c19303ae066413781930332074c0d48ed884df01bc2a68031065a08e409b8311062a17b41378321029a08140ab815902a62efc0c5818d000d075e0cc83fb03a7081411c8311062a2d9459b81d3031e0b720ccc20103fe364a0c9c54d0062064c0cc8d63071607d411e8d83076a0d0c3de876b03ae0fee0d48d8e871708e41888315040a08dc6b2822317aa2ee416fc189168506660268239062a066470d81ff00de081411b82dd1772088c71b42dd8a9a00c4196813702a6056c288420586220c4c18a8c0f177a06245ab41998a9a00c40d483b706861ef43b5814f03ea07fc11e8204832706642a680311c1235d40ff8e8f0352064a0ccc1991b1e386c2a6803103fe01a4137c06f1f0106662a68031035206646b181d70ec21da43e487bb06860eb41e08d83020e1b2c2738479090a35e4075c07501d5075e2a6803104720c4c187814f029607d40fb81751aca0a1c33c8d88833306a42a68031065a075c11e820503fe053c0cc8760840b1534018823906260c3c70983c106861ef43b5814f029608140ba8dfd050e19e470b423d86220c3c08386cb05f9075e0d4854d006207d40c9c14f1b4e1da2075c5f307f5012e6cb8615009637fc71c8d67006215340ff80690ed21eec72980eb077a1faa075c0eb26ae3792075cd67085e395c20d8e410bf210947238e53006215346ff81ff00d21d9440287610ee21dac1968239026e0c4c0d4859526d21ab407582290cf6189c28e854f0326393c71e81750ab2495c1db875d0b6607542bb8ae281d710bc72b841b1c8217e42128e47006215340ff80690ece1e5c11c862f0c56153c327867b1c9e38840ba80ea833308e409b831106260c545e88bd5177207547504193883610ac7208dc11c9104e61db85930b6d013e11c813706220c540ae815b0eba1cdc2c880490349012e6cb8615009e012c30a8e0303f208e41888313062a4d5c5db8de681d708dc137404b9ad600b470181f91a2639d42a381ad00d21d843b487670eca1dc43c1874f100a03a43d2806f04720a2c2ca804b03ae04e40a9874681d34d5c6f3404b80de08e4182828b0b2a04e40cc81dd05be0b840eb85b1037206dc02585ef0be21c74075823d2421013e018854d0afe07d4114823100d21da43b287bb100a013c6b1819301d20b7420d84251c1a38442fc867b07163a9c313438b8a9e0de470b42dd86860ef470d40e9806215340fa80690ed21eec6f080e91b2a0d0c70483b71c35064e0d38dca809f00c42a681f500d21d9440287670f4a1d843c187710ed6013c1c58193034e397a0c9ce5f05160b7409c81930a2e000c0ee42dd85160cb46c7859505ba066400181d685bb08e40ae823f047a06dc0dc828b1a0e04dc182859503321d7402585f105ba16c416f82e10e3a04b490842dd8472054c145874505ba1c4c11c815d047e06e414592571aea341c09b8311060a165435b86af03321d746c187fd009617cc3d38d79090612145b3474586220c3c3a2438b806215340fa80690ec21e0c3b8806f01d2069c14581d703ba) (ReplayFast.packedGroup 6 0x2b8657b826315c148be11b9012a43f0bac0335215807e05b2826c2850b1940561e483489f1f41347c782032029484626986cca08341041c183771ded410677e837b208141461bd8f028773038c15843b58772414482383b520c14776021816a98c331841f38c749e0b153c8ee837b1e0948162bf8f04a4030c748fecbcd0cc51ce631b8738a3f301042228360a3df0a740f851d78116033494d51b59f9238347f451338e1a183432f51078cf6155287ec29b1b7d42ae004904f80a203f40334fb1843a094a5fec47117f93eb605492f7043602fa7b5cf6b15693e06411882f0f161ecc122810d06393dd614f81a29ed70d4c55c4edf86a610f276cc37506fe45a276bcfc5243e1ed2768c65523693b2e34b92149d8b18dc33143b99d8a410c1dc903c9d8b0edc1e0904e9d87035c1564ebf878e489a75bceb7059a0ad45b64eb796c20b045be4ead95f60b6c5174eab802606826a8c3311aa106362f9818c8be321542f84ea7841a47e239cc70d0e7137e60979330873b1aa41ce484b88c6212a6f6c0831bf1364e0978dec977f15345df468f8952364a112c3110d1d058611281608273151409c423b8a7608ea752c4a922653a8606892fa9d3712bc937484389da210a697c02b1a5d303e2628c0e9d2b0b1c99a4e8f825a4b92746c4d525b10c8609a83208f6b1c7c3da4e838e4e4ae2739c4f723ad39ae7358e73131a0ae44434e7385760b4c4324e6b92da26bc16388689ccb04f47fe8f87085e3fca72fc035078a4a2a72bc077013d30063258c009ca715742af87088e7311a439c4e4f8c6e090a724c4d12619390606c849a9c7b14a429085849c6f38dc1c2836f1ecd38de8c883711ee938ce020835c9c5f38bc1bd837122c538be7b483651ebd38862b2835e9c3f1c1c27c80b302553836214842f1fc538267068e1f1c120dbc7b04e1f9c3e38361bd8e0c9c3f38247ac4e1b86ca0de48ce4e179c2e08040ff8fd49c2f3eb410790fc9c27384c883820f1f61384e10081ff1fd138361c2837122cd38261bc83651ed537fe1bf836b215537f611c817502e238ca6fdd27b238605b26fcc125024637d62ff81f09be313ec0954ded8952140a3f3c7e70f9533b627684f119d9084e0e882129bd7173429b4de3899a2f5c2854de18df247826efc12f0e3e4aa26ecc7330a0d374e2fd86269b97016424583a8977f00c45df4dbf80a6068a6ddc6f10df21b326d8c7210d09369e8ec80be9b370a0c0614d93819a36326c7c12f01e5363609780f49b1317b40ed4d83841e080c6cd4219843207ba657cbd1195d35e638b86589aeb06fc0ce4bdb9a122f6a6b8c3e5161534ae1b78d2a8bbb1e0c09d875f03ba16442ee4d2b870a13e427d8d3d22e634aa6b5c175030234aa6b3c053034135960808d1c8907104c1da84829ac713dc27d80550755358627b84fb078a48ca6abce9308f63aaa6a8c0750be636ea6a6c4b50982334a69ac07503b934be2a091fc9a4318dc3fc4d1d864608841814cd782621c7c0dd921f1f8932be5dc83851a41329603d81f0981f13d427b84af0976326a0c7c54d031d2f0e32d88270ff52ef6281914f0cc52ee65dc8bc3177a2f6e37d86f309ea13dc1e484e109c62f5608386ce977b2f547528bc31dae3b445de8e8d0df61bcc27b8ec30d9a105423d86b119ad2f5640c8d8d177a3a3427c84f7080649f400a85270a3e48fc74183cf17863b5c76886fb0de613ec1a78ec30d9a10b43588cae97872f0c75b8bd1250219ec94a4bd18aa613fa5e1c5530252116427f80c0977f0d0c97e818e977b13ec27b9233078a2ee6739837b1aa12ede27a84f7151e335c2548cdc96cf13dc27d805b0b420eaa1d1c4f709f60e941d1800b0a3a1f32571c4f909ee1fca56ec6d304461b32484c06b2635232e03585c3245d211e31b88469177026435e481989f213dc40c48558bf249f240cc07d08051fce19c92348f7b083c0a6476d894e2a223aec6a901c60aba3a3c7130d264c1a3a2c04325bd1ce627684b90c16210c8a7865e8d5f0bb493a468f8e461a3a309c06f0bda080c048924303b917c697892708bdf1cac28545dd8512068a2d9c5890b16172433f45b18f360a5a2bfc57f0402080c76d457f9dbe083c77845178a5a068a047c74f011d145639486850a271bfc2f345118d3a125a241c47b1915109e292816a884716841d443cd8e521c221c5c0bb02550b7e27080d909d10b7606c849e8477164c2ef823a84df1a7c367420586e2412a0ebc8190fa10756055845083a71bdc37781998c4a1b3a0c8c64b2629063e018814e831b01d40fc81dd02b6053a0c5c21f249d058611c8313061e05d40b982870cf2353200dc01b00cd05662fc848524fd055e2a6803100d1023618e8bcd0cbd012e6cb8615009602347018d6b005a07fc037818b02ae05640b087611b7e05320b0c2390eda1e0c0ed851502c200ec69a415b8f061d820acd3550471055e6cb81571cca1854701823906260c3c11b8e2302b605640c68e7882b34d5c6f385ed0a9608e409b83151cea06a42ca832111761d843af81591551056e30a8e03047208dc71193571bce01bc6cb81ff005a0acc09b8311061e054c0ad81991cf2152c2f6842d029a39ac3b08765020e1e0c40282ff03ba1ab4148818f0312064473a87370b62215413788ca83330c4c187818d84461ce20abc6151c06)) (q (ReplayFast.packedGroup 6 0x387e2ea85d3066a0d6c7109315002e005470f9261274e0ffc17680e4a7eb0a0c9fa542786b6388498a93e1090e387aa12ce830399452605e80b9013645229bbc7070e0a47e471093770255508e7e4837b1dcd41d683a817b03023faa83ad00d02e641d2865d0cb1e420de479550cb870a432aa10d4211ea60de47a65421870a0dec89d541f834e44f2a0ed1d90189506e0d39152a7c705049f153e19c424c5400a84068c0b18149f054198a8e0532a0bc545246d50567fc81a920e930de61b8a74a8273c740d48ef2a82343140d4901ea81f0ae44c14cff8df21bc4367819919fd50363128554a81710645df54098df21bc4367819928112b7637c86f115b9502630e8dea98a7314c1f783f318a130de61b82c316f1501e2548c8aa80b032c1fd5403825a4f5aa00c7070ee6121c9b253ff817e031c9fec0ab08ed443e1bc836f221d1e3638c878d0375100e9788402a79318d49004b598c6a2d629cbc00f003a019a9bec6f90de24e5a98ac6ff0aca4df49e541e78b9a079c38385cd0ba2488497d83d900ce47e400693c898c331841f99314a7f712a494350d9993e0cf466c41bd8ef206f2865c37b21b1079e176927503ce05046f54c75a1960dec78f41e785da079c93a4c5398a60fb463a53f98eae03ba534d3c114d20adc52753f78e3a17829fac6f10dfe4fce3108686a7e30e541ec53c1859e0ae45b4539580be018c0565275a52e4e5493a5149817e4f0404e8066a27315dc2f05137a2720eec1d89136a27345241d791389897312c15d82d314d1312e62582b915454c1e37c80db260e0ac267fc61d24c133266648cff07d233129f7c1ef0a6647623d1c12b002a03922d8c5b11c9d1e56184863704be074437587950f464fb67278115822a0a5a9f5c60b08d212e45fb478d979a19822d8c5b10f194fa630e8230a7cf0744622538789564e1a9f2c81b0d714f8e9838024a7c3021c20353df9e960dac88c53dd813602fa9edc4e507954f6604d8232a76b077c9da82aca7af18dc1319200a7ab0d5c02242e18d6e0b8269ac5ed1a694f0e9e183e707da26d29b2c6f90dfe4d9288ec12d2401444e88e912906d2444a8f7c7070e0a1bfc12b812b23de4c1e383870500fe4c1a18ec7190639175e19a85d6a7a729d461b82c718f14f462b283628baf0cdc1ec85d6a79f1c5c38c8c74a4031c649004f69a79e0e141b78f68a79f3dec1b89194a79b153c9c253cb8aca0d6a9e4c0e51be14f1e4ef83e1138d4f164cb83e113254f0e4e083e113ad175e29485d6a7831c1c38293bf80a204aa9dec083053a07aa2cdc59b03412f7e0e88bde963f2c942308b1ea777015c09553b989763b5a9cdd1d9273600929dbc0fb00cd1ce609787388d5f077c35793b58242094a632c0090026019a626cc6507da0f9c6264c6598be0f846284c5998b20f9c63253b38e0e1c148ed812aa763137498653af80260d7a9d6c0a104ad3b2e2768ecb1b254eae19c93371421384e2608e131bf14ea63ee87b0a74f187437c86f10d9d3b0e17581e71d85163e165858ea74b11d428653a382a64cca9d0c2b5155d4e7e00b835ea73b03e41b88e16a737025c05f41e384ea078a9ccc12d05a620545e69382a72f137417b86d2a70f13cc7508697270d4bce26f8dba909b1c1c37c87050dfe4a44426813f02824bca9cac0df03414e4e37c86ff03d24bce9c982569aa3131c97945d78a5e175a09dc13b1aa1494606582bf24a14e4e09082b0a723035c17581df05594e3e09e814104a14e362cd8d66a29f453c330538b8df21bc417b86cea71313c474d8693270f1f843ff4a5d898e3a5416380cb14b94e162ae85849bd717446f553838e1a182c32f53818022007c033537f85b2290a9bec453089e02cc1af537b86720cd4227537991d223ac29b48e391c2238c29b53778012004c07f8066a6eb098c7625373815209f406241e383c64bda80bc203202d4dc69b88bab08c22e829b8c46d08ca2e7a36dd04b06d64112332c5770afa2afa330c6650db619829b7c2bb0d2a182c35e536d82a642a29b5c4b709722e22057c455015e113a9b4d271093d4d9e1f683e7190d4d9624f812108ad4bce35e92f301e54b86308847ca14b4d0c3a94b8d9bfe42925bfcb7f171a0f845c24b7f87da0f9c5bf516b85a6293a70dce1b23120dbc8b5522d89ae4b82902c1df23ed02d605a82569f1f0bcc0cc443b814610ea709d22d0a052fbe7098f8f17de419a07cc0f9240940667f483791f992fbe101820f20310c2e185863917de4cca9b1c7110972140a9afc4c105a63b5a057c0af080d4d6e202849ea6b3077c35753558242095a94cc12f05864a629a9c49d092e03749385335a4fe496a7c7ce131f2d385e70b8f8ea51b0144291852100c24a32122c78f04894cc651f82d316bd4c861bf837520754c6e059816e906720cc023434380620d0a98ac3e918bd4c1e041812aa5f7014402a8df123f20f62972c38521a14b7e29185211b4d4b6607180db080d4ae605a8254a55300c40a6527d9f06461c1b5919aa4df00ac0188f20a3db47b4999524f810647ba921c12d05a6205291fc7e10f5548d61f58abca20f1a0c8834373819a2b54606436786e63df47b683671ec50dce91a916906e645f291ac36b06fa465a582c3e3160915fe341858c81f315fc77581ff1e7103de07b810b01f1066637c86f10331) (ReplayFast.packedGroup 6 0x204440788271036198432d82590dbe493415986baa85300741d451cd8b9247848fd84fb00ca473427d85c928521c8c2f387230b82509a8e6c7030ad250ac8e692210256112c739542b8dee1c8c28e85e70b16199c5ea86cca8531c8c34d87090d3a4882a13c6fd0096040c08086d29b6318646d84eb3847236bc0ba8eb28367050c0d9444b889650960208360a80300d495a53f586b64f2c9f7c5690e114f7e7298584a2474f7c89151b1882610a48d84ad38aee2b4a9f0c13d03894c4e9898256a7a7146c1a653cf895a0fd48d653c1815202fa9d9c33706660f2a9d3c5f908014e7e295939ea6ef06ac81a535b8282029405493ee83cf09b40f352c98c6a47f68fe81baa58b0bc42d8c27f0651090e086810b0b6104563d687a90f1e1e6408a82428d331be437685e6832b15bc2f341178b06160434c410f856e062438e85bf258a0654087811725914b163bd87790f361ea414c810b2589232e46592ac9a5734ac5dc52b988ea4a8639585b8a44f153420d807126914486142827f0c5937362ae8dcc945b0aec516510f866a489a573ca2f15f60b1c5734c4b98964f4a539c4bb094629ca753d10f222a0d9489045438a863a9a425c4a3109514fe2a6853ea4ab1c549e741e38c8a078a761c6a31d8548b634e922ca3cb192c95c51dd8ada477262ac2ef24a9307619a91e48b6713ec2d94c118baa17240e64adb95b630746088c54983b09841368c1c9823099460847058c4a1c12945d10f06ee445291accc904da3182913c5650a6d471638b8502a16306a486f4b3796ae054c59b4fe9878e4a2a7efc3f107ca27526b8c9fb14160fd44f74c839ae2471466183e719053f7604180e49f3b10442078425081a3f7a582cb05215135c68e28cc3193d2c1658283791ae23e72661d1c507da0f846614fc9896612fc669449180b212440724a6194c2054c52b4f719ee22afa7ced1b108363fa26b8c419085e35c40ba8fdc960b42a43d18b0502ea4a848c44f919ae2489c7cc4d71883210bc7c84b059f1a3e740ba8fc895fb2c1457e83f11ae13fe61f38b70982b3054618c26104da30c2789cf131ff206040b990b08acf159c0b45097a12e3d440b99030930f261c15c8880a16f40a40d490c8a0572ac4560826315592b6e5838aef04c62b6a78bcf17205642dc7814f17a46a42dc0b88f16a46b3d240b9908ea16f05f40bb8ffa9e233dec78881751df92c165868b0516453dc691a8ab495fb2c0c1f58afc986f30dc85b906502e63e0a61bcc371e0605d478b4c3783023dc2534ca69186d461e57a8a33059e2af260acc7704ca305256fcaf515be098c5925127a7822a1288cc36f1e55337e2be857b19bd2d965b98a4905722d92789cf131dfe05d47bf4f0f88323c3a7fcd05f02f63fda7dbcb97172a0fac5c54adda15205cc56e4fb588323bea7b8cffb02f641927b2cfb51f7210647db4f5d84da09945a84f158466091c118404d9eba01347808eed02f23bca026c04d02fe05c478a404d809a3d1a7aecf5d030605dc0be8ff89ebb3d747f7817b20513d760c0817321193cce1d783bd1ee114fe2a2853f20c915062a085470a9a461a784c56702d501360ba8f08807b00f4217841b224d00f688c841d2221001e01e8137009a001a775c5eb0bda3cca771d08f035241b2770cf5d1dc23b8c20c8eea9ebb3d74217841b1ef13d767b2841d1eb9489e20d90568037003400d509b9e5605d47834f8f8bd6185a70fce1f1ea63bd40ba8f0a9c3f387c81a817b1fe1387e0b9818121352b76854817b20ce4a847cb47a3a07e3e3420e90488e0b18842c545d384da48020f3c5790f1906662e986f90dfe1c1c3828f7327ea079c97f85d30df21bfc38387051ee606643788e1f0d9a2b743d14e1f83ce01942e986f90dfe1c1c3828f7303320bb4031805f09a60f2470485c9066a4f2c7108017002a03949d941998df21bc436983c90332382267fd30f08ed06662e483351c42005c0cc47a3844e4ffa2e9cf8f03ce018c02f80650df21bc437f8cff05da0bcc0e685d30386387c2c685890c42148429186cd09a64d6c34187a32736476402247a38e0e1c143d1926c9c3f0bb40f3805f00ca4bfc70f8223044e18849ff4e1f8ba61c1c37c87050de21b3426983c90aaa382470f8e210f4747e43d14cff8df21bc436786d30c4234249e68e09066a3884741801719fe07327c7c5d52849066637c86f10d9e066430e929083cf079c2e486f90dfe1c1c3828f731f1e0bdc6328e2127153e3e0f393770b92171491385c70df21bfc38387051ee61bc436786d30c3a4cfc7c794271c114dde2e485c70df21bfc38387051ee61434986937727174c04704537d85725012570cae11651173e2e783ed07e6270a2e7c9bf07de284a0f3c6f10dfe079c2e7862126b70a0c3444b1f963e11942368b1c8b9f1634a1285d503ce1bc498085cf05ee4e2c912861d27c238222e7d3010b1a17546328e211c11079e0f38e83039a173c2e985d5244e3e3a8a4cabd250e2ac27c7c6f90de23e3c8a480bf25064ffc055862127161b34271935b045d3e3e383870515ba4ddc14180bb08ee04aca0080ff09c5175e15c93d683cf1bc428585b92602079c2e985d526ee382423a858c83cf079c2ae85891f1e07320f3c5d70de2142c26793010b724df47048565039a3e3c0f39376a62b00840a0929701c9)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc27884cf068e14f43f48ca7067a132a3f4c3cd00020d1c3f483dd0b924ae49c247e986921d6e74083651ce114f62788c891932182c95c8c96879b0f0c27784f109da0f34649880719210f361e1833709e613c4276853d09121fa44038cb307aa1d6c1e68bd587de33aa1e6c4f109da27dc00084eb08ee50ac1e6475b80020d1c3ad4807891612241e18349000213ac2828347100e0f545ea91f902561d6e3ad8d1297ab13ac2b085691a321c22403c4eb06b64fd42b08d188fd314941cf835a8a7b0f0c00084f309de13ac27884ed1962338c1ea850507de4884292859d06c214f4004834725c23fa4335810300961c223e3c6ff07aa115a3a8c44502550f0e1e18751078e48821e1c47107851efe1bd8d4e8eb70dec68243c39ab20f0c242875b08320dec6a1475b80021d441e18d5906921efc2768c8d077a1d6a3dfc489090a0cdc27984eb09da1334269839513aa32ac663842f0832182c3088ea31d5234546bd8cc517d61ee4359867d1c86394c10d86070a6d0f0e24484850ea20cdc1a480011ab213cc27584ed0f7e0f0c26684d3072a39c46898e611cee27546558cc7083a1acc3dc860b0c2235b471d8cc517d6086c33e86070f87394c29b47bf89161f0a3dcc55f0c8614da3a8c75107360e7c24587b91ab21efc1de87c380020d1c68987728f7f13cc2768c81099e11bc63e8c870c1632123dcc001068e39dc3adc37b1aa91d466ac87bf0ea200041a48ecf068e39dc6ac875b09de13b466984e3085e040c6c847519ab21efc2cc859d0a4a00043a883470f711efe27984ef09da0e5c65d846f09b232a465f860b19811ee62ec83490002356427784eb0f72141423785851a3239c438483bd0882322c20c8ea28f7313bc2768c9b0b562e923a8c59d09e613bc276875119ea32ec1cb84e109c61c8c5ea47518ea21d6e23792e08ea316642ce83490002356427984ef09d634643a885050bce1c2466a8cbd08820e5c7518347083239c23a8c59909e613bc2768cf51976179c391839709c115ce1de8e708a7b13bc27884ed19c643f4672434986920fda1a7c1bf23b90d261a48001069d0d2600083f706920fdc29e83851a9114f61c28d590a7a00142ef86b1288e00048df8d3e87ef0de43a84349875a0d1a1a2c3c3068d075e6f583dc80db17241ed40019ab2075c2a880011d9e00161c28d5480034c042a880011b6e147c28e8539068a0f141d68e8b0b260e343e187bf0e761fa440192091ca2001475183c91d821ac43dc91e7085a06a46c58df724fe4b346df400589de13c42f5944107ee0ff4760841d00da01d46c58e19020a086c04f40018a720dbc1c283810bbe5114403803528820d241d6800107923a1a000c5eb066213bc2788593071a511c3e387c30e7e1dac39d83f707fa184400280010eb615cca0c8d24900f177c29c8807075a34fca2386b107923522a23c593071a477c2d748078a360d240048d3b1a8e201c6a15445878a4c02a20c3bf07f14b5e27984f109da32cc67685c90e52179a922c0352029075e0eb8d58a41306b492250fd8a0a179a76ac59525ad373e1df8e769b8310542168e61268e35b23f3c4f119111f261c68ece8f7313bc276944487ef13bc27885eb07ed1d461c28d3683af1ee473b81d7075a0efc1d98e6d1cba3b5402a851d1d7e3704730922109161f243e887510fce368a3f5c20f28311f9e6898df10a46148405c91d91ada009c20e820f1b9d1f262f58d130a46148427784f107fa01b40388d6d006600940538df083af1ee40eb84cb9cb20dc469b43f989de13c42f5841507f21f9c1fb43f989de13b435884150995075e3dc8da30fd639843e48d6d083a083c03883f9005a075a3e4c7b90fd6398473b8da30a3a14e428d8d37070600ac73391f9288e010c6e481730f921d84904814b029a38ec0d482011bd243f470247c9806617ac27784f10f7e1f241c683f71cba1054a208e6ca88f00ac2f58d130a46148429c84eb0066511c3b09449277e0092a24c5eb09de13c4036807b07fa38143e887cb04021e1c3e0814f03ba0e340d482891cba498c6f454478a46148427784f10f7e1f241c683fd1cba01b402a80248fd71ee43f58ed59cce0e0c69b47eb8a3e146c3f547b986f60ddc1b28ed51aaa351c28f851b1a4a34ec01887b91a861fae21f8361002a49c23dcc4ef09e210642f587b90fd5511635884ca8f731ee41fb4ed5877a355273dc05523c10e3627984ef0b260e326acced51cf60dec6ac4ed59ab20e14a008ed487f313bc278807107f1510e2388cb0a883040c7f4543f8be6076aa1ec6190c3e37aaa1dc3130c821c22211c05b084515b6021856ca86f160c2c08536a64318fc34351c3a38605ba7d5d437041e08047d546dba8764c8436d456d8ada0d7aa1dcf011dee0da477c44558c8e1152a1cc613202550de7c6820320254b86292851d0b15180630089f3144a183c4a446018c0227c430689368c03182c97045fd8c0217f438454358c861c243008456a867105481f50538832414a60bc56302d90a6660b8298a8631c3434a80d5182e1af2a17c5f70bea1c22925c69f056138b6035924a9c5338b4714812aa85b48ac3d58318a85718f431d8536a7cb1cb414086e490230a0c2c6480f84fa2122372c2f106511b8639086cc8dbf1c5439986df0bc21b94370865b0a16209425093e48dbf) (ReplayFast.packedGroup 6 0x13b403683ff09e2338c63e834900023564073844b03322ffc307847319ed112e27784ed153233e427284c719aa201a1ffc3ff00da0e4c00084f109da112c24e833923c2285c6778a1b1909285e1ff839307b20e4c1ff806d093a47842e485d1000213c4276843f06c233ac00483ef069a324c26983ca893b0ffc1c991e107261be424f82dd07fe01b4225849d0a7a0d5c2218335190211042768a1707de29742698a1b197d29762e486f9094231f403680010dc6046408984ed0b9e13a45408c3d1bd606643038be7039e494415f91bd0ea5285e1c986f9093e037407083ff0b9201b4225849d0a7a0d5c19a8c8118fa00046ac84ed1426340401284d3068e43640198e61083a35b224ecc8109e213b467784d319260fbc8f085c919d5112e1ff8c7d00da0e4c0008d59022613c42768611093a110422589f913ee11dc5fd8c450506478437f86f91bd60b7424f8607152604840e78a5d011202fa225c39307fe4784000806d18fa0ffc6ac860b06920e4c225849d0a7a1be416e86ad09d2127c1ab84ed197e11cc50b4cbf81ba038419a8063004912766ac800106920e4c0368c7d07fe112c308849d183b10fc1ec449d89e213b45fd83d909da13c423b84051f8e30a41418745093a158470c8e35046e376a24ec4f109da27dc24384eb06c2002400991e10e0e3072225c611022613c427692cd100e320419c83d9087e1d142b089f708ee2fec622844b07f219ac141880f27ba12749418c29152602242638a5d1c6208dc6ea4c819bc2125a1ffc4f309da01b42788cb31ab231f41ff8cc70c1611cc662444181c64be21ffc4f309da01b44eb89d509e232cc63e8393069200046ac84eb0d3a32fc2698c8107fe127c1a38123078611cc6618f7325c21ee21ffc4f309da01b46ac800106920e4c63e8cbf09a61a742788cb308820ffc27984ed1902275c4ea84eb068e330c19e87232522344c3844cbf89da13cc91684f1196611643738113259a11cc662860f17d63a0c62f9127240232b61368b0a995713bc2768cd298fb01b427784ed19a601b427984ed19560e4c8f085c90df21bfc000839300da31f427689eb13da33646f583ef07fe32349b2849f0c0e0d5c070806327c532161ff8dea98fb01b4265c4f109da333a036d2b900d90f3639286a087873a2c1d78e7080db11c41c980011ab213cc27883cd0a0a01b426684cf068e132c63e83c3194d31f66428d590c1631f2642c4f309e20f0c65b4c7d89e613c465c83c387860f6a265cc971932182c644406d89de13c4673806d19221364666860b19d101b627884ef09e632c41f7806d19c90f3623884ef09e231f41e68c9107de132a63ec39318fa2d2c2854c7d88e2356427984f1194e13cc2788cb70c16321465c46a1899e142a2b9c4430e1114f69b283d687f31a84352853687870d2400084eb0df21c1c2e493df0ae63b3a1ddc5c923c10e4e29e847107250e6e2d38ec687270e6c1e183491ab213b41c98ec107f239c41dd842919190fe600091be87270e6c000834700020cdc29e839b18fa0f0c6ac839309e613b464084ef193626fc1fc843f07fe075a1fcc4ed191a10642148e9c872735641e1839b0a7a31f427984ed190239b473b86b107f2328c7308dbb072531f61cd8c7d07760efc2e08e769953152c20a86b504163e3a63ec39b00020d1c1e187c28fcf19f43e1ce6d077a3b1a33ec3bb1b9d14f63f384ed09e2333c3e184ef19c60e7c4fb839b19260f0c19b83490002356427584770a7a0d1c403942b067a0f547368d130cfa32b46e047e787360f0c63e87e707de142c278872f19a131f61cd83c31ab213c463e8ca90bde325a656c6a10e1132a62788c87a572142c39783ef19e131f6305850b0e5e1c944eecc9907de33ca3e1c39b0786174e27984f118fe13c427684f319660fbc9868cb4873713cc278839b0ba60e541e187c3196e13b46598d59190a32e43058ca68f8713c427684f3257232ca1cdc5d3072a0f0c6ac84f3190e32a465f846f190a32b4665839b0852105421686b118fa39da1cdcc8709e6174c1ca8cbf08de27746568ca907360f0c0008d5909d6345c6608e9d0f861cbc2c64cbf9952321c2e9839507360f0c0008d5909e613ac27689d5198a19f46558cbf1a2e1f0c66ace9d1983106420e8e6d159a36123e1c3370f8532fe27984ed0ba60e546438cc5195632a433e89d507360cdc0008d5909d610a420a842d18fa344c73087c3891e0ffc3e14ca9990e174c1ca83c3069200046ac8ca909e611bc4038cac990f174c1ca83c3069200046ac8c8708e232a627984ed100e32aa643c5d309da13cc1ca84710c9e0f0c6ac8c87198e1a74901858c990f13b41ca84f30c1632aa642c72523fd174e1e183cd08e213bc2768cd309da13bc6ac8c8519ee183c5ff860b19f20f0c22c83491d0631cc27684ef0dce044c36a82b30ba62c82642c3c308e60f3263ecacd1a3e35ec1b8843f1ae5201e7608429085a39c427f8d8a89974c3467243cd89e213bc6ac83cd19ce333427784ed09e2338c30592ff19d10f3627784ed09e217bc67143c39ab213bc27884ed07860f342658ce309b23334674860b0fd34ae467344cb89e613c427684cd072a32ca1e6c3c309e613bc27883cd0a7a132c6488cb107de47ec672453d89e613c42768c9319660fbc8fd8cea89970f341e180011ab2)) (q (ReplayFast.packedGroup 6 0x113c42087b3063d02061fb800509e213b4275800109de338c4fc89f719da1d6c67780d917f602042eb873b0c5e04141668c6d0f7f0a14194473b89e213b42fd85f71f8e0ab46148c450582074470045d7800a0fdc27684f109d600042778ce313f227dc676875b010233bc15981050c5e17dc27684f107ee0014676800109d613bc67189f913ee1d6c67780810566041431785fb1f8e30a45fd8e8d05ba324c1cf920b07de33ac2e4942f241e4f9c6864105800213c427685530a9e041496b8ceb0e763aa420d8e76810313b42788ced000213ac2fc840524e218bc7e380810a9e4b5c67592eb0bad1d6e34e943d0c3e1884916839f24161c248df9426820b000427884ed0aa6153c96b8ceb0e7639dc6c88e55263e041475484131d8d1cee27684f10b522e7a2ebc4f109da31145fd8c2903da074470c85df1c39113e35e84a10986324c1ca93610795111627884ed19de0b445cf43f7800a000427584f107ee378c99f92b9192e321c19e83ef1a2633c42e491f1285e153c267862687ef001427784f10fd10f562e4942f0c4e0f0e2a785e6868b0fdc1a240af83762f3432e4005889e1d6c00280af000213b41e18335087e110c1ab83d523c20e541d0933f088a19dc2eb8e710bce39dc2ef8c9e8baf13ac1bc8ea31a32104c38484891d811116276920f187a000499f89bf08b23284222862b0ae6036404a87730e76341a2b9c4ed19462a0427484c7058e3a747368e4b0836089c6c2444589da483c61e84eb02261a74739870915020c3c1898d1318a2306c1bc85d687ab02bc002875b089e0f0c1ab8445087e000427686f90b920f5416e8c81088215cc9e687bf267e2a042748c3d0d960664a1082bf17cd1efe2e493cd0df20f5424f80dd01c2110464082dd066a13b4269862b0e0a009404e8d09017e4bbc0c98c4b284115ce23980ae878700041ec83dd072a4cfc28c86770785113e1d6800500024cfc055844f07b20f743e384850fcd113e2b98001075a4cfc002844f0d3a02bc19a843f08860d5c3df83d5190a127c07080dd072e00923dfc67d23c115ce00083ad267e0014227869d0eb602bc27585cf0b920cf41ee8d130ae51c1629185350c4d113e1d68005015e000499f844f0e0a19a433b87bf0cfb13ac33e86430e1212243e147bf80020eb499f83d507851c161d68001267e113c28c8005089e02bc1ee84430e091d6e23880ae8e77345420d8d128e0b19f41c686439a260ef468d43979d5239dc20d80331b210e3600084eb285e189c384854f09123b041bc8e6c800b02bc002838d23c20f6423883968aeb154c1a6800f0a6d0e5e19a85c90b9a000427784ed140233d488783ef0aa6153c64d83cb00ca2e9454c84e5281a50f43658bff19ee0b542bb8e50871b0cdc0028571015e00041cb838d080e10fc01083dd1bd6153c1e1438d815e11c41c645718ba20d541ee4519800217241ea93cd07871d6c1bc836f1cb10e36057800508e61164000860909de044c2768cf701561f1c1ee8355072e0e3418783131a2631cc617837904c61e321c6c001000a13b42778a0101561f1c1ee8355015e110c19b84eb0e12167429b854f0bce33d42bb83458f7e39c2002c0af000a00041a285f90bf613bc27584ed08e202ac3e3942f062608e46868d07185e08dc05e8d0e868b00042fc851f09d602ac3e3942f1a2a106c20b8d13068a345a002c0af23c21724000851f1b9a04cc2f484ef09da123c67a8a05141211bc67d8379070a15d42b8800507863974642838c8787147c2f483471a7e0eb41c6c59326320e32002c0010a3e37340028133800217e42fd851f0bd204cc1d683470785123e00085f90bf617a41f781330bbe0012099c4ef09e23a2c70c8ea300ea0ff43e587c10f9102be0008133091e1bfc05784498bf2496a057c6ff26f6173400080af0892154c1a6800f221d11260008449198637aa247c00109d647841ee833106aa00041cb8a5c889313bc27685b914010e5e19b8553069a0d1c007834882670e5c8f08395198e0d1c099840c866350bc2fc848e82670e5c663833100020ef4099433187ba0d548f0839f072a0cdc00084eb09da0cc422485370c86123e2fa812708a511262768cba86630cdc2fc84850a6e141c4df4133a3c20e541ee834706aa0cdc2758d131cce50bc3218c39027a04cc0a08de91b92368c70285950a8e0cc47308449091e1c22198c4eb1a2650bc27784f10662102c2f980751cda0ff4244873b0e12146431f85590c5a189c3828e70881b39dc75d840d083e3aa42428ec6872f331c00083970bf21bfc9bd85cd0ba232fc29b4cc78002154c661c54f1986399c1c08e7099870de41bb8eb4998300042a9844f990a3a441d78e76872f1bfc2278396997f003c1a68a5c997716e44df464387f21c248f08643073e14da642c3b3077a39720ebc5270a560d540eb4c7d87de334260ec6f10b71285e06e8024900f0a0c063406d80da0db41c18d3a80db39f41b88d46800300049b0880700da285a52ec807142f399c1bd8d46900f0e0c1bb8d36893b04846f0849e889f1be41ea844ba676114a1ffc58b0bcd0e5e22786ff07b90e4ea14853686930e5c29b406d89e613bc27884ed072601b41ff8ce3197630741c9806d09e613bc27683ff1976478427683ff00da13bc2798cbb0b9233d41f78c9b0692019454c434989de) (ReplayFast.packedGroup 6 0x204002818b01561f1a0c5c5f50bf613ac276942f0662483c18982391b2a342c6868c4118460a2c11b8d110326343a08cc11b01020014276839b089e27ac1fe84ed01020014000838d0736153c8f88cd902320e541f78c8c8233000425086090dc6046408984ed1982323426a84d3151633740c582db1729113e19c8337066a14f21fecdeb03ae0f0e29b839f23c10e6e040800519550e36040800509de13b4669811b0102001400084ed071a32041ec83390bf20d5421f89eb23c200042e6910f0aea330a1c6c395073e046c0408005000213b42b8838d0dee1be42fb839b001e148c4df87cd0cf90e6e19b800109da14dc2a9867d19190e36275800102360e342b88395073e0cdc040800509da0e6c29b85530fce32321cdc081000a13b44f5438d8bf2126c09081230f8e50ba08dc081000a132a040c081000a13bc2788ccd1bc6322463e80010b920f0c2dc91fb23e2037633b9246810311c42dc400581ba142c04085c901ba0e3400284ef09e2133c26c8ce507de3242040c38d01ba0204002800109de13c41cd82590236133c365924d074331ac1368b1a87370e5c1c680810c9e0004275839b061e50bc741862c87370e3406e800509de13c41cd83cd18d50e6e37380810dba000430480dd0736197c41787b3022606ea1cdc4590b710e3606e80810c9e001400084ef09d613c431583970c4e17dc2fa838d19d24b0c54b839b0e12483c1878313188e31c461682b904c60e821cdc4f1071a001406e84ef19d2378c2e489dc871b0004040864f072e189c2fa85f701ba0014278838d25860e6c08284c307fa17241f78a9487fb4b0c37384eb0dba13c4384920f061e0c4c5338a7114c616e49b7826308b220ec1eac82727050e6e00080810c9e0e5c31385f50bf217dc2f48dd30c5607d427784eb09e20e6c38482391a2a343403a83fd0fa21e1c0ed81dd046e0b1c1d0cd0f044634421cdc0dd0b7203742e48397098e0004040864f0c4e18ac00286090dce1b8c08c81130dba13c422c839b03c60f5422283a104fe49341598ad50d791116131939887ab0fbc61543a187de31ba1cdc0dd071a378c2e4800509e2325438380010102193c1cb86270bee13ac9ef933f0a32123a1c6c0010102193c1cb86271ba6037400286090dce1b8c27784eb0dba13c41cd83ad25a2041426385b908b20e84a1785c919ca0e346358b1b173a15e42d486de87431b9c27784f1061e0c4c11c8d0d18d6309c11b93988737000499f84ef000a13c464880010102193c1cb86270bea17dc29684eb073617243218708873713bc2788c9119ca169c73b83af24423a421cbc0010a9e154c1a2438d85a6497441d88270aee196a08dc50b01b9041627784f11522378c53e40dd8102193c002800109de13c42768ce301ba041408d8a93071a189c2a987e719260e541e5438d8bee17e4720411b89e213b467784eb098e345c1ea84f109da33bc2778ce30dc604640898ceb02360e6c649411b99de18249678c45058e062a082c00509e213b406e8cef13ee27e42778ce30002182437184eb0232044c08d85530a9e47c4675838d19260b7c66086430b4e0e842428104871b12841ca84d51526062c15982c7188a038c2208405089d062e56a925c82371284040864f00020374315800509e213b467784ef19c6182437186270bf2062c649839525a613542208bcb1526311495982c719d6497441d883503c61e3c3bc8c2902362c720c5c00101ba0204327862709420eb427482df068e13bc27684f1000a338c00085f90bee0b741d085f501ba33bc4fb89f90102193c2758643071a172467585a7020b0e5c40040dd800a0414222818b23c213c427684ef19c6134c6498cc109ae2a4c00081050d3a27dc4fc8deb281217e45fd849f011603749a885d6831713c4276800509de338c0008105088a134c649818b0a9e47c45ea418b89de13b4278800519c60004040864f020a111424584d31926135c549869d0e76175c958818b055a31142b48bfb057e38ec1de8e548ad313bc27684f119c60e7c4fb89f900021874a0485690a6d1cee27784ed09e20014671839f0002041422284d31926135c54989f713f2022c5fd861d281214dc99f856989de13b42788ce30cfa15a41ee45d7800236441de8d091ad9111627784ed09e2338c34e86d2820b13bc27684f119c61a7400086cb020a0e5464987e707ef154c8df4105a6a617e46404081800a000430486e309de13ac08c81130dba13c427683f719c627e44fb8ced01022a4c0828bfb011611141598d5119de1a74a1e86190c3e1b2c39d9353263e0e7c68385d68e771a74a1e86190c3e1b2c8f5935302460e7c2ebd20b0e1111161fb84f1000a13b40408a93020a2fec0458ced000211146b485d71f8e01ec8e045d789de13b42788ce31852474470081d1188a038c227c6a90559111616c82cb19de31b430c861f22420ca2082c3f709e200142768081152633b40008621050633bc2638105088a0b4c1948c6c888b00141fb8ced09da13c40408a930002188467784c7020a27e430d89f70c4637ac2778ce31c96474c274410589e213b4000862119de182437186dd05661af441a88410f321ecc7478c6d05ca2e7c6229311038e2f2a040c3f709da00142788ced13ee27e42778ce30002182437184eb02261b743ad8cef0102188c9f28c6d088a))) (q (q (ReplayFast.packedGroup 6 0x46e0b98d4a823313e427d855b06b639fa089c10502262ee46c38b6700a600cc0808067159a0f2a089c3851a95041672681ad1d9103860d48ec8819f01c403780ce81bb17b42f580cf9c2a2b8c74f40a186464042047c25f03a218dc34a870d0c1a03743c48823106a084c10891330cba1af435d84210a7602843ce8e95052e0a5406781a90afa00b40a5808f0ed1028630686950e1a074412f80dd106a1aec35e84a10c6e208c32e856f0f12084c89984590422022408a80e1102a07d411a864f0f1e09047278175014204743ca85bb0bb611b40828dd9050e030a082cb2315ea1cc42f340e184be074412140dd8f161e649f640af895a20a2046c4af107901b63f087d880170a049334005825e195a000c4f300020014277800b00da13c4a21400180da002c238806d011a1334005800500024ae441084f109e6316c65384590dce32dc97f80650a1618ac65c8a830dde0b4c9cc8445098e096460f8e4b01523ec204cc56106b50236046806d001611c400285d2811b002c000933f011a19dc1a2408d80da002c26884cf08e2000427886dd022613cc371800500da2a0c63f83ef01c232d431380990396316a005c06d020a1424266806d020a0374057800114ba154c91e80050dc613cc08986dd09e2002c62d8a8301320232005c00114ba154c03681050f9a002c00285b9011a1bbc376852d0bf20e9c225410594ba00042a9810509de13cc002806d09e232c408c92b12671046626c85b925421bbc2248626820b142403640e18a3a001475f8cc081bb134428440999972329c30484c705a64ae43158cb703c602641318c1e815f1c942678506811b16e428492a10d8a189a040c0e1142d01b6036808114ba0e5c00080dd068a02061cb936080db01b4276800509e60e5c2788cb3000202042398cc50c4e18b47418c5f195a044c36e8db90691020627684f309e232cc2fc85f5261d00160408cc701020014377811926f60414057808d0de2075c099811b0b9e0f0a08dc005011a046c0004133800a2f5c0574119815e00145eb811909e20414276808d000a00046498bd502371ca439186268233041427884ed000a00042a980af01022f5c64987e70d8a33bc6608ccf02321032040c0af000a2f5c27681050102000400286f1011a02bc2788c93137e27048f083dd073e4cfc1aa85370a9e0d1208cc5ad173d020600080050ce6041427581190d8a0b7c23b86f101020f7208cc7e7000a2d2c1fb8000820b023400280010e561c9408c8505020a1f9c2a98626820b02bc00281190a0a1c94397872b011a1bd4376800108e2189c2a78de309e2325c64a8c89023604142f88e40823713c464c84c70aee3b0208cc0050e4a1cac08c40af800a04cc39980af0236023427784f1074209640c5413389da13bc08d80af026631cc1368b20826713b427780050236193c04680010e4e1cc467c862719ea0e342a785771d9d02be099811b000a13bc2768331032633e4393872318e602bc67a41938662046c1a4882f0f66208c3c58133000a1bb42778113023a13b41c68c7303260c721c6c00509de13b43988cf50b522e92198c11b069220ac4098133000a000430486e90dc613bc089811d0dba13b4198913919e90cc6391873119f20cc463943498002182437386dd0cbe0e0432e43318dda208c412882f0f16206c3d986bb03274d1415982d305762ffc54c8c4923924e440e78e4f185d04ce08d84f1000a1cbc277813319ca1ccc63580af0002064c2a78ecf0af22c6a099c471026502be00086090dce044c36e85df015d064e00287250236193c0468627000104ce00287250236193c08cc08d0232000208dc08d000a04cc0c9811a82670014099808d0de2000427784ed1406280467b86730e5233d466383ef193615c41a491e083270964099818b8dde11c405593350185046e0028133011a000408d847125721c9408c413389de13c42768ce30e56339a08dc0050dea1bc4376800109de13ac2768cf70ce619c433a8e35070238aa08cccc70c4d023600280010c1217ec08c811b0e561c94399813308b211c437786e709de044c36e84f119d231ac673818b011a13c4277819318d504ce002811b0e661c943958119000217ec37786090dc613bc08986dd09e204cc6748c6b19ce1424250818b0132064e12c826325ee309a0c5c4ef09e20acc16982bb1522472462140998d7a026418e4133800a00042fc86ef24b5046e08c80010bf2001437784ef09e213b4671925b09da046427780050002147c37381130ce6046c9b08132823719cc391873118e633e467b845919a618ac0f18c2f088a098c54c93831d8620bc62487b305760c7208cc11b000a1bc400091e1072a046499f87e68237046c00286ed0de200042fc91e1072a046499b8e410936048437784f109da324c6468c3d08a619cc99f81330e4615cc31541338a3e149c2c283448237001437686f1000217e48f083950232390439587250e6614243158459267e1f9c23886e709e2322464c8c9714fa313c22281e31831046600286f107ba001408c85270dea1bc427591e1091650940954119800a00042fc86f10dde13ac1ee91e10916496c040c6f50ea1001600084ed000a020408d81190a3e17e42fa818b1956127422991e10b9233646e681330af62c4a0c5c081000a13bc2768cd3000204642fc838d0236) (ReplayFast.packedGroup 6 0x566393826e82ab17249e8414f815618fc2398452829709945e741498e5611bc2dc4147a492178209cc0a9242902d632580b4826f064c82441338b3a12241d440ed8b0650aa02dc05b0b420682049c5fd080d01f6100820b041e3ea2038c07103fe082487a40719f7e07e47d940698c82203a027c45f0cc501260ef8fc680631cb43df400380063acc0278eaf1d7236bc0248e4726ae37bc0d4854700d200c4188830f05f20bec08086ad1afe00b40a58765100a0efc2db400380065004039404f8092391c083804e80d30c4418a85950b2637bc6af8e84809f00c4187831100920be47234049800601cc09182b3009235fc027807100d203b403e40719a120422034c03100d2296411c831514aa054c5144069809235fc1048dae809f01246bf803106220c4c18a8ebd041a36bc016854b00e201a43b087670ed6202c75c86b30a862f644a38bd317763a5c3288e1100de17b4145804e80e30acc76940499b5e000c039804900e201f66848eae80e3000c03980490aa60c440188313180e38440fc86fd0dea048c250850700fa01c435b8eb880fb0acc37e86f50da501c6250862f17f230242fc84a30936300a027c04f1bdd012675e831100620c4c6038e1103f20acc37e86f51d721b3c35981ad169900c611c8127024607d40248e110ca23a5c0188eaf0266391c0388d7f042e087c6d78e291d7a05c4654854b103e1dac03e814880e336bc0248e110ca23a5c0188eaf082e04cc72380ed00e207d411c8127024600b4049874d0e9e1d9c40e8ca91d7a4cbc714817100fa051a099c1230092384432880311d5e3a5c0fa8239024e087410d82151b5e3af46bf8e290a9610540388171269100c60248e11024e04cc723821b006104ce09c8ebd009238443288e9703ea000c0398eb90d6604cc6bf81371b5d04ce6e2851f026504de2f5841d026d04e60018d0900e504de2a5802d0c2e4d340344049809236ba099c3c90695030e3e2823080930d140248e4700fa08e41888313062a0a2c6d5407d835a3ae2024c239024e048c6d78049044238a411b81711d7207640d48344809335fc6d7802d03ea01f406182231d7a0c842a587610ece202c75c85ed26ae37bc0018073006a08e441c85951d5e041c1e48fe900ce3a14024832f02bd030e6d78239024e048c1898e29046e04ca03ed3571bde36bc0d48eb88007000c75c4031842a030a001c33b0006185470840039b5e000c3b8876126ae37bc2a28031035201f40a740039b5e4d5c6f78545067600c40d4804b00fa053c3b387a50006039c08081031c8e3abc14582e080074d5c6f781a90a8a00c403e814f0eca201419d804b00063af471381a90d5a04dc723828b0d6e063492b8eaf1d2e0564742413786220c3c6ad407d8676012c9ab8def035200c40018ebd0a8a049c1888123061e07d40fc81f71c8e38a4080823d05fa058475786ad02960f0476a4003868a04e47238daf00620c742178d7f08523abc20c8e9700fa194470883490bda15141968239026e16540d4814f0ec21dc43c1875f02ba3624001819702aa07661898aac82bb08e40938123046e38a41109350827336bc018831d08323a5c3288e11069217b43048545065a08e409b86fd06221bd418a82b30d6606b490386cf0ec21d943c1880502723a146ca8def0b2a0a2c0ec875f02ba2f021a4c2011b5d0c7618e8345a6ae37ba0afc783026e17b4037875f0e6e057c6c4431d877a0c72198c02f1b310c766d78311062606a45df81f5041e08046bf8c071c210c1627c931c852f01541ed86f10e0e174497d85b8852b06fc213807885030484156425f8e26033425a83fa848735746c18dbc847705a40b385251d55023e160808e84274eec0ce41d98bda0a2c0ec403d807a3d92108c075287d0776382822a83b7076c5c482bb16c5076e16882b7187d075e2d4874683273eac87d81ff1f99062e29585230b0d04d609f93e0823b30048ee91e481d31904129407381d201cc08e8311061e185402593571c06379c1458bb51c7103a66d093571ba101ce0fa811d1b42344c11c830506260c5418786151c0603a45978b5100964d5c0448de705160a440db8e390442089c0808e231cf228fc0b8854b0bda04b40a480ef0ec21d4c3c1873d00e6076a099c171155903a630a8e03047208dc71180e91c72088402540e9823a0a2c074411d809604cc11c8311062a2cc411c8311061e047471c86150202380c17c82370442388a099c04b06260c445a7811d1c72368411c81330442388c0b88ad682670c4c1888b4f023a38e41878bb4823b36840d68e74823719dc94e411381520c4c38481131091046605483130c964794384811384ae09d41528dec820b16542db40cf819e36ca070c67708ed033e0828bb9019e03847378d4b1a5e1d944028d611d1208ec764409989f213ec04c410581c2500473740cf819e39bc070c37b1a95033e06780dd806a4c2a067c0cf01c237ca067cecd0226083c067810516ce3a2419780dd0a96014c08e8e1502361e0c2ee81dd0aae04641448d751bad046e107802d0a961d840a68133023601e46eb41338a96083c0168761029a1d2408e80cf02521c04292851d0236375c0df81691a96094c42281811d622ee43419292823b014c107802d16ce3a2419780dd0a9604d414d81a3033a164429281bf1bae04643af8761029a)) (q (ReplayFast.packedGroup 6 0xccc19a833907ea3a6c3f187d50866190c1a99193085e4582321c335066e0ce47eb83cf1f9d10ce24c833b13be27c40ea83350672022421983530c3b0dec7b345e9885e040c7eb456989320eb419d93c6893312644e38a1f066a0cdc1ec83e513bd126630e83ad09b215a451288eb05b6190c03e891d061a187426c8a25099a283434984ef0bd20eb42b484a1143e12644f8833511d616a4606883f106a1e9c3fc8e9b0c662ff44fe46438c3a136451284cd141a1a4c1d685690942287c169812d11d616a4984461da7661874392850a8c3b14cc2908627138e287c4f883330672289426185a72356460c20c91b88c2f0f9c1f989da8c2b275c1f48a148bfb1c5c6c943c1866a0ce431a83c085cf0b9c28c45f58bea0fcc5114465866e0ce43fc93430d26119229fc335067218d431b853e8bf30c8c70f45f78a4214a42c545f587ce0cec4f145f184da4d7a2f7c1cb0221151622f854503aa11742bb8bc28bd7044439886e488bf0cd419c86350c6e117a2f4c70f0e1a287a2f0c2eb17d1177e27884ef13e917761d693808bb70b1c95145d7866a0ce44aa8191139d0f0631b83c08ba70cd419c88f7032224322e7c3350672229c0c8889687fb0cd419c86350c6e0ff22e6c1d5099516164fa819112b9150e12e93a283ab150c2c2846103a90d5619983351c1107560ea83548b6f0b4c12f4593a81e21f22c8c38122cd1516183830d00fa2452232ca030882260a1aac35513d911762de85bf13ae0e3448a41d583aa1174232854483ab11640ea85858b0a27e44f2846b257227f22c2c46713c915d691587ab255915ce43e84df138115a644284db138d155e16888d68a8b4ae44f8454388b2075619a833903a9150609287088a7f24940c889388a7b1534954453b8a9217b41088787103e3772128c64104a1146606b82a88a0f0d941bc919489d70f644e644d78882139a267c7111c25132e19983351c5d0a060ef8251049e1bdc14044b7a15e05cc82c449d830205ec7fa449b8b7e16f4480838d136912662df85bd13be0e3448e445b8dee1bb434443f786660ce4207917f07873f8420d91a6878325ac0c889fe822304444d28335066e0f641f38996874f134c1fb439b866a0cdc1ec4111822226c497f8335066e0f649e2439588b23e721b9c4db276504461b9886b00ca044419d93c482230dcc435806513260cd419b89a907ca04421b9c39500fa23f41868373073626b41e0870d07860e9c4d2845b09321ffc3cd93111199126627784f31342378c4cb445b874e269422d899d08a302ac228445b873626b438683c300fa23f418683c106720cdc4b7844113424e244cd4395866e0ce434a8394874f0f0c1cd89ad0e1a0f0403e88fd061a0cdc19c84ed025e13041d385030fda48743fe934307290f0e03e88fd066a0cdc2dd85c307ae265a1cdd2b9134a1304097871100fa00641998529066e0ce44cd8499088225bc06582c70d2a0e6c49683c3133a116c2818bf70fda1fbc3cc922b1d2a363c0e78089083a10bc7e38283222205bc4a882371f3d12664cd92b9134a0ce44d083a1029e26721d0c4c1025e1c4422d8e9b264a140a1b9c0e727010cee19a8337067504461ec899680fb126403e81c71362044424d81c913520e344cb8335066e233417f85a9228a0f3c8a541118936126403e81c7136207244d4870f071a265c2de84f310d60cdc19c84411342033434984b5119a16a4606883f106a1d5c6c68373134a04443fc83c10741126e03e8499038e26c443582db119912660e3838d09324bfc9e24499934a0e344cb81c907d626a203ec1c9038e0e344cb89a900ca0f944c9407180fa01c2247c335067213b427884f313ae273c23881d488a30cd419c847108a1122613f924c88bf25840c889f8889f06444a9444b8c421b3a224c5a92681109e2138a190e36287a213c7150e2e2852210cc371e261adc70f440d85ea49ca1fec863032221d21fbc337067214421edc3db098e13044f643db90e612e443e43c38672053a1e0c335067218dc31a8951032226721d3c46713350e8695c89ac8737022c3088d50872f13441a4438d8baa0e321cac96f0d2611044d0438d866a0cdc1eb43558672119c235845d1432053c4fc434b86961b5c830434b834e06b4874432d865a22321a4c0d909310cbe1978872868b0b1446b433b8b920f5a197c32f13da0ccc19a833707b227341f183cb13710cbe08a80d712f601944dc88d7065e0ccc19b82b7226d0cbe410899a822b045449b810981360422074c1df01d10a564ab819113c9045608a89f3052a0b5c46b42958a6607d429081150c5e126414a89ed00ca17bc300914c852b04544f9849913d2129c46b90330286229208ac1f50a66148408a862d0da904560fa849913d214cc011829512ae07bc62a897b0d2e074419c8031029e266c2f789e504b60ad44f68639022a1ed214ac1f50a66008c00c8fc703e21a7c971829500d10cb644982c911390c861908b2508d62c4a190c46d08ce2c5a18ec2bb27d50b8605584731b3508367de9037041e457a0fdc1fb041601c20fdc1fb1f3207f47c441fb83f6083480d423d84f24a3a10ec2bb2681085e25284bf096e2a220ecc3e7180904de7d58136832f3f847c982011f5d064e390862e831b1bfc378868c82c3150429f90470a7641120afd0590caa41720aeced12365) (ReplayFast.packedGroup 6 0x11744eb833b14290a3e146808d0c160cd419c8191046a1c3434a828f13ea034446d82c527d61af4098883500fa1e6498285d2851f177c146808d10960a3c16288de851f212c31a860b0e1a1a549f586bd026220d403e9343073624442e189d2851b03c41cd89e3051a0f844e5428d81e2073c0328888839f14cc29080f10c4e0a2404681d50046006400f852f066614a419c80cb039e27cc17e82df143a1c5c09785030fda1fbc3fb922b0f660e9c1e0807d034a24841ef81f312d605bc14680f3011242a40a988b6851b0ccc19c828f051a42f48608419217d0f7e0e780f1078201f44908111011a0b7c50e812f03aa1c5c4f982fd0a061fb43fb87b3074e1fbc915925112921de4139848f05660a3c19483df1212278a247c1cf01e202344f982fd05be287409781d50e2e140c3f7922b066a0ce40c880cb0a66148431380f3011211dc1fb43c1811a03c40e782df143a04bc0ea871713e60bf428187f70f660ae43da826d116d0e9e097871709da0f0418487f9074e248403e82b9063d0e9e2e185bf13c60cec51142df811a03c41d381cf091e0b7c38a87190bde288a247c33706721a4434b8a11099a125a16fc0f1039e0cd419b8433011a03c41d381cf13e60bf41e080cb0936288c98684cd1422123c49082df00f9123e27983090b861ff43d3848e893713cc046830901e20e9c0e789f305fa0f042de87fd0f4e4ecc2668a11091f20a4227c45113fd0bf619b8339094212bc25d8a1105fa28720e7c0e7066e0ce40e784a107b612d426389e905fb125c376850a839f073c1cd89cd05fa04b408881cb07d227ba17ec39b091e073c4e68295011a1c3417e890b00fa0b1c046870d28090bf6163869501960c242e186eb0eb203d20e7c5330a4203c43138695011a1c34163860b0d7a20d43cc8e951076209c073828906660ce4227913f09360bf418b807d094a0ccc19c803d039e428c94790a9084e08dc1358896894b0c5c03e81d506660ce412c865f0cc24bd477090a30c6e15bc56e85ce89371c3416386950c161af442087b30936096413f92430221126e163860b0e1a1a5435e88350f323a540e7822e889f1a54046870d058e182c35e883f0eae022407b443387b2278a1d3c0f108661a541d389ca886703c4227843289330f844f1444f889e132426289f2889f272c26389b8886703c404683a7139626e438682c70c161af441a88410f321ecc747807d12024c4446843a781ce1772078c0f1074e0ce47399380884f23cc492815311250b7e15c83fa852b023419a8339052908b638a83350672126c3fe86350c6e113c4dd40f181e2007c00892bd25fe019a078c08d01e208b450188df0e2e0754199833705be26f403283cb10f2128406582c300090b7e19a91fb07c6274a116c0f1045a0b7c2f7843303aa3f143f687df09323a8419d8426893310cc04681d5066a0ce44dc884b137606442b489528867128c25289b8884f02340ea89cd1096161216fc22d01e227042f7808d0e320cec4eb84330b86072448a422d81e2023411683ad01a20a241998337079612842b984df0bde1c642c983fa845b02340ea82df045a21cc2fe84a90fde48ac94c88d685bf0ccc19b82df09be0f2a16fc33b05be0f9c43742df83aa0b7c7ed807c85bf128c09781d5011a17f43f7922b24a2212c19d82df084e3a0c4794427811a1c5c18481d5084e175c2e18ecb1d0614fa213c1d50e2e0c2431b8ecb0b863a0c49a40f1811a0cd419b8339084e03c424c89ef142a282c42584a313f606444b286430ca201f448c85c307b2276a328c1d504c63b5c15b88e68c870cd419c884b13f606444b2863706120754765806511011266078849914060fac30ac39b13a5126624c839b0c2910ee1fa843a893302340ea839b093216f42df89cd120a212c251807d0b0b175c2b4c26319ad126621383eb09310a5631a8637052912661cd8309011a07544e6884b0bae18dc765806510dd0b7e7ed811081e30e6c078849905be15a42de85c3123115a6213843307c6280a24fc335067218d431b8584893327041f589c485bf0e6c07884f3084e0c240468335067201f416f89b91382271424d89bd109604c425186971376210c0c887ed1a42254a16fc39b01e2109c16f843314060fc4505443387c60c24046845f270e27b216fc5bd07c62852078c9d713b60fc44da408d811a271c2198a19066a03c48fd83e313bd09be19b8339093e0b7c24b422d89be4eca078ca1f086603c450c408d886628640468a1f01e30fac1cd89de811b10cc50c81d5066e0ce40468441074e262c512871127661354442812f058e032c709408da766283429985210932137c442808d0c5a03c4741811081e314cc290852f0a5203c4167937881e310cc50c89f109460754943408d910a03342198a19025e1c8c4f884a30676277c0ea826f045a11f404580f10ea648ac3ef87ef215a1b6404687e509b30f3c321422d886628644f884a303aa08b47e285ee845b10cc50c872313e2128c0ea8e83022208b41599286845b10cc50c86cf045a1a7c4c5426f88662864442812f03aa008c0088089013e3a0c0888fc50fde48ac07982b304de4a1224cc43300ca1392219c4990ad2271c98684d9099a2834228843313f9190e19983351faa10647e04433893215a44e39323110a27c451284c70a661484313833b13be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c04683370672182c4c78441142213941fa844e80eb14cc2908627000e02341998337067201d48b691710c161054300841d131e04547e1844114220fd44ff809b08a2139203ac335066e0ce403a841906ca463203ac5330a42189c19a833706ca463a00fc007066e0ce4047833b003e11041f08976803f01d404785330a42007c3138195261a0cec1d6808d066e0ce427380f1022206940b791a0834b0cdc19c84190bd10446199833722e2182c24c40f1803e01d404785330a42189c19d808d06660ebc1d981110c16462a00fc08f06760eb400383370672069407881cf0882138c932801f0a5e07240d041cf93060f8c4bb41a5811e4c340cac08f06760eb49e1416f8836040c7ec411586660cdc19c916f233e10648d1411194220e244f140f181e213742ee40f1a61a023a057c63704c6197a047ce3d06a901d604789ef00ea27cc003897b0bba0bbc073832f09ba0fc44f6408f91ae02342f7871900ea27cc19c8337000e25ec22089e903aa023c43980d705de045425084dd13da22941368cd6811f033425982cf07f501d603a85ef000e25ec14a808d0e1a023c03a83070676273419c8337088227a4258869309de072448585c30ff220d42ab8c0c80eb27bc19a833707ca13aa036c2db11ad001e146806d000e023c036828d000e073c03a808d0e1a21cc1cb89e9096202bc07881070666235c162913c81e30ccc8c140af90e60e5c4f484b10d2a0ebc97687df106a0d146064075800e073c439806d075a0234146870d0a661484078862703aa27b425e80750c02023c057811105e20cbc270826f0dda4b12057c21d24463f1203ac33300ea023c8c54075875e01d4047c5ad11ad01d619b91a4800f01b414685330a4203c43138289011a008c00c801f0a5e0cac1998529066a0cdc19c860b098602bc0f98075032a01f40d2816f000e0234146806d098602bc03a8195022201f414480230a6607cc1d6852101e2189c274822d011d065618e845f032908b617881030461065638681d5063a4dbc4b0883b04c60f52047c07500da0eb407884e9015e0a34046860b0a661484313828a80eb0234078828d00da02bc2ee83970512008c29981f30986182c29086270032007c297832b066614a419a8337067208b4047819500fa06940b7828b000f468c8d691852332441487590b50be601d419f83410ab6165c003428b803214a40b7802306660ce40839351227e42a41608426845b130c305870d0d2a0ccc19a83370c6a18dc24f80d1045a49ac1ec85d6832b0e5c14480230a6607cc261860b0e1a1a540ea8337011e044439986e505e209649c1882d104a1f5c40d86b9046202240818437076e468a047c4c30c161c340ea936f1076209c9c1826312ba11440478958815f01b414684c3011a182c299852101e2189c19980af067a4612057c28f032a0cd419c819100da0a34261808d0c161c3434a81cf0a661484078862706120a2c1cb887509e202bc3fc85bb06660cd419b83d710de0cf4935428b832a0cd419c819100da0a34261808d0c160eb438680f103aa008c274826f0516044418e936f13f220ec41392f504da22b2147c19506720a3404681cf00460cdc1fe839705ba117c18e811105171bb41e8422d875e4b6c3ef8835077a1ae20cac06d051a130c046860b0a661484078862706660cdc0ca91a3230a0edc8dc4195866a0ce40c8828d011a182c03683ad0e1a14cc29080f10c4e075419984e709c2041c08183f7227e141415d82c102220ca41398939011e24f2057c60b0e1a1a540ea8823106a4bd49b786bd04b20444159924c811f130c34a8333066e0ce41fa80af22f246843ef83b7106a1ae2036c08d051a1c3434a85330a4203c4313830903aa0cd419c808f05160e5c14789b9137a182c277806d032226ec31a93cf07ea02bc8d387e30f4e1414413822d0ffa196c4e285bb032901b614789b9051a023c145808d03aa0e5c4de89530c6e01b422889ba851f023c1b9828b851a02340e788730c1614cc29080f10217189c19983350bee386a047c08f039e0234146887d10e6182c1ed870d0d2a0a2c42b82c527d61af408582988517073c046828d10fa21cc18e807d10b6062442b408f851a0f041a4808f13da280c25682de811f0f041a4828d039e02340ea828b065e27a4253828f12ae023c17e893705e20442145c349011a0a34299852101e2189c1448023003e14bc19983390c1612e418e8b6b051e01f40f981a5220a43ac145810122b50f0619b833901e2019427082dd0dda023414689b913820c74088802307820f4605492c504f2302a1e0c337067203c403284e105ba1bb4046828d1372270418e811112a6023c9628930874f0f9c4e6431d8d2a04c418e42fd8576098c76b42df851a0234147869508be280c4b084ef01a2023c4a082df25b60bf450a833b13ae0f443868695061207543fd87f9104e20d49c1936f04b217aa17ec60b0e1a151216fc60b0e1a1a5429985210a5e14a43ef88350d7a0b14471406d887601b4057428f811a0a3438686950612075419a83390322177c147829513da27a44f280d10736273416f87fd0b86242c03e82bb250d0b7e90e87dd0f4e140c96d810d079e10f2147c335067206442ef808d051a1c3434a85330a4203c43138309066e182c14789f908be280c05783f50f4e46848c987fd07a6) (ReplayFast.packedGroup 6 0x247c14c88f085fb1b4c34e890e81431a54984409f828204f404f823d11e9027e04f88f11d06247c0508285117204f40e5888f122e16a478b409f81420a1404f82fd11f102860508307111d08a60a0809b05e208a2183c91b027e09940e58917031615e481490c9225e06a445c40a1860e027c47c814104fe23c444781d11172050c0504307813e23e4184830711e10c2613f82b3013e23e40a0830911e208ac741891f058e21649f287048613027c47c82bf05822164206891e860f0af445c42fd83a222e4447814104ba050c80742df831615e481a42dd8e1e112204fc141027e027c17282ab0dda16c204fc141027e0b9c04f929705561bb4194891f05ba216447882d90a6a148c09e80310c52223c84f903902e63d5a16ec8f10c1a0a1448d409f85d2247c4788141027e0b9c42c85350042148c00789070c5e027c0458611064605047d9813d1f464a3c47a82371f7101f6071807c8533050409f82ed252d0a5615c80cb07f64bfc48f84c7120d0256000805d01290a3e13986e4851b04bc26091c48517000408b8f7284df1bbc1728328845b167c6b3421f837e073210ec6690ce61c220eac40f08220e541e141cf8e2622ec18d41119c5e0ddc08841a580021a8c3539436832b3bac79c85f31ef1053e42e893f095224ea088c38306da3d62047c4af098e12ec67c407d828204fc35482b080332c4c5188af326be2c62008c0111e9a0dd489d401186d60da47a94007a04a44ac0d490c68003000495c808f00220754265800700020ccc19a8e090d0601f2008c00103aa0cd42658475002222c445691fb07ce228a008c1d50996000423a8339029e0064008852902da0cd408891fb034a06544b083e712a90696000833523f60754265847506660ce433d8683017a2b740d24195803214a40b681c9066a47ec003819502e6054c486890506a64082088c019002214a40b6852106660cd42c4811102e61b6a0cac00706660cd4843836b210905be7718fee82232e346ff8375214101f679e83651e7d008ea098f48802300040ea806900fa04442658011000201a4851847504fa0e34000800706660cd419c81a5007a19dc7534011800201a4851838d08ea09f47e380a900fa0cd40038023066600440ca809f01d2086c10f9123034a05bc00381d50666106420a910919ae164a0cac00104fa05bc03490a30b960e3423a86411f8e02a40a883350626001c299802300320ccc00893dd106e07c40ca9123034a1064712812a834b0e9c4f64195800214cc29086771a560894317407d80fa428a088c0a900023f1c13e83350672064400381d50a66008c19b84cb08ea28544f7816f1ae211040f893dd02224ee4440416f800e0ccc19a8339223644441b58f40822302a4000827d01d24f744c3410b8c7210ea003c0070222042c000816f115a09844b080690392428a0b7d3a50001001e088810b04b200040ea816f032a0acc003888d11ae099c13088bf1186188432082330d5e026c4638fdb10ad065608581d506660cdc94383e707da128419d83cb1369001e0b7810b062e096400082b3059e0b2415b800704c20cb4428862127b1001e0b7819502de1a7c0888001034a249442f8069000e49920d2c729089506560008929129a219c310806901363c520b7c16f0bea042c0ea8335066e0b4494383e7097213aa0b7c10b04b200040ea888d11ae23bc1338261097222fc4619287015203a415d88c6822314cc290852f0a5204440ca816f11c506560888195034a05bc50e41a582221484294858902de042c12c8001115a099c130894112c21904046419582de044408587130a4214a42c4830700020cd419c88ad142a053c2bd845d0b5227e48d793f71d9e466c406843908c905be19a833707b2185a08ac06509c1044695c8000821714842f785290b120d52078c5890d19023e19a833707d20fcc1ec89d6811b1c849f940758df21b4200fc3f50869001e0df90a28003023c00383350672000437f8cff0b99000600087230a4214a41ff400788a2000400f8521066614a419a833925fe26ec003839b136a0d4c8b083790b164642003c01f1372472c003406d8972335a003c01f000e0cdc19c8973088226f2000c01f000e02340ea8337067201d44dc897b13e6110438689e9000227b4032887300da1962000c07513e6007c4dc8335066e0dcc43984eb00020ce419b800712f611044f48693011a1c3414a83e913de0724485830d0b861fe43d48e8f0bdd01d629985210c4e01d40858365066a03c2085c075066a0ce420c83650c3903c61bd8f6e80eb03c403a85330a42189c0468333066a0ce4085860b0c0204540889160822b182c19a8337083a0f6404d84d913c5042e2998521021503c603a85330a42189c0468333066a0cdc078811502de06543058889275612bc8b283cf086506561998339230a45e423d8879098e4eaa0b7c5330a42189c003808d0666263c4bf860b095a461208ac5330a42189c003808d06660cd419b833908820f644c789770c1649aa078c01f000e0cdc19c80f109ae25ca078c0750a661484313808d06660cd419c80f122f245843058111879e0e6c4f140f18a661484313800706660cd419b833901e249ac08884e508820e6c4bb4111866614cc290862701e20cdc19a926b099a114408883f50c2904461998337066a49ac1cd89ce81e3)) (q (ReplayFast.packedGroup 6 0x27c0da81cd067e0e1c0eb88ed118a233c38982bb0776234c1d883b307c64df48ac88e109a2214a19fc3b7067e075c0a388c911da214c46282bb028204f404f888b0782054c46080b511b206d40e680010a6a008429185310a561cbc99192c311aa101c1c988dd07ea451a1e0c001013e06d429a85230a6204f42959093039a4c8c7248392876f0cfc42988e107da0ebe03288ce874f005c295836087371de404f8141002e04f42958153118202d41cd890911a60d848fd439b828204f404f81531182238427681b9268618cc1cbc0a904ad0e5631993ac871b12f41a9c4b9136d0cd60a0813d06364ab412c833511550cfe0eb814701ce39ac476833f0673050446488c511c21c4c7478695019613043d887a90f561d5c3cc881b1b1e0ce474a433f91da051c0eb80e71cd6050446488c50e263a3c34a87b10f521eac3ab879910363a54173930d09424a9419cc6bd0112080c304823111790cae04f813d02a601a446042e7813e06d40e6427b898e25e20ebc8ed028204fc15480d710a6051c0eb82d3119108fe0a9888a83af050409f82a901ae01f40a3832b1191051e0a0813f047e222c0a382ab0dda0cfa0a3c23f013e051c4458153028204f446281dd03ae22f40e8907c847f051c13d809f027a04fc11f82e70b520b0419c815306a50b9e11f8147013e04f409f88b5131a054c0c4906f20ee06b47f5423f828e09ec04f813d027e08fc45a815305ce0d521a2d06f03523fc2173c09f028e072c13d823f116a054c09f813d00620d240c58c37035641d211fc141027e0aac34882e700fa08d404f85bf027a1c3c2d4823f068a0d4e7fd81a720ed08fe04f830d028204f472a909d21e6054c11f88a9109e1fe425a88351819051e04f827b0b7e050409e813f06a601f4173837312b6218444a8969118212d416d870f0b52427481b8175028d0d4e13d823d12d223041a985a9058109460a0813d04a10cde291813d0a5604fc837900102ea05c4868833721850b0604f813d027e427481b90d303123d540b9889884f7072c04f813f115e2884472827b02a6258c1b9898503120b14800834102e20b021b9c141027a04fc15582a90dee4d5213dc141027a04fc13d898505ce21fc16d8355a0de3fc40d4909c84f7027c09e813f03120b148374147828e3032128c27b04a108f60a0813d04790d4e4b482c512950d2609e813f1dda069c7834345813e0ce416d815310c10d0609e813f20de05cc80041dd8062077219fc09f0a6a0504291813d11da00c40ee832911d218a445e82790c1a23040a99081213e07e47fe433b813e04fc16281891e3d0ce60a0813f11160b6c162889905ce213a160c5230a560b0479d833784f6161a19ac261251e257a160c13d0bf201320eec14104fe3a0c0ee429985320b0446282d510c90b0615e82bf10a50a6645e8927058621720ebc1d7117a249c162894483af075c16082d71189075e47682bd1319028613a8141027a4a3a04fc09f0532075c05081c911420fac45741d78532075c455432f8976235214cc09f03920a62084c2f702110cb639185e685330a640eb809f01420cb44df89b307d6270a196c1d7013e028419689d907c6284a196c1d7013e02847ef429983ae027c0e3832d00fa0cbc14c8a1300ca0cce4d3871f1442261443f84c126f90a6604f81d701420a6419988d307d62382199c09f03ae02842d489e107d6286a14cc1c7066a0ccc0328298866b01f403282fe866704f481b909d02e63d52197c32d09a6027c09a819900fa1be437881c70da6019417c432d813e071c0eb80a100ca0a6414a832f06590a561998a01052a21ea199c33310ee128c4384333895212ec4f3432f83ae0cbc509887f140e03346ef88e4865f075c04f80a10e3a0cbc95687b107d61d5c436868f13a10cbe500832f10f50cb64ca89a707d6268a17ec2bb11890a5625789ea83af027c14a81c9038e4bfc09a86f10a164b442dc84a1099a0a640eb82fd065a269c46485a9135d0cb6196887f1442097c503432d8e3a0cb44438a0f065f03341fd432d8b520cae429825f11b9075e42788af1136222c45a88a9025a075a14cc2b305320c744648869058625b218ec31d10a60ae4462431d856e0b3c4324309919226bc162896c8533050409f82ab0df204d214ac09f052a02840e481350de24e5c95e85b905320bf418388e50b5a2882183c5ab0b4e23b217ec523027a14ac61b8f170d06161a14cc8af07ca228214ac09f014226cc0e483e9138502862ea8134813f027c0e6800105fa23fc14a82991172027c47d85350a4614c42959397020e4c34489813107c6240c1dd91cd0726247c03e85ad097a028447c42fd852a027c03282fd060e01f417f42fd8532027c47d92ff122615d403292ff1226216414c82fd11710c1e48f890f013e23ec14c806504be216217ec68f121e01f447c92990976241a14ac29505320c1c81b88b90a62019447f85ab0b5a0efc1d98917123e40cc81791cd1d7d0a5604f81cd053222e49cb8859052a247c97f8913028214c493a88f9060e3bd404f88fb025a04f47f8888f1c3e05dc2f283190f621d5c94c868f09420bf214ac299013e23ec389825f121e01f447c937d052a13044894307827a0a6445c8309035242741838f5486130a6409f813d20de3c7c183c173111d0a6645c809f11f60adc16882c911f2) (ReplayFast.packedGroup 6 0x43a06ac0c3028204fc0359297257a05d403280d5056e047c087d1cd0379035608780c300ca01ac95e80d5134626448e683e31329043e00080c300ca05d403592bd028204fc94b809f0a6a148c298813d0a56072c393811f244a062415e8393021e066401891e103162bf40a3907503720d220dec98112ea0f8c4b841b980d61c9c0ba80c3028204fc94b809f130a22bc15e815312860a3c4b1417582ea233c0dbc065018505d6061806b257a23841f883e311ca473446941479fbe26fc1f589b2823f26144b883f11301043e4a1893f07e224ba06ac9a713220fc44d140d1a58a2242061c0c300d64bfc9cb40c381a2030c0a0813f00d64a5c14c831d1d062322061c0d111c2214c0978141027e01ac94b88c50196030c06a8141027e01ac94b88c520220a4c04f813d1fe206dc0dc810f1182047c11e88c8823f13b404f830d028204f438f92ad0f621ea408f83950ff1043e11f809e81ab03444708853025e04fc035801d027a03541979099021e4c5446e82390a6a008409e88d5080e42541fa877311b1043e03584d3272d03ce25487e481ab027c06a8141027a02d446c80f3047a0b9a079c1cb1192222c0b88175065623a423193c881ab08fc46040d18186050409f806b252e027c0c4898101a203540d48141027e01ac94b82c081ab03440a0813f00d64a5c04f818910ca4e5c07992ad12da072c06a40f3828204fc03592970f621d5c347897d0d3a134c369872317ae26141f5897481ab050409f806b252e261409e8ff1013e22640a9894b04a20b7c4c440d1828204fc0359297013e062443282cf05323a0c4b640c381a2072c061888b01a2030c0a0813f00d64a5c04f813d03ba0a64837833702a62302068c0c3028204fc0359297013e06d409e88c911c2222c0e6831d0e3e41bc19a81530f5223043bc80b512120e9c8fd88d28187050409f806b252e0344061896d063a04fc0a0806b252e040c44c40c3828204fc035929703962264061809f027a04fc837815301e5034606882c3013e06d406a81cd0206226c45592ad25761ea44548779121222849599396820704fc0de40d581a20b0c0e580d501e704fc800813d20de148c29580f301ef05d486880310b0d03ce11e889481ab04fc1618141217604f4837806b013e054c0e88e83112103460a0813f00d64a5c43d80d1056e0a64741886881a3027c06881b5027a04fc83781cd109e054c19b886081a3050409f806b252e027c291813d0a56072c434831d255a4aec6f2906f20021ea443b87790d3a213c484817102ea21b486185b321a1030e741829880d7034406184a104be03cc035809f01ee4c3406a818904f6219206ac06b01a2097c0eb80f3028e04fc86985a9130a21fc4d380d525823a3a07bc0d10186097c079806b028e027c08782a9031203dc08142a990ca13044c0410f90d213044d140f781e603440618309021e097c0eb80f700d5043e06893968207034412f81d701e601ac0a3813f21a616a41998a1281ef027c38983350f521de43cc8909256625d4988886c81a3027c03580d10312075c09f80f681a3030c12f80f300ca25c426189788187097c079806b01a2043c06185ad00ca25c2061c25f021e03440eb8141001e0aa481b90f322b2040c7de8f5503fe0dec49380c322790aa60a3825f021e25b406881d701e6456426d84d5130225f40988746821f03440eb806b013e04fc0c480f7a1a601ac0eb809f031203cc2d6806506760d0444f40d184be075c079806b013e0344432818906760d0442740d184be075c079806b028e027c09f80d112da062498890cf0f3e1e643bf883505ba269c08782fc81a3034412f81d701e601ac04f8e8f0f621ea43ab87790f324c441548339035203dc9cb9033099a0f244c08979205a1094943433980d6097c0eb82c0821f003c08742a984be075c04f813f219e24244ba90d304be03cc035800f0b522614087cfe9077503460a3806b01e6097c154809f10d221dc432869303124b2c068810f0f421e7c43f87a70efe12044848387077621b2154c25f01e6051c154899f12fa1c4c9be42a984be075c079806b028e027c34980cd055225b40c493110f421e7c3cc87a70efe20d424082dd070e269c1dd82fd92122652154c0cd03ae03cc38983fa84bf075c0798141027e01f4154837301ae0bf419c895b04be218219cc141027e0aac37682a901ae01f4079833f0942142c184c33909820c2219fc141027e0aa406b806b013e0bf4079871301920aac34881d7027a0fec19f884f02a60d1219fc71326121afc098884110f61ecc95c831b04c6220a19cc877094e21ea184c4b514010bf60a3813f06e6253c0eb806b027a0d540a3809f02a6226a0ebc0f300d6051c0a0813f05a20b6c184851910d103ce0358147028204fc4d780f3056e0b3c4c68519110d03ce035809f027e22d4079815312d20dcc4c68189037b0d0478f40f380d604f409f835481cf01a49bc406b91160e240eb814700d6039c73588ed05ce232446283390e263a3c096869501964c343d887ab094213343ab87a71036235435e80f311ba107423f406b91da075c0a382fd07120cfc1c381d7028e027c0da88c9118a0734429871307764c8c19a88d30f52170c035839b03790e261db833f070e051c04f81b5039a233c46e83bb0712234a17ec2fd11910ede0a388c9028e))) (q (q (ReplayFast.packedGroup 6 0x1ac1598df88147003c05080d500fa231400e823900d60acc04f81b5039a2324051814510a61c8c0cc812d06321eb43d887a90f1e1e9c3bc93331c5a236446984f923f60eec07992b30d3a233c38484430a1a0fb447040f380020e1c29a85230a6214ac46e83930d2e4bfc07988e080fb01ac17582ed00fa0b9442988ed11ba16dc46440d5803a003c03582b3013e06d445e825d020e073446480a305f2214c03e812d11ba0c6406a87b0820f007400788bd04ba028403585350282148c09e832304ee41ec0e88201118a4244174862e803b003c0a0813d11820074083418b801e23a4050809f036a01ac09e88e5039a062c2bc83232119051603580a303960bfa050c0a102890076007801c82f308147804145813e054c0078141027a2304083d28f001e22f403582b3013e06d412c832304fa073446488e901461c6417c8853063601f43d888dd01ab1d5c07b88d48143003c04f8153003b0284460400f80d60acc04f81b5003a003c06a81f5020e096414183230442088c13a81cd0146019c0a2815303ba259c4a7871906361eac3ba81af036205cc1144145803a003c033809f0a4614ac0a281890b1605e20a2c141027a04fc0fd8145047a06a48358f9b20f2184c216842f20e60f24838423d828204f47d0907f2172184c216842f21660f2485341fb828204f47f68f871ffa3bb40148613085a39941e48ff6820f08f404f8153027a07ec7f78261020e062406a8f17048a072c11f807d12d9091604f81b500d6073417282f3130a16a44c6423f83f604f404f823d02a63bb47f7826104ca041c0c480d500d60acc05181cb133e26ac4b68869019a4ae417689a3135e0e0c0dc4107813e08f40a9813d027e041c7f5423d828204f494780d5027e08f411f81dd80d6077404f423d828204f494780d500d6027c08381dd8312252c12882eb00fa0b941224107827a04fc083906d02fa0772083c13f02e605c478e40d5828204f406a928f00d60acc04f81b5003a04fc007810702863c5c12f818904ee252c03e895b047a07344a780a30606019c430924b25fe494c4af845927f508f60e5823c84ef027c09e815304ba3fba11ec06b1296258c174823c820f050409e80d5251e248c083892b039601340a7c52301eb14ac2c440d5813e06d40358323039a028c17c807d060604fc0a0924b01aa24ac159825910ba04b418c87b10eae032400e800f00ce03d497f814e81ab04fc0a0806b0646027c0da81cd01460be4181924b024a1a7c18885230a5603542f1867f0b150356000813f028201ac191809f036a073405182f90606492c09281210e4601f418885350042148c00e813d001e019c2f392ff109a0a1c13b8459017a11cc33d840901f20d3414a8add01a909de72b80c084bf04f409f823f847e3faa128c06b12960bb44b44245929e21842db895a847f04fc7ff817723d108f62d4896884530eb404f8141027a04fc0d48f071e363b74797815300de17b46c487850f061eec40b91f510723c841e48f2883f704f409f8f17035207740b9817d1dc5077609e813f1e3a05c47834179827a04fc83a909b1ddd05be0cc832c820f027c09e813f02a609840b740d580d60acc4f592871331034611c8db502f23672061c1230a81028e06a80c300ca028c0358107027a075c7898c37077e03420ebc5230a56162a06ac0c301aa028a0dec6b11e5d06e609784ce836f0acc0fd41b3805a1faa0bac27f045103a613b80e8828f029c062400b8e5a002a08fc63b1b61043e278830a820713147e440f7825a163a073c71926e9035603580170a4614ac00780d500ca1f34080933906c2044206ac1cb002e14ac22c847306c247ec03284fd00d60acc6269367071a4a1a068c3531391028e05180c300d6041c032930d137e286c2d680d10eee1ebc06a81cb1345035603582b30e260cd2068c06b0566027c0d881b3031224fc17589808147028c03588e1020e4c32051c0c300d60acc05188ed01a24ab406a40d1813e050409e80b51182054c11c87b10f521e9c3bc8e2d11a60eec1c383ed119e4acc3b988dd0192129c96d40a381a201ac159809f11b223040a980a30c7203549568261048a1eb2068c0d101ab072c46440d189fa030c03582b3255a1ec490e80d5026223b49b188d48187027c06193b1239a03440c488e111a60f8c1d740d5828204f405a88d911c214d429185310a56118c07340d1828231548e693b100ca06f2061c14118aa01ac17b82f50566027c9d891cd0186035406888c91196234a068c06b05ea050462a93b1239a0bdc06180d5013e04f409f81431fd6054c06840d580d60acc04f89811346275413389090ef61de43cd87a9066a0c6436c92e881a3473403582f50a6a05040108017003a14c409e852b027e03444a78995016a0d8c80283cf200e03dc1d540d180d60acc95f40c380d60acc04f893f1256232c499406b813e035408781750312040c061806b257a22ac0db889f07c60344061806b239a228207bd2711ce50346173810f01aa030c035809f028204f409f872701ee047c0c4906f2176054c0e880d0823f03dc08780d5013e050409e888b02a641f40e881dd117903de11e810f01aa027c291813d0a5604fc4608895031241bc07b9000821f030c0328141027e01ac94b810f130a25c406a88c50b560b02087c141027e01ac94b80c32762) (ReplayFast.packedGroup 6 0x3c630380f087d7152c01687bc87cb0f9c55a43df84ea0f7a1f0c32f03dd0f7e42480690abe162a12ec015002e004c2c0825c87b70fa41f38d0087af0fa454241d987ae0fa40ec43d797da0fcc5f543d5892a16741d543d38926030a1e8c49507550f3e18881a505e90f0e5a68a3d16822d1c2f88aaa83ff065c10781ff22050f061128302877f036c01243b7889a4a221d8c15304ca47b21d7c29101810e8e1898203815204aa038c07104063e2a1cdc37b24710e561ca83f307d20f74585439596460f9c1ee8b0c872709d49ee426f85ca09ba1c6c2e509110e2e01f812a871309c43cb8742870f0cdc07d812a85532b64563847d04c62b2a04cc0990551081604c820485170264145421d81320872049c09901250dce04c85b486ab02641c542138132084a089c09902250d4e04c840286930264a1a4345813237d21a1c099277d0d0604c942e867f02649fa433b8132470a19cc09928750cde04c8e56866b02646fd43338132394a198c0991ee5089604c8224865f02642ff432b81324baa079c09901e50c7604c92f08633026434d430d813219fa056c09901590c2e04c8670860f02649094077813201da17ac0990e1104ae04c812a81ef04b4165942d01ed0bce80592dc84ab0264154835e83ef016c96640dd8a4e147c2c440cf96823b5c5a3409981ba033c5ed809917720de41c28d388133026412a81f71cb5095604c80dd019e2f6c1bd81f71a79090e293862c83ef0d941b88d3882f715dc2bd8a3681c30cc48fa40dd81ba34ac5dc817b01c104a629e854d25fa0d0a084c26d1849037618382f509421bec37986d302120374113928081bb1bec17a86f309421b4c08480dd02520c340624109860e153c33c8109044618b2084c0dd0212128418540e181c20bcc27a84f703ed05ee0a88d6b02f6349a0fbca31162612a458840e1860e13d427c8243082e102c0fb825501c22b346c04255860e07dc1218417195d07de12184130816105c37d82f50de61284369830702521c046b78e69044e02f47128d39061a2ee4695817b02a2369412a91d11c0e08dc0fb8ac6861b0c1c08484a10a9e19dc316830b8a5a358c1e54243860e215406e8e63083e3a646a2824306fe2ee206ec0dd060f0bd425086fb0de61b3217ac2f3060e0bd45db430789ea13dc0478307094612b4551430789ee13d40478a9d09722a6217ac2f309ea13dc17a876d15150bd627a84f71a990bce0328108848719dc94a41438a924aac1a141258972128c5d44109828613d417a824317ce1284092830d02120bca121c4f709f2090c3f984f505ea050c64d8b8509f648cc183424389421bec37982430d9a0c32121c4f709f24e9c17984f509ee0bd40a18c9b170a13ec9198d57048606b4185847b1c8a383c08081ff1af90c2e71f8e0b020207fc6bb43078616090e6d4847b1b59050e17a84a1024a13dc1798309021213dc17a832b061213ec0a18307048648cc18e424389f213dc40c8ae3274e090a183c2f509421bec37984f7074636a43668855256236b41838d5c82870c642518b8302862c0218cc31917010cae5f284a317c50c3617a84f509ee0c241868c9a863b13dc6d68da5090636a218cc14315fd0c3665184ad19190c2618484b909463272185c14316050c2664784a719150c1e23d841719150bce17a84f705e60bf617e84bb280d0bf653f84a314f50bd617a83bf07623a4a17ac4f709f648ca179c4f509ee0bcc5458a8109562a62179c4f509ee303c0818c8c84e711a485640d19bfa0342137c27304de4ed4376832885e3188439091fe85d7188c30d801c85cf07cc0f782150eb90b8607186a90eba0ab402d920d08810b7e1b08e0885bb1a749084105820a477c1c842c18016222a15ec0a101810aa6020812a8533038c3549337080a0ab2149c15124f6158c6954203a072080c808429180ba018405040cd819a48ec91f9242851f15448df427b9efa0dec8be42778016226a12fc52b0ac61584022802484bb160c0d281fb01c90466092811884a31a7436742458e32039c13186371f0108fe02893b6847b4cdc75f844084531bfc3788686840b15949f742018cc210d4076c7d31049000600080ec83f700041fc41dd80021ee2040c00101010746000923081a7000406941178002045a0d8c001283906be0008da6831700049ca417580024e6a0a4c001253d03ce000921881e3000493040d580024a42056c0012481028e00080ac814300048ec407d8002476a012c0010049007600085368017035400e80a1001e01ac04f830d00fa2314051825904ca098447488c902ea002c19281cb10a623b447286950b7e1c3c079814511b213c431c87f90dd61fb43c08e2d11a605242dc80f111c21bfc1f891d3119d052622c847511aa42b447040f18a4614ac07841458c7e0b8423982270d1103ce47688e50e1e027c2df885311ba03cc46c810f815611cc06240f3813e0c3431c938911a9028e00780a101aa01f4462801d013e01ac09e80a305e60c8c17881cb11da214c472818b0d2a16fc387810f11b203cc46e84b52116052427240f38146072c0c5800f01aa01ac17988ed11ca1c3c00e80a100fa231434a809f0b7e043c46c813d0646423c18388cf027e41b40a0907b05220bc442983250566148c295810711c21304079883f24ba18242c49320820f133441040f38eae)) (q (ReplayFast.packedGroup 6 0x72c0d68447051e31d4010848b06f60e0c86b448b9e420ddc793402180aa160c2c087290cd60dcc8fc8df1054203f424a84d500420392162c3eb035200a40e485830e520eec93680090bc60b142238d2d06f60d3403944478e52178c162858106b618fc9368009035a06a42c180990662097403280fd0f9a31d21f5c3eb0052178c290842f8b064d8426143eb8052160c9b08110874b3d3c1b68f50865f506c871424d80aa0f1c24583a4840f018c01241b38256111c094419781221392094c12b0562093419740e180c6017c050409186060bfc10a83b880df0d841ad8c65005f0f1c1dd4029a80212640e484c30ac247742c5854f025200bc01492b71ec609ec853918b005600ec0b980bd008e3f2c3a0876307d500a603985610b1614e40e592e1159e1764297838301c241048018f0523f216540d5812b205a03f40eb83ad017a065c014806f083a40fc21f847a80df01bc17c924f051250e2037c1f5042a404c037861301220a243a582ff100a1ab42d740e18a5e15842c5854f039247740d4926f20e2437486b803b02e602f402381b31f4900be0948499098615842c5854f25c22b3c1bd802f096609ec7c28f2d1aa6069c8fc8f550256075c1d680bd1dd2083c21780e100de081c79b402f86ee0dec2b0858b0a72072c2ec83bd091a348c8208eef1e0a47e42ca81ab02563bd407e80bd032e00bc21791f50f6e20142d786ad06060bfc10a82890c263bc2246c5610b16153c56781a9035a3cbc6968f2718ea47e409580bd1dba083c21780e100de3c6c103c215249d075e2b091f9025603f41a185e50bc614a463283bb06c20ea4221849505e906ce3a08763036504a624c84c30ac2162c2a785390392477409484ef03ae4adc7b190a723163c5c015803b040e20ca0ebc0730ac2162c2a781c923ba17942f181cb03ae2b3c297923909e241048018f0523f206ac1a1812b205a03f405f8033268e01dc81f80250a6a01cc1ad8533088611c420a82f5208611a424684e489e306a4937907121ba00ec10384f1283104a65678499098615840e491dd0b16153c1bd80230a6212cc13d8f171f0a354c8fc8207025602fc11f9347075a3ddc20c81288a630ddc1bd85610b16153c0e491dd0396075c56783bd0a62348c8208eef1e0a47e40d5834302563bd407e80bf00664d1c03b8efb004a1064299853587760d5c7f4930d08ed14ce1ad91e508e213640848c588a6306a47978f071e4e081c0b88129085e106476e93471e4913c66e387688987130c278852f06e240ec0d490d48a5f3c840d48ef689e33d8c1b8916889df504421944c386f60d947b68ef903523c8a24cd2e10392359a22dc37700e51106220919707063db2220c36d08810b1609f858109de0d6c31f83ce856f13c415b8a65058a29e222ac49905e9019e2cf82f480031ca401982210202089c22d8689272e019c26180008537359c2cf8bdd08aa00cc14d4529a4da42ac12a45218cd61ca409f9357079e0dcc2cf8dbe85370c4414d830b061a08ba28cd05903063bf2249c16902ce146c69444078242115c249840682970aa423e826d0295140e5728afb04c62cb227ec04d01a20a4c0b444fba72647ba27cc55f0c9913de0ba80be89eb058c01242b7856e0b4453644f383b630cc1628c5689e30b3c16d82c3187513be0cf819d0a4a4eba1bec7230d9d0b2616482d505ae29e20cbcedb06f63e3209bc197026e0df407c425388be094a275c45f25ed138602b8f7486774a0c9e0833a89630c0c25882fe89b7024c22b44d996120f9c58944d78066031a26ac581079e02b417f44d180ba040403081ae899f056c9a4922700de43fa265c06300be06ba264c5490a9a505c834408f9d4a023c669436b9c2e04dc1b580f88677158c19d4175813a05d211fc033047d130e02a85a288ab014c90f8bdc886710cc7a442e38ac211520add0f9231645dc171815b1a6912ce828904688830dc47be427b84f60e0c1bb8f628427110410944b1842a0ac2252c303269e074602e81d087731aa41dc449f8686019a0f2c05f00ca009417f80db03c9126e15882fe89330edc095448f81320d82244cbc714ae2f246bc8bc489070e2c0b344818c6e1112234c6c308d111fe17f819905f111360da809f01fa018421b430584ea4bda0b6c29302d9092e12582f483ff11348dc41e583ca0ac200ec3050c8e00720cbc19703fe405c82e415d8ca605721bfcfe71f960dfc774447b863a49c2234c6c905e9119614f80fd05fd118e66d8ce109822a3222fc6490c8a007222ecf2b03523c02228c1a30a5a07ca227c59d05e91136217842d2305112e09b80f906fe2fba197c2f505620cbc3264449853e0be2220c29f025510ee337868105e910e621c8f4f06ca3d3221cc37106f644d221bc315086b0284095443386f6445a1dbc041076d109e78e837b21890da693e8ed91ec60da47b64425884e10947a94427884a0dc48a1442586de0e147a743f9817204aa008c01107f244d220fd1e10ada3822046c4110dee023220dc151047204ac051833a88231884207c7210d9d103632a90e488173c0c1c2906488131bdc3768686880b101477b8385208910161bc837b1e01100e07f812a87ff0ffc16882cf151d0ffe63482db14dd08f602985a124c608f41d543fd9d5a0b3c1688a3887f3450c1bf8f4e80f701ec01243f78df2) (ReplayFast.packedGroup 6 0x95a1dacf45225a06048134399a6661e4c3c887dd0efe042c7168c5c86ff03f41b7c2910255052e0a5802486db0c0c17f81df06090d8e25d84b914710d6611f91e285fb085c64d8c8d095e2a0210bc21705f90d1e66b8aef07c62bc218cc57d07610b1638c937c800b335c57c8a2f0e2e0012154c009209e026213dc45924522c7a13bc16b0012413c1c540b186260024058904f025507961cc83ba834f069c283916306de45ea0d3c37706da16420a5c0d301b60bfa02dc3110255008656c814a801f00840e4800f0e52179c9c6805b02b600840e4800f0e52179c9c681a700b7008400787290bce171c8f881bd09360b141b1812b01fa0794060805b002d079623993ca80b71a14111818c803350840d590ca801f00840e4800f0032079401a805b034d079600780210986056e259844082ab10bc0d6842f0352434200cc00f00d600840e4801900ba0184050832b17ba00b200cc021001e072416291dd0396056c0aa8c370031055601084c302a9056e010800f037a126c0e483191ace00b60aa81a68047111c781401987fa508200bc033066d003e01081bd058a003c01a801700ba03f40958773014214ac2474017801e397c1dd802d0042072c0118303044607d46b28259006a072416281bd04ee477400b8c37081611bc09d8121209e49640f283c9007211dc22c843f069a006429c815b03ff00ac419415b8eaa3ba2011c00f006a008c02e806502024b7c1a34023801e397c1dd80210936072416291dd109200b40de8277002e30dc15981cb08de04ec064925308b2056c0118385225d056e28183b503722b7a09dc12b0ee638ca016c0350042072416281bd04ee1c8c8f885e70b8e06641b1812b01fa04ec19b80be801f00840e482c5037a09dc8ee8017186e072c154800f1aca05840de840b04f60dfc1aa80fd07a20c0c17f809103ea088c14482a1005a11dc39783ea805b00b4238843f09ca133c0ad842b03fd003e010849b03920b148ee88490552005c61b82b3037a072c219827b001e140c22c84d105fe0d6409580c905420ed40dc8adf0e5e11c41f5d1f1067d0ed651b8a2b04c628ba1acc02104f60b140558e3323e21cbc23b42a98042072416281bd04ee477400b8c370936072c39191f10bce171c0cc8363025603f409d8849055210ca13bc0531ace084c96e852506c5010608083b50605005e00b84c3004206f4162804102aa04ac01a80fd1cbe0eec9e9835a802f008400b81bd8dea1c1c2f340178042130c0aa846f006a0104159849b03920b148ee81cb025603f482783c9002e096409d83d10606359404882570446030422c843f037a00642448f1308c615f4a0a8a6102a63a9461041bd837a09dc0d4838520aa3e5c20b905e84ef0e147d390ef085a439a0dec7551db606a476e413b8042072416291dd03960cb40b7847f09f60a1a00bc0210986055401a80410256413c1e480fd058a07941ac8357002e004c24d81c923ba072c4248115009a02fc21f8337069a07d410d82270a7205bc17f8289027606f40d4838520524154833905f082a14ca0dec385219243bc87386b10a0504ee0269413091a11742ac85030b4a06f40d48ef102763bea0dec1bd1e51079613b81e506b909de8f883bb0dea12c409541e5806a072c9cf8e2106be179c28d86ed0e460d1c0f284a482ab10140d490ca8083130c01082c5039607240908127008202a405580a5091e05541ae852b0bce39ec01286ed0e4600d41f5811504ee1262261c02103920b149ab80531ace4b74292851d06c6084c1af8009098606b41a6840489870d34a104363808202ac1b1449989320e141bd9114834f102c223838521da069c8ae4447888e3cb2259c4b3070a10ba259c1a9035a4b92258c3c51cbe4a341a3449b8dde144a24ccf3d06f23d1a246ceed03523c1a237c035202a4c32162c021005200840e482c48883110477781ab1de911060d481ad1e3d10be9bb900c87d7048414884b084ef0484241804d0172132c28185ad15b5003e13b800f11664e3c131889487a303f414e82fe858b382401a81b100b7016c6b341b183620f440d482c487a33c8c1c290de83630f440d481b087a30dc488c43b58436126a184c51b0a4e189a162d04b070a3be20d8c36f06e23c0202dc51d069900a6014919b070a3db2014c36f06e23e0a010c5e300521ca40e583eb00b616040d8828f00aa365c82086770cd647e41b9812b0b3a12541e89221004201941e3806b0daa0f3c15b8ef506f640b20d8c02907d6160c1dd926d00120d34014872907d60eec9cf858106b618fc1e7926d0396016c2c18d972082095419880ad087e11bc12e80fb01fe07ec7ca806501fa0ed464684f3061240ca08ac4d70361016e2f1802903960724220805b085e0a3c162827b022a12341bd807321b60084a0f448d80520b142178441051e045413d81cb0392016c6a98f2d0042111e0d38f54888300a421782c50bc60eec93680090b060d3408ac58106b618fc9cf926d039247742c1827b0cee1a0c21f846f1e2e1364220837b00e6462c8bb8255066202b420a81fb04ba04548c144419ec63e1420c8f7688371604394841a885f1104217441ba4d24b9c20d825d0671110616280290392014c2cd8521088110be2178028858b00a40e481a907d60b14147805b088e34b4245c37b00e5111e0d4805b0bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x72c0e48245075a012c08f84cb0172089c10d8d67055247dc127847724ee4774986829b078e0a2404e817d06f60dc481d409d813a0d9477c8f6f28163d9a04ecf211eb20e3c7ad404b848a0eb4000805125c22b3c0fa8005001e0b040e581c90bb2012c11a83130316047c265821b23ee13ac109847724ee14e4986829b078e0a24219842703ee350440188090ee21dac92b818f2045012e12280510ade0004002800f0582072c0e49269023e019426580b9013a025c02f817504be0114025930d08e201ba025c45908aa11dc1ab804a85533d745bd826116b90a6e97f932305fd09160288001000a003c0e581c9048a0c4c124c0a9278208fc0624245a4d2091456d8f1707360ef478681711ded0916934856f02763c5c1de8b3516de2e1c5a983770e3218dc0a98f811d8907de80f90c521e244442a38c351a81075e11c8d3102e6367209dd2391e7902c6812912903023d0a028c05102de072c24d80a907260db2028c001000a003c16081cb0392014422c813b016205bc03284cb013a0d3428d816908de397c026844507760f92058c00500a204ec22c81cb0392003c249804d08de02c20abc51b0f9904ee0008005001e072c0e4813b009a4774704413b95622b045568263093103de02680d102ce42ac24140b1957a2acc8a484bd097e2b0c17b8a2680a3001400782c1023e0142051c1990bcd014600280a30b92051c91493d100a1028e002800f0582051c0629253018e049c0ba80511cf604ea028c50d001e0242000c00f0582072c0e4872900a2178c2c1858100020c4c32084d500ca190418982c104ee02c4051400180a2178c0fa8005001e0b040e581c90bb249a407b86ad0c42045c37084a100020eb497f81d708b20dcc8a48f170a1e4d744048d9700e61dac0ab41d7801e0b0408f400181ee1884028800f0582045c37084a105ee178c00281cb000211641b985c100e64e94217934b013a3fa41bd8f3281ef4e940e580510e52178c00782c101ee19ac1e782ff000a052e04d8145852202fa07bc005001e0b0407b811f828e031c02f817481ef01442c08729000a003c0a3814506c202468fd8b7e8003178c0e4829b0002031a028c00f0582001439485e70b8a171c1758228805f0f8c5b74005812200bc0e5814b049201442f1800505f20a1c3258224800b01442b7811f049211c40a5845904b2072c0e4800f04ea0014067c4550097114c25240058392014413a9269005e0bb4111814b023e0924970856f08e202f405d845901221c8c12c81cb001e0eec8fd828f087e012c6f881d701920b7400280cf16f229cc5b940cf848a04c406792a709522e4a067ca5127ae28fa002c2c5000a3b5c5a88b3326da2dca028c11f049211c40a580bb08b20244017872304b2003c0e581f705f20a1c32585e723e20c1c0678dbb16fe016c02880e300c60eac98583ca819f128436580cf01ee2dfa124c14b023e02f405d8459012200bc39182590396003c23182f9050e0c4434f84850ade0ccc198811b0c66092422e92ff05520cfc9ce8b4108fa447451e44858e46179c8f893cb08ee4bfc9c540f785ba03dc0f28ed716e6290c8eb8b7688c7052c08f80bd005e066413a81f7159e13e422e930d25fe11a42e0804a88bb052c23b811e88ab2de4122cb39157a2d6c5d581530489114e28083e716e22e3c9eb8b54852705440b482390525052e08f8459012200bc39182590396003c9d282830cde19ec17c82250b9236ec25080cf094a03dc16e8b7e823f0244017800f0582072c08f814b05f20a1c18880a9002e030207bcb79149e2e9407b8b9483cb2dec5288b9901ee2e9a0a5c00f058208840a580e10181052e0a5800f0a1a2dfa0a5c1cb001e0b040178091023e07dc110822325c20eec0a592030d3a48840f280630579052e0e5800f058200bc048811f03ee47ec1dd819925c2143439186c3078e052a1cfcb9908da2e520a5cdcb0296000c22a414ba6e202ac3b987030296114a162cb79149e2eac1628b6883ef05bc017411f8e460a0c17c845d023e179c28a861f01a9052e24284e2812300bc0e582f701220a1c18980a901f90246048867b0d0600bc9d891cd001e2dfc979832c8123003c1608101075d00be1cf80bb0396003c160848d05fe0c441818275050607240fb930d0e5e11c404884e7005e04ac03182a102960cfc022926908c5111e93c8b98839f29445298a431492182c0e741a18a4a14b43268306805f00bc986409183960bfc18881c9012220c42cd81a125c2179a0fbc39f08b2072c246830304ea0a0c17f82590392003c222844709424cac0fb80908963293c2db8ba4888b2eb45bc8b5b149e2eac2408b9485530c441dd91fb1be20aa41b080e30a4a48821cfc48d1a3a003c16080c101c2123468e81cb001e0c0c141850d2672072413a937105fe09642748445088e085c5bf8091259a0e7c6b3448d80ca1232252ced71ff1123624680bd017603f4980804a81fb03f4095448d801e0b046b283ae89130814247446388de38221cccb3316e6054c1cc445d8e52178c33683ce888b2eb45bc8bab173e2d6c5ca8a4f0c6a1112223ccd716a22dec5be8b730e72290a0a5c0df029510be5c2928716dd105e9968a3088170b2452d82d114bd028e02e8061014508fe11f83f887d70a9404181f287a31aa49b440a38626028c012812b0106) (ReplayFast.packedGroup 6 0x12616982bb1482012451f411982620462027c04f04b2098434686412661013e06781310e3e01b466b921b05061ec4346921d0c7e013a0fdc00f0002033c394845908c2033431f868d050607da0a5c1dd024a01b41338261169a2cf415d80a906562cfa092c283029501b6159806d175a2e6c5a68cd726d63adc250839d024901b61668b4700da2d0a0eec45903ba07de0f482cd175a119c5cd41e9968e119c5a141dd8136201a0ebc11706fa19dc001830a839f0acc36986d50d3e18243c68a6a836701945bf41a18d3a0bd20c7c35123f5062e0c58cd681ab1ca424d86870c32187c06a85e68317128408fc723023d06065258a3b274628fa0b9cb4702cb0b2c527411f8d321b4a08cc71f2436335c3d8921d009d044e0a891dd1c5a03de8fd8b70819f45ac5d640cd94960b4c5d140b580ba018407f843481471cbc05140af8e321c4c5d940ad9e22127425b4073862208e403981db067a2cda037c2cd0596294a027c4a105664cac14c8b65215a4d8c5294005862608e40a98b5a8003072c0078001000a2ac405780cf158202b42b7809d016a2af42868471156e2ae40278263155a0c4c9e0806f0199013e31a871906362f3402740d184e62ada067c005001e4e9455e80d1016b003c0e5800515624ab438f87b107da0f9c90e8ab3156a01949598a271b262aea057c00f039600145588259015a15bc2f185e5015e2b0438c80950f5a1ea441387790096027433180e70c662ab408983a2815f02b400781cb000a000433c86830cda143455e80d1058245248aa800322a61ac41458ac2815b00140078001284202b42378abc815b003c00283e707da2ad455983c5077502467a8838522a1001600081cb0392003c0028091015e02d415480ad27824774066cacd087102460028001001e0b040e48729015e178c04880b5015a49a4973833b0c823f1c0048013002a0f3c1a2809b083502b6056817d02ee3fc205ac0050002072480e8f3b02e6420c8ee8371221502b677a81711e15021e04380ad206a05f47a940ad82fe060c77a4087a21a40740c08f3a800b001400081c9015e047c00280af25c217942f18001001e0b040668313015209d4067808708e201bc0568113025502b6056845e80df4c342b0806f091d021e054831301ee11dc32580b508ae0cc4302808723e503de05483130bca178c2b0858b08ee192c05a8119066202640c7406f81fe01ba067c0a90626003c286909726e2300408c82e31be20952066c00503960a1c05785e30ade096400081c9001e03dc0b28459017a02ec0c583310d2206848fd80cf08e210e400781c90396096400280af0ade033c98684a10b824bfc99184cd039e03340d98b7507322d420d9c12d24024f5c5ac40cd96f62e9c5d984470199068656785610b16046c118818f002a026415281f2831f49b41dd8df11cf6125494682a51fb9062e9708acf0002003c160855f0c9a110c05681dc82cb0004007850d212e04a61cf846b08ce2eaa08fd1dd252602b62a88438812b1c6418d403f878611f2002c0010392001434180ac800b000400782c1015e178c07b8095061a1604002835b06be095401f933881ef08e469981731b3d00fe07d825c800b0eec147803f1cf60eec2c0858305060c34002806500c60cdc15e40af80020724056ce1f23ba109204ac3a507060dc48a0403f891634ca002c1fb0b3a4882000c0050396003c000803f15622aac04a8ac10e3209a418d87ad0f52209c3bc804b013a02b42b78ec50cc62ab43198848815b001401f800f012a2b0404e81cb1562000455582690e320c6c3d48779009602b4556849b109102b600781cb156209a438c831b0f5a209c057860f156d027600784590a1a11b455e4095801e000401f8aab03962ac400293a5157a4ab43d48779009601a4556809d012a034400183ed015a2aca068c467156d0276558825b157a4ab43d6878f08b211cc8a48ab7157212e425d8bdf1586289c1778aae812b1ca40c685e68097003c0e4809d155100fe0008005001e0b04048803f099601940318336807f00140488249000a000401f80910bca178c025800f0582072c0e4837f06060be463282250d3e157c04a823f017e4a0c05581b30342359a04ad253018e48a40798128807f000400281cb039203440268095007e02a407b832d0dfe3c2403292f7071611fc0f4924e81ef0c0c19582fa812b0134068800f0582072c0e480f704ee02a49e0851b0a4a149c2e3864902ca025412983c1194900fe0e581c902ce159c01f832d06060bec028c0d70255012e00080050096024402880ad8b06178c394800f0582072c265806506061354335866714ee0314052935080a34e942c085830bc6003c160805116fe045c05691fb239a0c2c31f806f14ed024611c81d702ee05c469140518b02178c394800f0582072c18182fb01ae06941e783730c7e1434247809080971ca4000800503920344026804b0c823f1c34385fb249e0e2c028404b8392012a028cf090bcd012e394869909f90006007804b000a0004028856f1582072c5588719023e062c1318aad01520e4c9e08a27011204b418f83a30f6203249fc418b8e320c6c3d688270cc6039c3198fad1559047e22c850d04f502760a891dd1c5a47ec55a404b80a2001400782c10096170456684ca8097000402892e1159e07d4002800f0582)) (q (ReplayFast.packedGroup 6 0x4bfc5b7833d08e22dd439786a116ee0fd49d2845903922ccc5bd857d007e078c05184010b824b848bb83b3244245b2024c00f000a072c00082b300064c34286872f274a11640e48b3316e611c45ba8b7b0afa00fc0178a430c6a0b64386860b058e2d0432d8b6104ea208c1408779022500fe5bd863505522d440a983b126661c343c98b7d0fba1a840858b76800b000c286847108b24c3425093a50e5e000400781cb000a00bc01f86a125fe012408b804f0e3215f402882cb025a4b245a24051949228f45258a4d148a183c1fa833d0cc203b4218404f83ca11f2024c003007e4bfc00280a906260d64095403f801e0004001930d0a1a0014017847108b24e94057810f019a09b431a857d0cc620b441787dd0f6606ec086812d1dbe10f40c78a46805f0c4c07f8202800b000c00781c900021cbc28693a508b211c40e582a9005e4c8c9d8930d058200142e08073016900be01786a1007e1c64024812d03761eb4413857d01ce2d643314049947628fc5258637063100fe59d8b9917422d745d38153255e042a017c0af021e033431a857d0cc6208c417878b0f66060409681ba800b000c986800f058206f405a400380020acc00781cb039200145bc8049009e2d040288723000601b4189803f005e290c15f8b610d3e0ccc08d837c805f003c0e591cd16e20194017403f801e07240e58001000a00fc0248b7916f6013c0288b4104d603ec521857d01aa2dca07dc00f0396000415991cd16e20f8c5b784df023d01b600781c903960004002803f00922de45bd8717009e01445a0826b16660acc5a8815300da1df43f88e2d16e2473452182bf1b262d841708b7680db18dc3c78827048207f432f4003801e07240e58001000a00fc0248b7916f61c5c02780510e462d0413582b3000601b408c856f0bc603ec521812f057e2d8434f82250da618cc2508bbc81f7080c07d92588233003c0e481cb000a00fc024804f00da2dec5a0826b000215f48949059015a07e4123910081ab1c5c307914f04e501b65bd8b4104d62ccc5a8828702a6051c0b3908880a32d045be8eb705b20c4452180d704062dec5a08b7d0c1a09ac5998b51050e120c0a9862b2121013e0e58005001e012401f8b7900020acc0e4805116fa1c8c0cc80d5009e01b418980a904ea11dc32591f723ca0464198406d81aa15bc0078005039601445be8b7900922dec38b803f03922ccc5a8806d02a620b4411921d0ef204747168a43239a2dc2027c56f16f61c5c160804f148604743f8882700da09d40a392e71092074c1ef411d8e2e42b45b9411983c2477434e84da81ef02a41c940d5801e00140e5805102de2df2028c1cb001e0014024803f000201445bc80d5015209d41c98a4308ee0b1c9028b6081ab2dec2be871700da20b41f6921d16de0a340328a4280a3072c007800516f201245bd8717007e0b040e4804f148604bc8e387f1104e15f40288b7500da09d408e406d96f60aa47628b5080a32dec2be933d0c162dca024c03f00020acc00782c1009201442f181d680a3003c00281cb00a22de2024c00f039600145bc803f00922d04394800105660b040e48eb716e601b42f181a5079e0ce431f80d516e901b60e5800f000a00041598b79007e01245a08b7d05b2290c5b98eb701ae0724036847316ea0e8c06acb4116662d44170854316ee1e4c3ee810a80db0004007800503962de401f804916822df416c8a431d6e035c18881c926e6120c056404980020acc00782c1039601245be824f0332075a024c00f03960b04000812514860a0c39482c716c20c4403685e30b0206941e783730c7e051c024406d801e072c028c72907ce47c45b8404986c20f9c07b403f8396003c0028b7908ce2dca002c001001e072c0e4804900da15bc2f185e500a2046408b803f000a1a7c098814b01a904c65a382b516d1001608b82b30da60df42508cd7167200141a093288233014403685e50bc615bc0248001001e072c0e492e1007e052c159811901aa0aa41368a6b03be49d206ac13119ae12840e7406d80920004159800f007e0144036811701aa07ec01f414ba39a06ca08cca69149e2eac112812d04da1c642be863323f903560c5817280db05bc01f40518092003c094403f809200040e5800f015e035402880cf00de043c098803f04da06ec66b87ad104e15f407386610cc61ad43198a5316be0c1415c821280a3012400081cb0392003c028806d022f099c136847c80a30124000800f0582072c0e4809b0522478c154811716722eb400282bb00a22da208bccd709420fb42f0806503b503560248001001e0354067846d021f29441698bb281ab1164000800f058207dc027c09b075d012600082b3001e0b0402785e30092045c0eb837d0cf20c2c3ed845a8093013c2f18001001e0b040e580d5019e01bc0a5824505060124130810f0231052e394846108ce033431f83cf16c9035602785e30e52000400782c1039607240ee812500da099c0a58b4d0c820aec1e78b3e809f003c160804f02ca096406a4165801e000412482b3009e093c0b9818b03d205940f482cb08ce2922127c2830119092602781fba39a003c0d9414b84ce098459e404f8e52000400782c1039607240a580cf03f601bc0278473023209840248245969a08d61698a3c809301245298b5f05723f1c109c1df16d9) (ReplayFast.packedGroup 6 0x141406b416b82a208e4293931b0691049605e82308207085c09281028243048414e8256826705ac09940758de201d20c1c397050d05f61058209203105ae1c1837707023d820aec07103b104460ae811102d505ee98b8b2a82bf46c40af416ba86641220afd175082a46220aed06320a6410a0a3d1b7230210648d4413597f2129c5f8412f894612e46014127882e2c4a081c21702060bf2092c2fd0956131454c402fa3ba05a424185670ad604840178456822b18c40f780a5018102160428490822310a4209905680b7016c0f7410fa5aa47540b2410b82fa060c82f410185ca00c204cd1f91c11000e08080028027043c0098015013104060808c7905b629d2080c2d1059e2a8a074c2ff04360ee2062c4bb19ad02ce5378c63096a31a2011c441004502c605993d480cf4d5c0338dbe810742dc897407394660b6c593406f896a33da00cc2370a75001e1158dc30465001600280c700de2b42002c0072542006492983a3000a01cc03fc2a9205501ce041849880df0014160817a808315ec5d74019a47a001a002c005000e48f408981b5013e494c06381010b721bb43928040800b01ac003924d00de044c92980b10256031c98181010066045414b85b91c661bc40e2800500320da2037c11324a602c4003812b014e0e8c60b8c1d00e500de01b8336800f001c06280fb018d001e0418007031a01fc0898135000201bc08a8e7b00be2bf203fc0c70106001c34580c5014a00c411391c080e704040e24007800e044c0da809f000201bc08a805500be402c57e4007800201bc0b680071d06031c0588016800f03a4914807f000201bc0038b2511662ca408a83f100be2c1a003c0c7010601cc085800702be05740d4816a8217089c315407f822201fc0858c11018a052405491d507b9042e0888001010601bc929832924e61bb4157827b02162b045138ac3155e19941639150821701bc0c5407f82220004041806f024e051c06280ab00fe09ec092810a80ff45cc03f8148824f000403780c70112494c90b9229065249cc38586ed055e04bc093418b84f60492097c06f163e0492093cabd15822afc55a8a27155a2b0c55784ed0b7a04bc31b84c1214a176a088c06b0203014c08a40fb820201ac14840e98162031c0a380f28163049c0624083a4a6046c9148157018e00cc95a811080e72c7c037c06f0236020c345925f009a01cc0639253239e026c062833501d24852039c18b0226020c063806f0d1601340df80b124be063408d925326e6051c06291d101f602ac158872105fe021c15b8a6908c201ca0c5c06f0236494c90b872d0106497c19a804c82af15842474083a452002c08d92530002045402f8055190647841ec855d091d01be0c781130316002c08d80c724a601bc01b8005800a10dc02f815680df473c0c7818b03024754058808300de119c2358c3118ed063e0c09217018a062c8ea92150a364d840d3418b809a0606000858c82f7017c08a417382e23c320b7c72101f605220b6cabd07e62afa0b5c40d21c105962ea81c4826704cc7bd83791ebd04ce1c2837b22f502c6058851902fe04ca092c125065e06b40d490cc824b049482d4051837e0594089826f033e01440ce4165837e08ea0a9c01301ca0e2a0a5c2e5038e2f720a4c1c502250266072809882731e5c138413382fa3dea098c1c10b35049680481ab2061046e187811a823f013c0f8411d85560ab40cd83be82370c540894119a4c6402a087c10f06c1045e7c887a28207040c545411380020732038c1b700e1043e3558204821b108c805407f98224f42027c07f009d03a628d8527032502d605a80e882173dac56086652329020e9459112805f0f4c017405b810601fc02d81ec81ff11f42be8ad281cf03fc1d440afa36a039c05741098e4e068207fc599089d03ee19c816c81db0b6c1678be0816b15f405a8c7a81d302d457b40e7a36a383421591b681af04cc17a40d5953e15ec51940d195e62c641698a30819f2a1c1eb8a9e819b05ec552857d146902d62bd857715f102be8c4842d2301003e164800e81470174226409d8bf60862049c60307d5022e163943080fb4e3c0a44073819a2dd2037c10918260994633406d96262c640dc8a3080a31494009816a809f020c095404b80962b9c16982b915d9012e51c8a2d145d00762d1801c80930944072403f80fa10fc022402f863a024a00ec01d05e9007e5a682351681003e037937f16f9001609c812a8007033c5bc4001801e072c00082b300062ac4017800501522b0c391803f144e0ae41658aaf15561a7c0ef935901d209d494780e315820274902804b15760df43698ab90efa478c30484a10faa022400f8ab6807f0c4c07b82031556035c9d0402f801e072c0018ab100022ab40028ac30e4600bc55e930d0a1a4e9435084dd08b211c45608ab71576289c55c871904c604b408593a9037500be001800f0002072c558800515862ab4159802f144e0ae41658aaf15561a7c2088ac104c61c7c90d87b1243a0342017c003001e00040e58ab1000a2b0c8e68ab500ca0f8c559400585820b4c15d8a27155e0c4406b836e8007003c0e581c900064c34286872f274a128422c8471000a2ccc5bd8b7316ea15f401f802f148601245be86a116ee0fd40278b4104d6183c0458200809f072c00780030a1a00145b9804916fa))) (q (q (ReplayFast.packedGroup 6 0x6bc013814c809f00040274073a6024d8429184ca809f06d40878023813e132c641401f8236003400093ff08ee00cc05c81ab012e08fc1fc8343003e47dc8f2864b240a01f410d804301ca058c0c893f10226121c74183290de2008c014815b1ee206f408580cf09763eda00fc11b001a4ffc1fc80b9068606ac000801f038e3a0c027806b065205d437786f108ee0004011807323ba05a467f852706124b64003407388ee01340588f7100e6049c1a592450059008e0008087004647741ca40238162008c7b8404f9d064ffc04b847705660c94172804f23ba159c149816b0365013e08d93ff01720d0c0448477009a013c0588175036e0fcc455404f81921164026806d1ee2332406781c92536182c2638ac515d60624045401f803e044c087811b001a4ffc1fc80c901121164000804f00f6021c63080cf00060b4c16783e7172101ee00880d100df0ff40ac404f803e046c00693ff017206ac01e91d51c1249145e886d4805f021c017401f8226043c08d800d27fe0fe4064808900020acc008800d27fe046c05c81ab044e0d0c08981b5013e05d408783f9047e0eb404b86ad05da00f40cc815323aa11e42698a7719fe02141e584ff0a7200040148395199248d42be90c9205244940d48104802b0d0c019807a80233184067812d01de48ac3d592ad1d1e4b1c680400d800202f405d800d08e61a0413e867b050a0a0c08d81130256043c00a815d009e016c04981eb1906062c28f840f01c6018c0e1834d09ca004200ece09084a491436a800e802b06d404f867b0d0219bc0a093bd06060be492284690d86038c88380f0801b096422c8015001a007413a827f0226043c00f402f80020e5200fc0011c1200b4a10856d007a000c63080cf018a3eda00ec00d002a02ec08d812b017a000400e8609080a00b4a108041003e09e404e8b3d08fa2d0c5a388471479007e00f81be803b003400a80bb023604ac23b80bd0002007413c81c7064e00bc03740718396419a037ce09013a00b421f817e803b096423b84591c1210140169421087e007c0208b4302be06e2006c0150176046c095834308ee09640008323033a06d404f800d04ea088c10a810f0aaa01bc038824d032e066436186c9003901c615980c908b2320c0678cc918c20f2c92a809507f61ec490e808f05fe021453b8cfe80df06d404f843f0ada110c1fb81c4801b067419182b3023604ac064847708b2000414380db06060be43258009001a018c07182a10242138c0a3811f0e161b1c6418c5325aa4a1c1fd843f1516035409a40158176046c095834308ee02f40008e5f006a4d84922851b0a3e148c2a9801504fe09e419181c702d2016c36a807101fe076405891e101020094097930722ae3c4c0cd4015a6c2154c28f851b248a00d472f80bb023604ac22c80010226402c0a886d5017a096422c801504ea08c402782e718c2033c664812d24aa06ec3d8921d03ae0424001802380460e14259915c802b1b5400784250ada0d7c07c8e1f002a07c40ec80e300dd0546089825901b609d41598113201603240008c61019e33240969255012a0fec3d687b10ede209c90e875701de023c17f847f007a05442b68395005215f40c3866127ae06141b8842d21622d5a047c0e305da075c0474147852a081c08140f981f2076202bc057053e112407281a705fd00fe02b813f053e112417f80e502ea134c01f81468217042c1da404795862adc55e8a2715720e8455d403d9d0606640a4403b807a42a4770803b02ee0e24023416f82363a0c0b741cd8a36090a074c46901d2139206dc1b5013e036a0a0c30305f20a84366412380ae013c151845080930504024411f8386092a03ac0570546145c08f401181be071403a800f002103c61a980f0803f08240e99422801f003c00f410996f212c45d6409da84210140be81f9013a042479a83791e6104261c2837b21ed026605f80a7018e4a0c19280e7099614ac04c40e79c120c3c1db8e3323f212240c6856500aa039c08486a9060103b67b181a91e41007e076801e80830734332804081b7036c14340df8e8a07140b293ca81b70be414f80db01be0a7427a9312813b048c027809c837f2d241f98b46834744b47a28375223d06761918112831f010c1ad93cb0a4a068c0e241558236127a0a3d33724c6068c352849680df1b54037819d028e289a037c6d5031e08340df806f02a9075e2fe83f307ce32f20e9c0b5059603320e7c1cd1ed607020e6c6651581072e8dd81a921dd07068ce91911fa61fd4825406f80de15f40bd81c1019907261ed8b0e838312d42608b20837f2aec55e84a7158506f65278bad058e2da2076c0ed0815062e0c583e083732d0466b8b4682ff2d0c5828aaa82b32ac45568a27158612045604147833a0b5c51c413582be051a085c10b1efe05fc77f412f826a04bc60484ad17fd0426187810882830ba40ac405980b20f5203dc14100f506de00088ae807f002401f41b38dee101a0d5c033070d069e26982f0834b305456f41a181c60f4209ac13517e501be0378aa1154e129c54d419f9e9610547a0419d85b20b54561406f80de13042548cfc821b04340b2419b94522aac1618ac883273d2c79e84191e81063e7dd9033041e456a0c6d1e107b217441b040f997de0e1407c418b862207aa093c363024d01be0378d0281af) (ReplayFast.packedGroup 6 0x4d5c004807700a600cc00f801707f208fc05e800b00d2048c006814b006100360298131001a015c115400da6ae19a433980150439002e0039357001201dc0298033003e005c1fc80bd030211dc009800b02964932005c0530262002c23294210932013402583fd050201fa005ce5f26c2478428d835a8013001c0298131027e00040058009017e132c0068e0907ba060423a8c82801b02ac05380a526ae014c3a28e3323f20edc00e82f3021a149c9319271266e483c06b84770e4213a2004c00700a604c49ab83550032002c000857f1c1200242388443001e003439a80150185003e0298131038e0c9c11680c2801b002c000857f1c12002421f844308e2001c029813126ae0d5400c834f04b21164007801b001a478c0918025284204949f486250042008c28891e102063c4c1a39186804b0a7c23492630a22039200ec0531ace4b74292835e801f002c000857f1c12002421f8443000e014c098935706aa003c8f18123003a04949f4862500420f2c011c23d0ae230e2010c6c50d82030a00ec29f08d24c9a007c00b000215fc70480090886001c029813126ae0d5400c834f001b01d40c14009800e014c098935706aa006400580010afe382422c8477002600240e38327045a4b7419f4009880a38241a7935700a61194a10800f23c6044c09182310c120c241ad836105e600246328fe925a600340378c37084206b45be8a5317622ecc09681e6801b0ffc0064019a6ae19bc340843b002b0a9c0334013a5fe0f3463284230041002e003805302624d5c09f8e5f006a4d8403991e10142146c28e855306aa36fc6b3807909c20a9c151811d038e10ec1188045050e060c325835a800f000400384750b1a002a006cb9b16e62e4c2db8a488017001c238800b017200cc0aa811b002e4bfc009800d1c11004e08d80df02261ccc1c6810700250036005811b000e02e4019815525fe0d0c03b80bd08ea11c422c80011cbe4d849228bd10a3e148c285882124ee009437686f102264d4c0a491e101be058c014801d0346006400a800d0d6e2e6a00ec01d00fd005601481a3003238dc006801519be02cc2238b5728062922010c18d06b900760d880288033068c71b819f082a0e14898400da8260e14041400b800e002c0398e09017e029c08d847101be38cc8fc83b702260a5c2e8818d0a56208426580d68017002c003847104fe044c06f938b001609fc00384710226037c704800725fe11c4005827f0226037c96a811b06aa032423a80011cbe4d84922851f0aa6142c23d870b0dda125c00c802902b601040e781c100420dc4006401984fe0acc000801d0042008c0068e3706e200648ce4023819a02d42bd857d07f612bc67d40218052337c010817903522e2c1f48b9680433cac1b890de803b00040e780151c6e006403880cd016a05ec26383fa8033107420a8fe31dca0dd47e84015962a0fa4584400b800e11d4238800b18ca4c0400a80bf25060064926873301cd00669e093010042126200ac00700164c0400d8c65023611d423880bb06aa0d0c00a81cd05bd005600a82790646071c193882102ce012427384870039005608980df1c11002e003847500be018c97f862b002a02fc03984cb26b6002c2258890802b001c23a92ff023611c41aa8015003209e40e38821020e0f1c1a980230ace107a011c3230c5609e400ec02d013a05fa00cc303001e508200ac62b248a2084089830301be0072003c007280211640008023006602e405e802b0c9e11cc33b803b03ea025c023830f062e071c0188e83020208fc1fc834301ba0acc10d80e5075a097c93b8fc708f21624934852302ea00e400a803d004e0e6c7828ef31dda3bec00c8ef0804f009c1bd8fb51e0900f67f9901f245e00f200ac043009e016478b839b032a00540c981711e1e3c6200ac143002a2efa02cc02703fe14f40c981390ecd013e027839b02e604ea027c00102da07fc0764047800e500401180bd005611cc33b803b0cd602e4019811b022605541fc8343036a037c96a809f02ea01147f2816306e6024c02c822b01d20f2a01ec3ad207e400c80982110f0a1f3c39f80eb072204441e3903c8077046c00b402b8302001a011c0072802000401e93c1017e4a0c9a580a5014e02ac0118317182e011c327867702ae0374027802b045e04040f9402ba69602fc055847b2782000402d836b00aa3b8408b802b007501565fa83ef17c5013e000805f00c6132c96f80f4808f4ff405f4043899248da011c03d017e029c9e080070002305c0898165036a008a01ec007005f00042bf402780da2ba40658a30803f04f40218024802b06a4797400d8eaa3b9a003c00d0236007c01380310226001c05493c11f8e01a40b18014800f007c0138031022611cc06f806b0236003402780b90356025c1a1808d09ee01140e1802f000638240148e5f09fe49145e8815b0a3e001c0d080472656042a013c01f0236003401380a927823f1c10d81aa804f007c239811b001a000401380b90356025c11f83f9044e0d0c0648229081200f402a81c70e5a0404149868701ca013431e91d306b60e5202ac0890566044c0878010807b046c39082ed007a0b740a9816e804f007c239864f001a013c08983172506046c2418073017e029c04c8161009a07d47048405093238cc8fc8271031a14ac3cb80550ece)) (q (ReplayFast.packedGroup 4 0x18ac95e8477002a0742004c00f00d6000c030801300ba003405d812b0656100c069801708e60a1413e81130012063a00bc00300ca4c040009421080a05f407f80af00a900561ab8c82801f000c030801300ba003c006401380060046032938a801f02ec07e400d857a4ce41d3400b81460672003c0fb035500160a28003823600340da809f0006001c000800501ba163440893730cf2045400b80c101c21704005400d800e0014001800d0002204400b400d800e0004063904d0225000e0038005000e0004006828304ea09fc009806b001e00d498093611cbe0f2402f80e10aa6142436a82bd011204ac08980c92016005400880030032087c8ea8f690052056c0944019815a11b466440159ee20c841fe80908027003413f80070442030408981b5013e03849808132801f001c099400d800e04cc01a930126c2017c29180370579002e99c9259026e055c23d836703aa2d0c5fa85ab17c5002608c810e800f001c9ab8009017203cc00b800b00a20112005c00726ae002400b83f900ee08fc05e80f30066014c00f800b2606479421f80b1024608f400781c71d06052c5ee800d01c64f6a007c00726ae00241fc807700a600cc00f80bd00164794091847303024c0c00b823f000200fc0068499009a06941f98ae0801b2f44115400b800e) (q (ReplayFast.packedGroup 2 0x2601780058006002404d800d000a0042006c003001203dc04d800104fe0184032805d002600348ea80bb001601ac095811306560364069810d031e11c4641400b8016000a004c003002600240038005817e031c002852b23f1002600480b703550026009800300020184032805d001a003c03580090cf6) (ReplayFast.packedGroup 1 0x8d80030002026c003400180060024002805d00c200040a781ae8013001400180011022001c004800300ba0184005806b0579)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30499 : (runProg 6 (evenMask 217) (s30499,get4 s30499 0) p30499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h70 h72 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u70 Z382 70) 72) 88)
  have u68 := (R u88 (R u72 (R u70 Z391 70) 72) 88)
  have u80 := (R u88 (R u72 (R u70 Z393 70) 72) 88)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30499 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R Z7191 u82 82),(R u1 Z5 1)⟩,⟨Z1297,Z4694,Z1297,Z1297⟩,⟨(R Z2130 u106 106),Z5579,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6407,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,Z7331,(R u65 Z447 65)⟩,⟨Z1433,Z5161,Z1433,Z1433⟩,⟨Z2319,Z5792,Z2319,Z2319⟩,⟨Z3116,Z6591,Z3116,Z3116⟩⟩,⟨⟨(R u70 Z714 70),Z4336,Z7624,(R u70 Z714 70)⟩,⟨(R Z1551 u86 86),(R Z5280 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u40 Z2469 40),Z5870,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3258 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z986,Z4498,Z7763,Z986⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z5383 u86 86) u106 106),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2678,Z6152,Z2678,Z2678⟩,⟨Z3543,(R Z6880 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7229 u82 82),(R u65 Z31 65)⟩,⟨Z1326,Z4726,Z1326,Z1326⟩,⟨Z2149,(R Z5633 u106 106),Z2149,Z2149⟩,⟨Z3004,Z6450,Z3004,Z3004⟩⟩,⟨⟨Z512,(R Z4222 u84 84),Z7353,Z512⟩,⟨Z1483,Z5188,Z1483,Z1483⟩,⟨Z2348,Z5812,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6662,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4368,Z7657,(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),(R Z5303 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2528 113),(R Z5960 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z6783 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z1072 u86 86),Z4536,Z7807,(R Z1072 u86 86)⟩,⟨Z1912,(R Z5406 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R Z6194 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R Z7066 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7252 u82 82),(R u65 Z129 65)⟩,⟨Z1363,(R Z5076 u86 86),Z1363,Z1363⟩,⟨Z2218,(R Z5689 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6510,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z4262 u86 86),Z7422,(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨Z1507,(R (R Z5206 u84 84) u86 86),Z1507,Z1507⟩,⟨Z2364,Z5831,Z2364,Z2364⟩,⟨Z3209,Z6691,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4408,Z7700,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1730,(R Z5329 u86 86),Z1730,Z1730⟩,⟨(R u49 Z2545 49),(R Z6006 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z6823 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1159 88),Z4608,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1941,Z5453,Z1941,Z1941⟩,⟨(R u63 Z2824 63),Z6242,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3665,Z7128,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z4138,(R (R Z7288 u82 82) u118 118),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1399,(R Z5120 u106 106),Z1399,Z1399⟩,⟨(R u36 Z2247 36),Z5729,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3095,Z6547,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z659 79),(R Z4298 u86 86),Z7480,(R u79 Z659 79)⟩,⟨Z1525,(R Z5244 u84 84),Z1525,Z1525⟩,⟨(R Z2395 u106 106),(R Z5852 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3238 63),(R Z6738 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z941,Z4456,Z7735,Z941⟩,⟨(R Z1815 u100 100),(R Z5352 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R Z6845 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z1264,Z4646,Z1264,Z1264⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5541,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R Z2881 u24 24),Z6298,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3735,Z7166,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R Z7197 u82 82),(R u65 Z19 65)⟩,⟨Z1305,Z4699,Z1305,Z1305⟩,⟨Z2135,Z5583,Z2135,Z2135⟩,⟨Z2965,Z6418,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4188,Z7338,Z459⟩,⟨Z1447,(R Z5173 u106 106),Z1447,Z1447⟩,⟨Z2329,(R Z5796 u106 106),Z2329,Z2329⟩,⟨Z3120,Z6616,Z3120,Z3120⟩⟩,⟨⟨(R Z720 u80 80),(R Z4343 u106 106),Z7633,(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5285 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u80 80) u104 104),Z5891,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨(R u127 Z3263 127),(R Z6767 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1025,Z4506,Z7767,Z1025⟩,⟨Z1873,(R Z5389 u86 86),Z1873,Z1873⟩,⟨(R (R Z2696 u84 84) u100 100),Z6158,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3563,(R Z7040 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7235 u82 82),(R u1 Z37 1)⟩,⟨(R Z1335 u82 82),(R Z5059 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2153,Z5639,Z2153,Z2153⟩,⟨Z3013,Z6474,Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4234 u84 84),Z7361,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,(R (R Z5193 u84 84) u86 86),Z1494,Z1494⟩,⟨Z2352,(R Z5818 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6667 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4376,Z7679,(R u79 Z753 79)⟩,⟨(R Z1655 u80 80),(R Z5310 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2532 113),(R Z5966 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R Z6789 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1083,Z4544,Z7837,Z1083⟩,⟨Z1922,(R Z5411 u86 86),Z1922,Z1922⟩,⟨Z2768,(R Z6204 u82 82),Z2768,Z2768⟩,⟨Z3614,Z7096,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3883,(R Z7256 u82 82),Z194⟩,⟨Z1371,(R (R Z5081 u86 86) u106 106),Z1371,Z1371⟩,⟨Z2229,Z5698,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6518,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R Z4270 u86 86),Z7431,Z618⟩,⟨Z1511,(R Z5223 u84 84),Z1511,Z1511⟩,⟨Z2368,Z5835,Z2368,Z2368⟩,⟨Z3219,(R Z6696 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z886,Z4420,Z7708,Z886⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5337 u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2549 49),(R Z6015 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R (R Z6827 u68 68) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u88 (R u72 Z1218 72) 88),Z4618,(R u88 (R u72 Z1218 72) 88),(R u88 (R u72 Z1218 72) 88)⟩,⟨(R u70 Z1968 70),(R Z5492 u106 106),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u127 Z2840 127),Z6255,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,Z7134,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4146,(R (R Z7292 u82 82) u118 118),(R u15 Z314 15)⟩,⟨Z1407,Z5134,Z1407,Z1407⟩,⟨Z2254,(R Z5737 u106 106),Z2254,Z2254⟩,⟨Z3100,Z6552,Z3100,Z3100⟩⟩,⟨⟨Z677,(R Z4306 u86 86),(R Z7484 u118 118),Z677⟩,⟨Z1530,(R (R Z5251 u84 84) u106 106),Z1530,Z1530⟩,⟨(R Z2400 u106 106),Z5856,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z6746 u68 68) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4466,(R Z7739 u118 118),(R Z965 u84 84)⟩,⟨(R u36 Z1821 36),(R Z5359 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2634 113),Z6127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z6851 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z1274,(R Z4656 u106 106),Z1274,Z1274⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5557,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2912,Z6311,Z2912,Z2912⟩,⟨Z3746,Z7171,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R Z7216 u82 82),(R u65 Z23 65)⟩,⟨Z1310,Z4708,Z1310,Z1310⟩,⟨Z2140,Z5599,Z2140,Z2140⟩,⟨Z2984,Z6430,Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),(R Z4198 u84 84),Z7342,(R Z483 u12 12)⟩,⟨Z1464,Z5178,Z1464,Z1464⟩,⟨Z2339,Z5802,Z2339,Z2339⟩,⟨Z3124,(R Z6623 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z729 15),Z4352,Z7646,(R u15 Z729 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5293 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z5911,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z6774 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z1038,Z4518,Z7784,Z1038⟩,⟨Z1896,(R Z5396 u86 86),Z1896,Z1896⟩,⟨Z2700,(R Z6163 u118 118),Z2700,Z2700⟩,⟨Z3577,(R Z7047 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7243 u82 82),(R u1 Z45 1)⟩,⟨(R Z1339 u82 82),(R (R Z5066 u84 84) u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2157,Z5648,Z2157,Z2157⟩,⟨(R Z3017 u106 106),Z6479,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4244 u84 84),Z7392,(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5197 u84 84) u86 86),Z1499,Z1499⟩,⟨Z2356,Z5823,Z2356,Z2356⟩,⟨Z3194,Z6676,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z768 15),Z4388,Z7686,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5982 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z6808 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z1100 u6 6) u24 24),Z4552,Z7841,(R (R Z1100 u6 6) u24 24)⟩,⟨(R u40 Z1926 40),(R Z5416 u86 86),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2775,(R Z6218 u82 82),Z2775,Z2775⟩,⟨Z3618,Z7104,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4124 u84 84),(R (R Z7270 u82 82) u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1389,(R Z5086 u86 86),Z1389,Z1389⟩,⟨Z2237,Z5721,Z2237,Z2237⟩,⟨Z3084,Z6523,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z634 15),(R Z4280 u86 86),Z7441,(R u15 Z634 15)⟩,⟨Z1515,(R Z5231 u84 84),Z1515,Z1515⟩,⟨Z2378,(R Z5840 u106 106),Z2378,Z2378⟩,⟨Z3226,(R Z6704 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z917,Z4428,Z7724,Z917⟩,⟨Z1765,(R Z5341 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R Z6020 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R Z6834 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z1236,Z4630,Z1236,Z1236⟩,⟨(R u40 Z1980 40),(R Z5514 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2849 127),Z6274,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3706,Z7141,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4162 u106 106),Z7297,(R u1 Z415 1)⟩,⟨(R Z1420 u12 12),Z5142,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u76 Z2275 76),Z5742,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,Z6559,Z3108,Z3108⟩⟩,⟨⟨(R Z693 u6 6),Z4314,Z7568,(R Z693 u6 6)⟩,⟨Z1538,(R Z5260 u84 84),Z1538,Z1538⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5860,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z972,Z4478,Z7747,Z972⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5365 u86 86),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u36 Z2655 36),Z6134,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3517,(R (R Z6861 u68 68) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z1286,(R Z4668 u106 106),Z1286,Z1286⟩,⟨(R u40 Z2044 40),(R Z5567 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u49 Z2930 49),Z6334,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3760,(R Z7177 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,(R Z7224 u82 82),(R u65 Z27 65)⟩,⟨Z1318,Z4716,Z1318,Z1318⟩,⟨Z2144,Z5619,Z2144,Z2144⟩,⟨Z2992,Z6439,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z496 76),(R Z4206 u84 84),Z7349,(R u76 Z496 76)⟩,⟨Z1471,Z5183,Z1471,Z1471⟩,⟨Z2343,Z5806,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6656,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4360,Z7651,(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),(R (R Z5297 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2524 49),Z5943,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z6778 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1048,(R Z4526 u106 106),Z7793,Z1048⟩,⟨Z1901,(R (R Z5401 u86 86) u106 106),Z1901,Z1901⟩,⟨(R u113 Z2738 113),(R Z6182 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R Z7052 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7247 u82 82),Z88⟩,⟨Z1344,(R Z5072 u84 84),Z1344,Z1344⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6494,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4254 u86 86),(R Z7397 u118 118),(R u76 Z595 76)⟩,⟨Z1503,(R (R Z5202 u84 84) u86 86),Z1503,Z1503⟩,⟨Z2360,Z5827,Z2360,Z2360⟩,⟨Z3198,(R Z6682 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4400,Z7693,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R Z5992 u68 68),Z2541,Z2541⟩,⟨Z3320,(R Z6817 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z1142,(R Z4596 u106 106),(R Z7851 u118 118),Z1142⟩,⟨Z1932,(R Z5424 u106 106),Z1932,Z1932⟩,⟨Z2779,(R (R Z6226 u82 82) u118 118),Z2779,Z2779⟩,⟨Z3637,Z7117,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R Z7284 u82 82),(R u65 Z238 65)⟩,⟨Z1394,Z5102,Z1394,Z1394⟩,⟨Z2242,(R Z5725 u106 106),Z2242,Z2242⟩,⟨Z3091,Z6535,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z648 79),(R Z4290 u86 86),Z7450,(R u79 Z648 79)⟩,⟨Z1519,(R Z5236 u84 84),Z1519,Z1519⟩,⟨Z2388,(R Z5847 u106 106),Z2388,Z2388⟩,⟨(R u63 Z3232 63),(R Z6710 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z926,Z4448,(R Z7728 u118 118),Z926⟩,⟨Z1811,(R Z5346 u86 86),Z1811,Z1811⟩,⟨(R u49 Z2598 49),(R Z6027 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z6839 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z1257,Z4638,Z1257,Z1257⟩,⟨(R (R Z2025 u71 71) u104 104),Z5531,(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨Z2859,Z6282,Z2859,Z2859⟩,⟨Z3718,Z7151,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4172,Z7306,(R u65 Z437 65)⟩,⟨(R u76 Z1426 76),Z5147,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z5749,Z2295,Z2295⟩,⟨Z3112,Z6566,Z3112,Z3112⟩⟩,⟨⟨(R Z697 u6 6),Z4322,(R Z7595 u118 118),(R Z697 u6 6)⟩,⟨(R Z1547 u86 86),(R Z5266 u84 84),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5865,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z979,(R Z4486 u106 106),Z7758,Z979⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5369 u86 86),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2665,Z6146,Z2665,Z2665⟩,⟨Z3536,(R Z6873 u68 68),Z3536,Z3536⟩⟩,⟨⟨Z1293,Z4680,Z1293,Z1293⟩,⟨Z2105,(R Z5571 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z6342 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,(R Z7185 u82 82),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R Z7192 u82 82),(R u1 Z12 1)⟩,⟨Z1298,Z4696,Z1298,Z1298⟩,⟨(R Z2131 u106 106),Z5580,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6410,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4182,Z7332,(R u65 Z449 65)⟩,⟨(R u76 Z1436 76),Z5166,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2321,Z5793,Z2321,Z2321⟩,⟨Z3117,Z6592,Z3117,Z3117⟩⟩,⟨⟨(R u70 Z715 70),Z4338,Z7626,(R u70 Z715 70)⟩,⟨(R Z1552 u86 86),(R Z5281 u84 84),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2477,Z5871,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z990,Z4500,(R Z7764 u118 118),Z990⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5385 u86 86),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2684,Z6154,Z2684,Z2684⟩,⟨Z3553,(R (R Z6881 u68 68) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7230 u82 82),(R u65 Z32 65)⟩,⟨Z1327,Z4728,Z1327,Z1327⟩,⟨Z2150,(R Z5634 u106 106),Z2150,Z2150⟩,⟨Z3006,Z6454,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z531 15),(R Z4224 u84 84),Z7356,(R u15 Z531 15)⟩,⟨Z1490,Z5189,Z1490,Z1490⟩,⟨Z2349,Z5813,Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z6663,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4370,Z7659,(R u79 Z749 79)⟩,⟨(R u88 Z1643 88),(R Z5307 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2529 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z6784 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z1074 u86 86),Z4538,Z7814,(R Z1074 u86 86)⟩,⟨Z1918,(R Z5407 u86 86),Z1918,Z1918⟩,⟨(R Z2750 u118 118),(R Z6195 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3596,Z7067,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7253 u82 82),(R u65 Z130 65)⟩,⟨Z1364,(R Z5077 u86 86),Z1364,Z1364⟩,⟨Z2223,Z5693,Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6511,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4264 u86 86),Z7423,(R (R u76 Z614 76) u80 80)⟩,⟨Z1508,(R (R Z5207 u84 84) u86 86),Z1508,Z1508⟩,⟨Z2365,Z5832,Z2365,Z2365⟩,⟨Z3213,Z6692,Z3213,Z3213⟩⟩,⟨⟨Z875,Z4410,Z7702,Z875⟩,⟨Z1737,(R (R Z5333 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2546 49),(R Z6007 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R Z6824 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u88 Z1162 88),Z4610,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1955,(R Z5457 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z6246,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3666,Z7129,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z286 70) 72),Z4140,(R Z7289 u82 82),(R u72 (R u70 Z286 70) 72)⟩,⟨Z1401,Z5121,Z1401,Z1401⟩,⟨Z2248,(R Z5733 u106 106),Z2248,Z2248⟩,⟨Z3096,Z6548,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),(R Z4300 u86 86),(R Z7481 u118 118),(R u79 Z660 79)⟩,⟨Z1526,(R Z5245 u84 84),Z1526,Z1526⟩,⟨(R Z2396 u106 106),Z5853,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6742 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z960,Z4458,Z7736,Z960⟩,⟨Z1817,(R Z5354 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6118,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R Z6846 u68 68) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1265,Z4648,Z1265,Z1265⟩,⟨(R u40 Z2032 40),(R Z5552 u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u88 Z2892 88),Z6302,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3737,Z7167,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7198 u82 82),(R u65 Z20 65)⟩,⟨Z1306,Z4700,Z1306,Z1306⟩,⟨Z2137,Z5584,Z2137,Z2137⟩,⟨Z2977,Z6420,Z2977,Z2977⟩⟩,⟨⟨Z478,(R (R Z4190 u84 84) u86 86),Z7339,Z478⟩,⟨Z1452,(R Z5174 u106 106),Z1452,Z1452⟩,⟨Z2330,(R Z5797 u106 106),Z2330,Z2330⟩,⟨Z3121,Z6619,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z726 15),(R Z4344 u106 106),Z7634,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5895,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3264,(R Z6768 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z1031,Z4508,(R Z7768 u118 118),Z1031⟩,⟨Z1881,(R (R Z5390 u86 86) u106 106),Z1881,Z1881⟩,⟨(R (R Z2697 u84 84) u100 100),Z6159,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3572,(R Z7042 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R (R Z7236 u82 82) u118 118),(R u1 Z38 1)⟩,⟨(R Z1336 u82 82),(R Z5060 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2154,Z5640,Z2154,Z2154⟩,⟨(R Z3014 u106 106),Z6475,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4238 u84 84),Z7367,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R (R Z5194 u84 84) u86 86),Z1495,Z1495⟩,⟨Z2353,(R Z5819 u106 106),Z2353,Z2353⟩,⟨Z3175,(R Z6668 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),Z4378,(R Z7680 u118 118),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨Z1659,(R Z5311 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R Z5968 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R Z6790 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1085,Z4546,(R Z7838 u118 118),Z1085⟩,⟨Z1923,(R Z5413 u86 86),Z1923,Z1923⟩,⟨Z2769,(R Z6210 u82 82),Z2769,Z2769⟩,⟨Z3615,Z7097,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R Z7262 u82 82),(R u1 Z211 1)⟩,⟨Z1376,(R Z5082 u86 86),Z1376,Z1376⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6519,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4271 u86 86),Z7434,(R u15 Z621 15)⟩,⟨Z1512,(R Z5224 u84 84),Z1512,Z1512⟩,⟨Z2369,Z5837,Z2369,Z2369⟩,⟨Z3222,Z6698,Z3222,Z3222⟩⟩,⟨⟨Z887,Z4422,(R Z7710 u118 118),Z887⟩,⟨(R Z1761 u100 100),(R Z5338 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6016 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3415,(R Z6828 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u88 (R u72 Z1228 72) 88),Z4620,(R u88 (R u72 Z1228 72) 88),(R u88 (R u72 Z1228 72) 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5495,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6258,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3701,(R Z7135 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4148,Z7294,(R u15 Z320 15)⟩,⟨Z1409,Z5136,Z1409,Z1409⟩,⟨(R u36 Z2256 36),Z5738,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3105,Z6554,Z3105,Z3105⟩⟩,⟨⟨Z683,(R Z4308 u86 86),Z7485,Z683⟩,⟨Z1532,(R Z5254 u84 84),Z1532,Z1532⟩,⟨Z2401,Z5857,Z2401,Z2401⟩,⟨(R u63 Z3247 63),(R Z6747 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4468,Z7740,(R Z966 u84 84)⟩,⟨(R u36 Z1822 36),(R Z5361 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z6853 u68 68),Z3496,Z3496⟩⟩,⟨⟨Z1282,(R Z4658 u106 106),Z1282,Z1282⟩,⟨(R u40 Z2038 40),Z5562,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2920 49),Z6318,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R Z7173 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7217 u82 82),(R u65 Z24 65)⟩,⟨Z1311,Z4710,Z1311,Z1311⟩,⟨Z2141,(R Z5601 u106 106),Z2141,Z2141⟩,⟨Z2987,Z6434,Z2987,Z2987⟩⟩,⟨⟨Z484,(R Z4200 u84 84),Z7345,Z484⟩,⟨Z1465,Z5179,Z1465,Z1465⟩,⟨Z2340,Z5803,Z2340,Z2340⟩,⟨(R u63 Z3127 63),(R Z6624 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4354,Z7647,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5294 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z5915,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z6775 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z1044,Z4520,Z7786,Z1044⟩,⟨Z1897,(R (R Z5398 u86 86) u106 106),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6166,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z7048 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R Z7244 u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1340 u82 82),(R Z5069 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2158,Z5654,Z2158,Z2158⟩,⟨Z3018,Z6482,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),(R Z4246 u84 84),(R Z7393 u118 118),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5199 u84 84) u86 86),Z1500,Z1500⟩,⟨Z2357,Z5824,Z2357,Z2357⟩,⟨Z3195,Z6678,Z3195,Z3195⟩⟩,⟨⟨Z811,Z4390,(R Z7687 u118 118),Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),(R Z5986 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R Z6812 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z1102 u6 6) u24 24),Z4590,(R Z7846 u118 118),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u40 Z1927 40),(R Z5417 u86 86),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2776,(R Z6220 u82 82),Z2776,Z2776⟩,⟨Z3619,Z7106,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4126 u86 86),(R Z7279 u82 82),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1390,(R Z5087 u86 86),Z1390,Z1390⟩,⟨Z2238,Z5722,Z2238,Z2238⟩,⟨Z3085,(R Z6526 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z645 79),(R Z4282 u86 86),(R Z7442 u118 118),(R u79 Z645 79)⟩,⟨Z1516,(R Z5232 u84 84),Z1516,Z1516⟩,⟨Z2382,(R Z5843 u106 106),Z2382,Z2382⟩,⟨(R Z3227 u118 118),Z6706,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z922,Z4436,(R Z7725 u118 118),Z922⟩,⟨(R u36 Z1770 36),(R Z5343 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),(R (R Z6022 u68 68) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z6836 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z1247,Z4632,Z1247,Z1247⟩,⟨Z1989,Z5520,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6278,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3708,Z7142,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4164 u106 106),Z7303,(R u1 Z420 1)⟩,⟨Z1421,Z5143,Z1421,Z1421⟩,⟨(R u76 Z2278 76),Z5743,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3109,Z6560,Z3109,Z3109⟩⟩,⟨⟨Z694,Z4316,(R Z7586 u118 118),Z694⟩,⟨Z1539,(R (R Z5261 u84 84) u106 106),Z1539,Z1539⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5861,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z973,Z4480,Z7754,Z973⟩,⟨(R u36 Z1827 36),(R (R Z5366 u86 86) u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2657 36),Z6135,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3524,(R Z6870 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z1287,(R Z4672 u106 106),Z1287,Z1287⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5568 u106 106),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u49 Z2932 49),Z6336,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,(R Z7178 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7226 u82 82),(R u65 Z28 65)⟩,⟨Z1320,Z4718,Z1320,Z1320⟩,⟨Z2145,Z5621,Z2145,Z2145⟩,⟨Z2995,(R Z6442 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z497 76),(R Z4210 u84 84),Z7350,(R u76 Z497 76)⟩,⟨Z1478,Z5185,Z1478,Z1478⟩,⟨Z2344,Z5807,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6658,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4362,Z7654,(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R Z5298 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2525 113),(R Z5947 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z6780 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z1063,(R Z4528 u106 106),(R Z7794 u118 118),Z1063⟩,⟨Z1905,(R (R Z5402 u86 86) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2739 113),(R Z6184 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7053,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R Z7248 u82 82),(R u1 Z91 1)⟩,⟨Z1345,(R Z5073 u86 86),Z1345,Z1345⟩,⟨Z2212,Z5662,Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z6495,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4255 u86 86),Z7412,(R u76 Z601 76)⟩,⟨Z1504,(R (R Z5203 u84 84) u86 86),Z1504,Z1504⟩,⟨Z2361,Z5828,Z2361,Z2361⟩,⟨Z3199,(R Z6683 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4402,Z7694,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5325 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R Z5995 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6818 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R Z1153 u24 24),Z4600,(R Z7852 u118 118),(R Z1153 u24 24)⟩,⟨(R u40 Z1935 40),Z5430,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2806,(R Z6230 u82 82),Z2806,Z2806⟩,⟨Z3639,Z7124,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R (R Z7285 u82 82) u118 118),(R u65 Z239 65)⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨Z2243,Z5726,Z2243,Z2243⟩,⟨Z3092,Z6536,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z656 79),(R Z4292 u86 86),(R Z7451 u118 118),(R u79 Z656 79)⟩,⟨Z1520,(R Z5238 u84 84),Z1520,Z1520⟩,⟨Z2389,(R Z5848 u106 106),Z2389,Z2389⟩,⟨(R u63 Z3233 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z934,Z4450,Z7729,Z934⟩,⟨(R Z1812 u100 100),(R Z5348 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6102 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z6840 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z1259,Z4640,Z1259,Z1259⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z5535 u106 106),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨Z2860,Z6283,Z2860,Z2860⟩,⟨Z3719,Z7158,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4174,Z7320,(R u65 Z440 65)⟩,⟨Z1427,(R Z5158 u106 106),Z1427,Z1427⟩,⟨Z2300,Z5750,Z2300,Z2300⟩,⟨Z3113,Z6567,Z3113,Z3113⟩⟩,⟨⟨(R u70 Z702 70),Z4326,Z7596,(R u70 Z702 70)⟩,⟨(R Z1548 u86 86),(R Z5267 u84 84),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5866,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z980,(R Z4488 u106 106),Z7760,Z980⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5371 u86 86),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u36 Z2666 36),Z6147,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3538,(R Z6875 u68 68),Z3538,Z3538⟩⟩,⟨⟨Z1294,Z4684,Z1294,Z1294⟩,⟨Z2108,Z5573,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6346,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3771,(R (R Z7186 u82 82) u118 118),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R Z7193 u82 82),(R u1 Z15 1)⟩,⟨Z1302,Z4697,Z1302,Z1302⟩,⟨(R Z2133 u106 106),Z5581,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),Z6411,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7333,(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),Z5168,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2326,Z5794,Z2326,Z2326⟩,⟨Z3118,Z6610,Z3118,Z3118⟩⟩,⟨⟨Z716,Z4340,Z7629,Z716⟩,⟨Z1553,(R Z5282 u84 84),Z1553,Z1553⟩,⟨Z2492,(R Z5875 u68 68),Z2492,Z2492⟩,⟨(R u127 Z3260 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z992 u24 24),Z4502,Z7765,(R Z992 u24 24)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5386 u86 86),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R Z2694 u100 100),Z6155,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3560,(R (R Z6883 u68 68) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7233 u82 82),(R u65 Z34 65)⟩,⟨Z1330,Z4732,Z1330,Z1330⟩,⟨Z2151,(R Z5636 u106 106),Z2151,Z2151⟩,⟨Z3009,Z6456,Z3009,Z3009⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4228 u84 84) u106 106),Z7359,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1492,Z5190,Z1492,Z1492⟩,⟨Z2350,Z5815,Z2350,Z2350⟩,⟨(R u127 Z3164 127),Z6664,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4372,Z7664,(R u79 Z750 79)⟩,⟨(R u88 Z1647 88),(R Z5308 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2530 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6787 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z1075,Z4540,(R Z7817 u118 118),Z1075⟩,⟨Z1919,(R Z5408 u86 86),Z1919,Z1919⟩,⟨Z2762,(R Z6196 u82 82),Z2762,Z2762⟩,⟨Z3602,Z7072,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3881,(R Z7254 u82 82),(R (R Z139 u68 68) u71 71)⟩,⟨Z1366,(R Z5079 u86 86),Z1366,Z1366⟩,⟨Z2224,Z5694,Z2224,Z2224⟩,⟨(R u127 Z3057 127),Z6512,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R Z4266 u86 86),Z7424,(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨Z1509,(R Z5218 u84 84),Z1509,Z1509⟩,⟨Z2366,Z5833,Z2366,Z2366⟩,⟨Z3215,(R Z6694 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z876,Z4418,(R Z7703 u118 118),Z876⟩,⟨Z1757,(R Z5334 u86 86),Z1757,Z1757⟩,⟨(R u49 Z2547 49),(R Z6008 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R Z6825 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z1181 u71 71),Z4612,(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨(R u70 Z1957 70),(R Z5489 u106 106),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z2834 127),Z6250,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3668,Z7131,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z288 70) 72),Z4142,(R (R Z7290 u82 82) u118 118),(R u72 (R u70 Z288 70) 72)⟩,⟨Z1403,Z5127,Z1403,Z1403⟩,⟨(R u36 Z2250 36),(R Z5734 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3097,Z6550,Z3097,Z3097⟩⟩,⟨⟨Z669,(R Z4302 u86 86),Z7482,Z669⟩,⟨Z1527,(R Z5246 u84 84),Z1527,Z1527⟩,⟨(R Z2397 u106 106),Z5854,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6744 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z963,Z4460,Z7737,Z963⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5356 u86 86) u106 106),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u113 Z2632 113),Z6122,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z6847 u68 68),Z3491,Z3491⟩⟩,⟨⟨Z1267,(R Z4652 u106 106),Z1267,Z1267⟩,⟨(R u40 Z2033 40),Z5554,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u88 Z2903 88),Z6306,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3739,Z7169,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7199 u82 82),(R u65 Z21 65)⟩,⟨Z1307,Z4704,Z1307,Z1307⟩,⟨Z2138,Z5586,Z2138,Z2138⟩,⟨Z2978,Z6426,Z2978,Z2978⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4192 u84 84) u86 86),Z7340,(R Z480 u12 12)⟩,⟨Z1454,(R Z5176 u106 106),Z1454,Z1454⟩,⟨Z2331,(R Z5798 u106 106),Z2331,Z2331⟩,⟨Z3122,Z6620,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z727 15),Z4348,Z7640,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5289 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2505 u80 80) u104 104),Z5903,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨(R u63 Z3265 63),(R Z6769 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1032,Z4510,Z7770,Z1032⟩,⟨Z1892,(R Z5393 u86 86),Z1892,Z1892⟩,⟨(R (R Z2698 u84 84) u100 100),Z6160,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3574,(R Z7043 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7238 u82 82),(R u1 Z43 1)⟩,⟨Z1337,(R Z5061 u84 84),Z1337,Z1337⟩,⟨Z2155,Z5642,Z2155,Z2155⟩,⟨(R Z3015 u106 106),Z6476,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4240 u84 84),Z7387,(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5195 u84 84) u86 86),Z1496,Z1496⟩,⟨Z2354,(R Z5821 u106 106),Z2354,Z2354⟩,⟨Z3177,Z6670,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),Z4380,Z7682,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z5970 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R (R Z6791 u68 68) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1094,Z4548,Z7839,Z1094⟩,⟨Z1924,(R Z5414 u86 86),Z1924,Z1924⟩,⟨Z2773,(R Z6212 u82 82),Z2773,Z2773⟩,⟨Z3616,Z7098,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,(R Z7264 u82 82),(R u1 Z213 1)⟩,⟨Z1383,(R Z5083 u86 86),Z1383,Z1383⟩,⟨Z2235,Z5717,Z2235,Z2235⟩,⟨Z3068,Z6520,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R Z4272 u86 86),Z7439,(R u15 Z622 15)⟩,⟨Z1513,(R (R Z5228 u84 84) u106 106),Z1513,Z1513⟩,⟨Z2376,(R Z5838 u106 106),Z2376,Z2376⟩,⟨(R Z3224 u118 118),Z6700,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z888,Z4424,Z7711,Z888⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5339 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2551 49),(R Z6018 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z6829 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4624 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1977,Z5509,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6262,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,Z7136,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z406,Z4158,Z7295,Z406⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨(R u36 Z2259 36),Z5739,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3106,Z6555,Z3106,Z3106⟩⟩,⟨⟨Z690,(R Z4310 u86 86),(R Z7486 u118 118),Z690⟩,⟨Z1533,(R Z5257 u84 84),Z1533,Z1533⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5858,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z967 u84 84),Z4470,Z7742,(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5362 u86 86),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2636 113),Z6131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z6854 u68 68) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1283,(R Z4660 u106 106),Z1283,Z1283⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5563,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u49 Z2921 49),Z6326,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3758,(R Z7175 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7218 u82 82),(R u65 Z25 65)⟩,⟨Z1315,Z4712,Z1315,Z1315⟩,⟨Z2142,Z5604,Z2142,Z2142⟩,⟨Z2989,Z6436,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z486 76),(R Z4202 u84 84),Z7347,(R u76 Z486 76)⟩,⟨Z1469,Z5180,Z1469,Z1469⟩,⟨Z2341,Z5804,Z2341,Z2341⟩,⟨(R u63 Z3128 63),Z6626,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4356,Z7649,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5295 u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z5931,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z6776 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1045,Z4522,Z7788,Z1045⟩,⟨Z1899,(R (R Z5399 u86 86) u106 106),Z1899,Z1899⟩,⟨(R u49 Z2707 49),(R Z6170 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R Z7049 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,(R Z7245 u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1341,(R Z5070 u84 84),Z1341,Z1341⟩,⟨Z2159,(R Z5656 u106 106),Z2159,Z2159⟩,⟨(R u63 Z3024 63),Z6483,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4250 u84 84),Z7394,(R u79 Z557 79)⟩,⟨Z1501,(R (R Z5200 u84 84) u86 86),Z1501,Z1501⟩,⟨Z2358,Z5825,Z2358,Z2358⟩,⟨Z3196,Z6679,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4392,Z7688,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5318 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),(R Z5990 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3316,(R Z6815 u68 68),Z3316,Z3316⟩⟩,⟨⟨Z1129,Z4592,(R Z7848 u118 118),Z1129⟩,⟨Z1929,Z5418,Z1929,Z1929⟩,⟨Z2777,(R Z6222 u82 82),Z2777,Z2777⟩,⟨Z3620,Z7108,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4127 u86 86),(R Z7280 u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1392,Z5088,Z1392,Z1392⟩,⟨Z2240,Z5723,Z2240,Z2240⟩,⟨Z3086,(R Z6527 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4286 u86 86) u106 106),Z7444,(R u79 Z646 79)⟩,⟨Z1517,(R Z5233 u84 84),Z1517,Z1517⟩,⟨Z2383,(R Z5844 u106 106),Z2383,Z2383⟩,⟨(R Z3228 u118 118),Z6707,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z924,Z4440,Z7726,Z924⟩,⟨Z1808,(R Z5344 u86 86),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6023 u68 68) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3452,(R (R Z6837 u68 68) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z1248,Z4634,Z1248,Z1248⟩,⟨Z2015,(R Z5525 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6279,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,Z7144,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4168,Z7304,(R u1 Z426 1)⟩,⟨(R u76 Z1423 76),Z5144,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2287 76),Z5747,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3110,(R Z6562 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z695 u6 6),Z4318,Z7587,(R Z695 u6 6)⟩,⟨Z1542,(R Z5264 u84 84),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5863,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z974,Z4482,Z7756,Z974⟩,⟨(R u36 Z1828 36),(R Z5367 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2661 36),Z6138,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3528,(R Z6871 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z1288,Z4676,Z1288,Z1288⟩,⟨Z2084,(R Z5569 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6338,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,(R Z7183 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R Z7227 u82 82),(R u65 Z29 65)⟩,⟨Z1321,Z4720,Z1321,Z1321⟩,⟨Z2146,Z5623,Z2146,Z2146⟩,⟨Z2998,(R Z6443 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z499 76),(R Z4212 u84 84),(R Z7351 u118 118),(R u76 Z499 76)⟩,⟨Z1479,Z5186,Z1479,Z1479⟩,⟨Z2345,Z5810,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4364,Z7655,(R u15 Z737 15)⟩,⟨Z1629,(R Z5299 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R Z5958 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z6781 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z1070 u86 86),Z4532,Z7795,(R Z1070 u86 86)⟩,⟨Z1906,(R Z5403 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2743 113),(R Z6186 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7058,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R Z7249 u82 82),(R u1 Z104 1)⟩,⟨Z1355,(R Z5074 u86 86),Z1355,Z1355⟩,⟨Z2214,Z5676,Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6502,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4258 u86 86),Z7413,(R u76 Z607 76)⟩,⟨Z1505,(R (R Z5204 u84 84) u86 86),Z1505,Z1505⟩,⟨Z2362,Z5829,Z2362,Z2362⟩,⟨Z3200,Z6686,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4404,(R Z7695 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1723 36),(R Z5327 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2543 49),(R Z5996 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z6819 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z1154 u24 24),Z4604,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1936 40),(R Z5436 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2814 63),(R Z6232 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R Z7126 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),Z4134,(R Z7286 u82 82),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1396,Z5113,Z1396,Z1396⟩,⟨(R u36 Z2244 36),Z5727,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3093,Z6539,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R Z4294 u86 86),Z7452,(R u79 Z657 79)⟩,⟨Z1521,(R (R Z5240 u84 84) u106 106),Z1521,Z1521⟩,⟨Z2390,(R Z5849 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R Z6733 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z935,Z4452,(R Z7730 u118 118),Z935⟩,⟨(R Z1813 u100 100),(R Z5350 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6104 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z6842 u68 68),Z3464,Z3464⟩⟩,⟨⟨Z1260,Z4642,Z1260,Z1260⟩,⟨(R (R Z2028 u71 71) u104 104),Z5538,(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨Z2870,(R Z6286 u118 118),Z2870,Z2870⟩,⟨Z3722,Z7160,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4176,Z7321,(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),Z5159,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2316,(R Z5789 u106 106),Z2316,Z2316⟩,⟨Z3114,Z6583,Z3114,Z3114⟩⟩,⟨⟨(R u70 Z705 70),Z4328,Z7604,(R u70 Z705 70)⟩,⟨Z1549,(R Z5277 u84 84),Z1549,Z1549⟩,⟨Z2454,Z5868,Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R (R Z6759 u68 68) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z984,Z4494,(R Z7761 u118 118),Z984⟩,⟨(R u36 Z1833 36),(R Z5372 u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2667 36),Z6148,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3539,(R (R Z6876 u68 68) u118 118),Z3539,Z3539⟩⟩,⟨⟨Z1295,Z4688,Z1295,Z1295⟩,⟨Z2109,Z5575,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6402,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3773,(R Z7187 u82 82),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R Z7194 u82 82),(R u1 Z18 1)⟩,⟨Z1303,Z4698,Z1303,Z1303⟩,⟨(R Z2134 u106 106),Z5582,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z6412,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7334,(R u65 Z452 65)⟩,⟨(R Z1442 u84 84),Z5169,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2328,Z5795,Z2328,Z2328⟩,⟨Z3119,Z6615,Z3119,Z3119⟩⟩,⟨⟨(R u70 Z717 70),(R Z4342 u106 106),Z7631,(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5283 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u104 104),Z5883,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3261 127),(R Z6764 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z995 u24 24),Z4504,(R Z7766 u118 118),(R Z995 u24 24)⟩,⟨Z1871,(R Z5388 u86 86),Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6156,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3561,(R Z7037 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7234 u82 82),Z35⟩,⟨Z1333,(R (R Z5057 u84 84) u86 86),Z1333,Z1333⟩,⟨Z2152,Z5638,Z2152,Z2152⟩,⟨(R Z3012 u106 106),Z6462,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4232 u84 84),(R Z7360 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1493,Z5192,Z1493,Z1493⟩,⟨Z2351,(R Z5817 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6666 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4374,Z7677,(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),(R Z5309 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2531 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z6788 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1081,Z4542,Z7836,Z1081⟩,⟨Z1920,(R Z5410 u86 86),Z1920,Z1920⟩,⟨Z2767,(R Z6202 u82 82),Z2767,Z2767⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3882,(R (R Z7255 u82 82) u118 118),(R (R Z162 u8 8) u12 12)⟩,⟨Z1369,(R Z5080 u86 86),Z1369,Z1369⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨(R u127 Z3061 127),Z6514,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R Z4268 u86 86),Z7429,(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨Z1510,(R Z5222 u84 84),Z1510,Z1510⟩,⟨Z2367,Z5834,Z2367,Z2367⟩,⟨Z3216,(R Z6695 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z885,Z4419,Z7706,Z885⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5336 u86 86),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2548 49),(R Z6011 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3366,(R Z6826 u68 68),Z3366,Z3366⟩⟩,⟨⟨(R u88 (R u72 Z1216 72) 88),Z4616,(R u88 (R u72 Z1216 72) 88),(R u88 (R u72 Z1216 72) 88)⟩,⟨(R u70 Z1959 70),(R Z5490 u106 106),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z2837 127),Z6254,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3670,Z7132,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u86 86),Z4144,(R Z7291 u82 82),(R (R u70 Z298 70) u86 86)⟩,⟨Z1405,Z5132,Z1405,Z1405⟩,⟨(R u36 Z2253 36),(R Z5736 u106 106),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3099,Z6551,Z3099,Z3099⟩⟩,⟨⟨Z671,(R Z4304 u86 86),Z7483,Z671⟩,⟨Z1529,(R Z5247 u84 84),Z1529,Z1529⟩,⟨(R Z2399 u106 106),Z5855,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3242 63),(R Z6745 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z964 u84 84),Z4462,Z7738,(R Z964 u84 84)⟩,⟨(R u36 Z1820 36),(R Z5358 u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2633 113),Z6126,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z6850 u68 68),Z3493,Z3493⟩⟩,⟨⟨Z1268,(R Z4654 u106 106),Z1268,Z1268⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5555,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6310,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3745,(R Z7170 u118 118),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R Z7215 u82 82),(R u65 Z22 65)⟩,⟨Z1308,Z4706,Z1308,Z1308⟩,⟨Z2139,(R Z5591 u106 106),Z2139,Z2139⟩,⟨Z2981,Z6428,Z2981,Z2981⟩⟩,⟨⟨(R Z481 u12 12),(R Z4194 u84 84),(R Z7341 u118 118),(R Z481 u12 12)⟩,⟨Z1456,(R Z5177 u106 106),Z1456,Z1456⟩,⟨Z2338,(R Z5801 u106 106),Z2338,Z2338⟩,⟨Z3123,(R Z6622 u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z728 15),Z4350,Z7643,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5291 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),Z5907,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6773 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1037,Z4512,Z7775,Z1037⟩,⟨Z1894,(R Z5395 u86 86),Z1894,Z1894⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6162 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3575,(R Z7044 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7240 u82 82),(R u1 Z44 1)⟩,⟨(R Z1338 u82 82),(R Z5062 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2156,Z5643,Z2156,Z2156⟩,⟨(R Z3016 u106 106),Z6478,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4242 u84 84),Z7389,(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5196 u84 84) u86 86),Z1497,Z1497⟩,⟨Z2355,(R Z5822 u106 106),Z2355,Z2355⟩,⟨Z3186,Z6674,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z762 15),Z4386,(R Z7685 u118 118),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R Z5978 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R Z6792 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z1097 u6 6) u24 24),Z4550,(R Z7840 u118 118),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u40 Z1925 40),(R Z5415 u86 86),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2774,(R Z6214 u82 82),Z2774,Z2774⟩,⟨Z3617,Z7102,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),(R Z4122 u84 84),(R Z7268 u82 82),(R Z218 u6 6)⟩,⟨Z1388,(R Z5084 u86 86),Z1388,Z1388⟩,⟨Z2236,Z5719,Z2236,Z2236⟩,⟨Z3071,Z6522,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R Z4278 u86 86),Z7440,(R u15 Z630 15)⟩,⟨Z1514,(R Z5229 u84 84),Z1514,Z1514⟩,⟨Z2377,(R Z5839 u106 106),Z2377,Z2377⟩,⟨(R Z3225 u118 118),(R Z6703 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z889,Z4426,Z7722,Z889⟩,⟨(R Z1763 u106 106),(R Z5340 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2569 113),(R Z6019 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R Z6830 u68 68),Z3418,Z3418⟩⟩,⟨⟨Z1235,Z4628,Z1235,Z1235⟩,⟨(R u40 Z1978 40),Z5510,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2847 127),Z6270,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3704,Z7139,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4160,Z7296,(R u1 Z414 1)⟩,⟨(R Z1418 u12 12),(R Z5141 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2274,Z5740,Z2274,Z2274⟩,⟨Z3107,Z6556,Z3107,Z3107⟩⟩,⟨⟨(R Z692 u6 6),(R Z4312 u86 86),Z7487,(R Z692 u6 6)⟩,⟨Z1536,(R Z5259 u84 84),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5859,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z969,Z4472,Z7744,Z969⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5364 u86 86),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2647,Z6132,Z2647,Z2647⟩,⟨Z3510,(R Z6855 u68 68),Z3510,Z3510⟩⟩,⟨⟨Z1285,(R Z4664 u106 106),Z1285,Z1285⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5564,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u49 Z2927 49),Z6330,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3759,(R Z7176 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7222 u82 82),(R u65 Z26 65)⟩,⟨Z1317,Z4714,Z1317,Z1317⟩,⟨Z2143,Z5606,Z2143,Z2143⟩,⟨Z2990,Z6438,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z488 76),(R Z4204 u84 84),Z7348,(R u76 Z488 76)⟩,⟨Z1470,Z5182,Z1470,Z1470⟩,⟨Z2342,Z5805,Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z6654,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4358,(R Z7650 u118 118),(R u15 Z732 15)⟩,⟨Z1606,(R (R Z5296 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z5939,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R (R Z6777 u68 68) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1046,Z4524,(R Z7789 u118 118),Z1046⟩,⟨Z1900,(R (R Z5400 u86 86) u106 106),Z1900,Z1900⟩,⟨(R u49 Z2719 49),(R Z6174 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,(R Z7050 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R Z7246 u82 82) u118 118),(R u65 Z70 65)⟩,⟨Z1343,(R Z5071 u84 84),Z1343,Z1343⟩,⟨Z2162,Z5659,Z2162,Z2162⟩,⟨(R u63 Z3025 63),(R Z6486 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4252 u84 84),(R Z7395 u118 118),(R u76 Z594 76)⟩,⟨Z1502,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1502,Z1502⟩,⟨Z2359,Z5826,Z2359,Z2359⟩,⟨Z3197,Z6680,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4396 u106 106),Z7689,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5320 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),(R Z5991 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z6816 u68 68) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z1141,(R Z4594 u106 106),Z7850,Z1141⟩,⟨Z1930,Z5419,Z1930,Z1930⟩,⟨Z2778,(R Z6223 u82 82),Z2778,Z2778⟩,⟨Z3635,Z7112,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4128 u86 86),(R Z7282 u82 82),(R u65 Z237 65)⟩,⟨Z1393,(R Z5095 u106 106),Z1393,Z1393⟩,⟨Z2241,Z5724,Z2241,Z2241⟩,⟨Z3087,Z6530,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4288 u86 86) u106 106),Z7448,(R u79 Z647 79)⟩,⟨Z1518,(R Z5235 u84 84),Z1518,Z1518⟩,⟨Z2384,(R Z5846 u106 106),Z2384,Z2384⟩,⟨(R Z3229 u118 118),Z6708,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z925,(R Z4444 u106 106),Z7727,Z925⟩,⟨Z1809,(R (R Z5345 u86 86) u106 106),Z1809,Z1809⟩,⟨Z2594,(R Z6026 u68 68),Z2594,Z2594⟩,⟨Z3456,(R Z6838 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z1256,Z4636,Z1256,Z1256⟩,⟨(R Z2024 u104 104),Z5530,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6280,Z2855,Z2855⟩,⟨Z3713,Z7146,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4170,(R Z7305 u118 118),(R u65 Z434 65)⟩,⟨Z1424,Z5146,Z1424,Z1424⟩,⟨(R (R Z2289 u100 100) u106 106),Z5748,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3111,(R Z6563 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R Z696 u6 6),Z4320,Z7594,(R Z696 u6 6)⟩,⟨Z1545,(R Z5265 u84 84),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5864,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z978,Z4484,(R Z7757 u118 118),Z978⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5368 u86 86),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u36 Z2664 36),Z6140,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3531,(R (R Z6872 u68 68) u118 118),Z3531,Z3531⟩⟩,⟨⟨Z1290,Z4678,Z1290,Z1290⟩,⟨Z2104,(R Z5570 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6339,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3764,(R Z7184 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3849,(R Z7228 u82 82),(R u65 Z30 65)⟩,⟨Z1324,Z4724,Z1324,Z1324⟩,⟨Z2147,Z5626,Z2147,Z2147⟩,⟨Z3002,Z6446,Z3002,Z3002⟩⟩,⟨⟨(R Z510 u106 106),(R Z4218 u84 84),Z7352,(R Z510 u106 106)⟩,⟨Z1481,Z5187,Z1481,Z1481⟩,⟨Z2347,Z5811,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4366,Z7656,(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),(R Z5301 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),(R Z5959 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z6782 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z1071 u86 86),Z4534,Z7804,(R Z1071 u86 86)⟩,⟨Z1911,(R Z5404 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z6190 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,Z7062,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7251 u82 82),(R u65 Z128 65)⟩,⟨Z1356,(R Z5075 u86 86),Z1356,Z1356⟩,⟨Z2217,Z5679,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6504,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z4260 u86 86),Z7417,(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1506,(R (R Z5205 u84 84) u86 86),Z1506,Z1506⟩,⟨Z2363,Z5830,Z2363,Z2363⟩,⟨Z3201,Z6690,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4406,Z7696,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1729,(R Z5328 u86 86),Z1729,Z1729⟩,⟨(R u49 Z2544 49),(R Z5999 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z6820 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u88 Z1156 88),Z4606,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1938 40),(R Z5447 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2815 63),Z6234,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,Z7127,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z277 70) 72),Z4136,(R Z7287 u82 82),(R u72 (R u70 Z277 70) 72)⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨Z2245,Z5728,Z2245,Z2245⟩,⟨Z3094,Z6546,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),(R Z4296 u86 86),Z7458,(R u79 Z658 79)⟩,⟨Z1522,(R Z5243 u84 84),Z1522,Z1522⟩,⟨Z2394,(R Z5850 u106 106),Z2394,Z2394⟩,⟨(R u63 Z3237 63),(R Z6735 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z937,Z4454,(R Z7732 u118 118),Z937⟩,⟨(R Z1814 u100 100),(R Z5351 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),Z6106,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R Z6843 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z1262,Z4644,Z1262,Z1262⟩,⟨(R Z2029 u71 71),Z5540,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u40 Z2871 40),Z6290,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3733,Z7162,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4178,(R Z7330 u118 118),(R u65 Z446 65)⟩,⟨(R u76 Z1432 76),Z5160,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2318,Z5790,Z2318,Z2318⟩,⟨Z3115,Z6588,Z3115,Z3115⟩⟩,⟨⟨(R u70 Z706 70),Z4334,(R Z7621 u118 118),(R u70 Z706 70)⟩,⟨(R Z1550 u86 86),(R (R Z5278 u84 84) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u40 Z2465 40),Z5869,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3257 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z985,Z4496,Z7762,Z985⟩,⟨(R u36 Z1834 36),(R Z5382 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2669,Z6150,Z2669,Z2669⟩,⟨Z3540,(R Z6878 u68 68),Z3540,Z3540⟩⟩,⟨⟨Z1296,Z4692,Z1296,Z1296⟩,⟨Z2121,Z5577,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6406,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,(R Z7190 u82 82),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30499 ok30499)
