import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 131956428636200) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849485) (lf 108858027212870) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332403) (lf 765703201487142950) (lf 8255332403) (lf 8255332403))) (node (node (lf 84122371432581) (lf 112163272884264) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971431) (lf 1008926176720928840) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 5460866824533992112136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712106216) (lf 1098971775352111146) (lf 16712106216) (lf 16712106216))) (node (node (lf 10035389081661512728584) (lf 123154966315024) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 94300641405253634983526424) (lf 76972189843468) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778327) (lf 666609716033650700) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 1099005860212703288) (lf 3490065) (lf 3490065))) (node (node (lf 48932092846101) (lf 7896134288639582126104) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535120453641) (lf 909820589593149482) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820872) (lf 945832893065330700) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 10847144907794660253702) (lf 9150666020136072118318) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1071978770998050958) (lf 1004423676739420234) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681396) (lf 1098969576328593446) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10403029131) (lf 123157383241780) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 1080987069696573518) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486395928) (lf 747672310840082440) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 70926889558125) (lf 97862441009202) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 702645107438092312) (lf 14161207443) (lf 14161207443)) (node (lf 16980074677) (lf 1098955282677751820) (lf 16980074677) (lf 16980074677)) (node (lf 1925349) (lf 765688906225369100) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 120952453726276) (lf 3391773) (lf 3391773))) (node (node (lf 3959660571) (lf 9150422815860589019164) (lf 3959660571) (lf 3959660571)) (node (lf 13490503816) (lf 1004411580500721714) (lf 13490503816) (lf 13490503816)) (node (lf 1117020816129425608) (lf 6272640663966070390804) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 927848735286345744) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 1008926175378751540) (lf 3825541129) (lf 3825541129)) (node (lf 12396716465226540187664) (lf 14966161488) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 801734196724121642) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321394720907) (lf 123158725681224) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363716797751741530132) (lf 122608834625599) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675162) (lf 74772159856648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 1044932977333436466) (lf 974943) (lf 974943))) (node (node (lf 10537312403) (lf 1116976278524985368) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 81370236518420) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 801717706734059532) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 1044943972181147718) (lf 3211559) (lf 3211559))) (node (node (lf 85837127537679366701088780) (lf 900818886352863272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410282221707) (lf 14965932088) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930637) (lf 7305712375291212873748) (lf 68727060930637) (lf 68727060930637)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 107212853018652) (lf 13355901063) (lf 13355901063)) (node (lf 352269) (lf 1135030263614505014) (lf 352269) (lf 352269)) (node (lf 8929206034056095482002) (lf 7248535640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 945849385739649066) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 1135024766928781398) (lf 5301723143) (lf 5301723143)) (node (lf 135252212596902) (lf 74773166751752) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832853149) (lf 74772696924168) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 111056580591672) (lf 3285391) (lf 3285391))) (node (node (lf 10268893331) (lf 7527091320773662916632) (lf 10268893331) (lf 10268893331)) (node (lf 127008023060679) (lf 1004413778718703654) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118569510) (lf 990868890010025996) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424565) (lf 1099005860212703312) (lf 3424565) (lf 3424565))) (node (node (lf 270351) (lf 123157785034792) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 122609640030276) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 81369766592532) (lf 16040911023) (lf 16040911023)) (lf 3424615)))) (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 1135039055815114792) (lf 1400995) (lf 1400995)) (node (lf 120960038027404) (lf 1044943972181205062) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 801731996895559718) (lf 16443662547) (lf 16443662547))) (node (node (lf 684626317392527492) (lf 15033983016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1974447) (lf 9298239987019668127816) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951430) (lf 630578719186059272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 97861098733618) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 1008905282241593360) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 76972189941772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 666609717912698892) (lf 1827031) (lf 1827031)) (node (lf 3490067) (lf 108857557303364) (lf 3490067) (lf 3490067))) (node (node (lf 84626873552489231146975240) (lf 1008926173499703320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 48933703852101) (lf 945849386612178986) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487591464) (lf 76973062357004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260741))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1008908583192444980) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434573) (lf 122609103372362) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028083) (lf 91266713419814) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 837769597188259894) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 1008926177660452950) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 765686708007419912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 7748524321546269409330) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 9297861658262689251352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072733) (lf 1004400583371014164) (lf 2072733) (lf 2072733)) (node (lf 1925351) (lf 7748398199865981878284) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 1044950569250865220) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 1008923974744850460) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 1004418177570586674) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 9002758786880050085908) (lf 7315742795) (lf 7315742795)) (lf 3178833))) (node (node (node (lf 1105927) (lf 1080971122617221136) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8043618185729653817398) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 122609640079442) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 9002812842170206535722) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 123158994116684) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154581) (lf 1004384089891045384) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605901) (lf 74774038904840) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 111055641018424) (lf 2056431) (lf 2056431))) (node (node (lf 10537345173) (lf 1008901984243531800) (lf 10537345173) (lf 10537345173)) (node (lf 11953940559313576148996) (lf 1044916484390510612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 909804095509299212) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 111057922818122) (lf 3424553) (lf 3424553))) (node (node (lf 10478164982626875768844) (lf 1135006070465789992) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129206509461643) (lf 122610311200824) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630630988) (lf 8560090972305744085012) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440987))) (node (node (node (lf 22541666164741) (lf 878301993364799516) (lf 22541666164741) (lf 22541666164741)) (node (lf 164933992267788) (lf 1008919578711539770) (lf 164933992267788) (lf 164933992267788)) (node (lf 16443482261) (lf 1044956066809110620) (lf 16443482261) (lf 16443482261)) (node (lf 66528306077785) (lf 891806190077001770) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892722831) (lf 131956429054064) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 1044909887320743944) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1098953083654373384) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 120952453726264) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 9297978751853001097240) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489772093634) (lf 1004423674323501094) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 7453376395475658784780) (lf 15638257831) (lf 15638257831)) (node (lf 3473719) (lf 134148204101720) (lf 3473719) (lf 3473719))) (node (node (lf 778267) (lf 123158724673576) (lf 778267) (lf 778267)) (node (lf 51132458688525) (lf 122610311200836) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856946281) (lf 1044916484390387732) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 827433) (lf 7527172397661583638574) (lf 827433) (lf 827433)) (node (lf 61028197556295) (lf 1098987168514957382) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 9002812839971183280166) (lf 16846315731) (lf 16846315731))) (node (node (lf 900803498022609030) (lf 123158389964846) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 1008926176989364300) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 6124985639985762959368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 945853783786061874) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 1008919575892967440) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 76972190007308) (lf 16845856947) (lf 16845856947)) (node (lf 1843422) (lf 747674507715854348) (lf 1843422) (lf 1843422)) (node (lf 3293461) (lf 945866977925742660) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107194376) (lf 9150666008041444212760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166948361) (lf 1004423674591936554) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 9002956940865608237068) (lf 136904835915977) (lf 136904835915977)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 8855337974269622157364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434513) (lf 122609640030288) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662517) (lf 1098969576328790054) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 123158390063162) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 1080987070501879898) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 765686710691774472) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 1044932977064804402) (lf 16980599005) (lf 16980599005))) (node (node (lf 10182728842672787832836) (lf 837753097467265048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516143) (lf 122605479165972) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 801717703244398604) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 134148203937860) (lf 3490079) (lf 3490079))) (node (node (lf 14698111123) (lf 1135030261869674524) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385855918146) (lf 97863783407666) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 765693305882492948) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 878300893584719896) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 1008918478931460150) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 115455969452114) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 945849385739550762) (lf 16712130791) (lf 16712130791))) (node (node (lf 918813498284261508) (lf 123159128334414) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93694038668630720082395158) (lf 74773166587912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846287716428) (lf 74772696825864) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1958111) (lf 127550328700984) (lf 1958111) (lf 1958111))) (node (node (lf 10537312389) (lf 6862999526919656341528) (lf 10537312389) (lf 10537312389)) (node (lf 98531217821735768226848834) (lf 1098959680724262932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 827461) (lf 1044912086343680012) (lf 827461) (lf 827461)) (node (lf 3408175) (lf 1098989367538319434) (lf 3408175) (lf 3408175))) (node (node (lf 121506572230797) (lf 927841584031383592) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634004080183119200394) (lf 134155384815672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 891794094777892884) (lf 7449731119) (lf 7449731119)) (lf 3244381))) (node (node (node (lf 40134926082057) (lf 963877533110681628) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567594819598) (lf 1135030263882940474) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283284) (lf 1098999263142862940) (lf 16376283284) (lf 16376283284)) (node (lf 113643749955258445950943288) (lf 990885382684540970) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706439) (lf 138553498820732) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 1099000913752653832) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218653) (lf 1044909887589253128) (lf 139103322218653) (lf 139103322218653)) (node (lf 3391755) (lf 115455969345592) (lf 3391755) (lf 3391755))) (node (node (lf 14429905047) (lf 9150422813661565763608) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 122606687453222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 891789699281633292) (lf 16577781927) (lf 16577781927)) (lf 3326265)) (node (node (lf 86441664369572614215221262) (lf 123158993141800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388872717) (lf 14966161476) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323242064) (lf 81371108933652) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 30239321546759) (lf 1008919577906233390) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813078204559) (lf 1004418179181199434) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 91265371144230) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 918841538447507508) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 1135030265090900044) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426767385) (lf 666607518889443336) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250171) (lf 891810587452407858) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 1117015862554853392) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 1044912086343999500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 747674509863337996) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 111057922768964) (lf 3424537) (lf 3424537))) (node (node (lf 10268885140) (lf 123155771621404) (lf 10268885140) (lf 10268885140)) (node (lf 57729796874249) (lf 1099000916034355242) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 990868891083964428) (lf 136905372803273) (lf 136905372803273)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 810737552788455440) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 1008919578308886580) (lf 7046766631) (lf 7046766631)) (node (lf 62127843385361) (lf 122610311200848) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712114405) (lf 8560280133385698639910) (lf 16712114405) (lf 16712114405))) (node (node (lf 42333143965709) (lf 1135009371618508858) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639445) (lf 1135039062526099568) (lf 3825639445) (lf 3825639445)) (node (lf 120410684874907) (lf 801715507710803976) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 1044932977064869938) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931263069331460) (lf 963853888912687128) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 614467) (lf 81370236452884) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 7748434228663000907788) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 134148204101700) (lf 3260709) (lf 3260709))) (node (node (lf 8043618171440365453450) (lf 900815587817930792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416455883) (lf 14965833784) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 765693307761541140) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342675))) (node (node (node (lf 13355786375) (lf 963877532842246168) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 8855401025763917086774) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309248211) (lf 120952655151192) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 93465736577066) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 123159664943190) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 74773166686216) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 891787498379329544) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034801) (lf 108857557303352) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 1008905282778464280) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768159698950) (lf 122606687027238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 909804095509397516) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 7248478288) (lf 3195187) (lf 3195187))) (node (node (lf 14832345229) (lf 1116992771199516712) (lf 14832345229) (lf 14832345229)) (node (lf 44535388921925) (lf 122609103093828) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 1044916484390191124) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 79791760605869320014209028) (lf 1135014318951071772) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745419407) (lf 9298077857433082495048) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 1099005860212703327) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437736) (lf 945849387484594218) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 44531361882121) (lf 6641512492847125954576) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279119897) (lf 765688908842614796) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 6567707499954620760076) (lf 139103053652125) (lf 139103053652125)) (node (lf 3375377) (lf 134148203937848) (lf 3375377) (lf 3375377))) (node (node (lf 48929945346057) (lf 9298059816646293913624) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259987013) (lf 122606955462698) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 909804096448970764) (lf 66528037642313) (lf 66528037642313)) (lf 3473723)) (node (node (lf 1237135) (lf 123159127375912) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 108858027147334) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175186152) (lf 1098959680724369428) (lf 16175186152) (lf 16175186152)) (lf 3441009))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 90117) (lf 90117)) (node (lf 2214830097) (lf 136354475212840) (lf 2214830097) (lf 2214830097)) (node (lf 14765629642) (lf 122608834773062) (lf 14765629642) (lf 14765629642)) (node (lf 7718199347) (lf 765703202024013862) (lf 7718199347) (lf 7718199347))) (node (node (lf 110510650499205) (lf 113262784528424) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 1080987069293920328) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 6124949611188743929864) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1044928579286925354) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512712200) (lf 1116971880478474256) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1531963) (lf 122604942295052) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 7748299120674179547148) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 134148204101688) (lf 3522833) (lf 3522833))) (node (node (lf 48930482233353) (lf 1008919576429838360) (lf 48930482233353) (lf 48930482233353)) (node (lf 57730333745223) (lf 1004413778987139114) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820840) (lf 76971720179724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 10847144912192706764806) (lf 7379517383576880857140) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1071978770998018190) (lf 1044946171204460618) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 91264834371622) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 123158390014004) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 1117015866715603022) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 8560036922513145774088) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 97863783186482) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 7379400274593406222360) (lf 12013756563) (lf 12013756563)) (node (lf 16980074653) (lf 1099000914021089292) (lf 16980074653) (lf 16980074653)) (node (lf 1990885) (lf 765688907030675468) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 127550328799300) (lf 3440925) (lf 3440925))) (node (node (lf 6107144219) (lf 1008916278163341340) (lf 6107144219) (lf 6107144219)) (node (lf 127556839325832) (lf 1004413779524010034) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621465800) (lf 747678907372978196) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 981891930814890000) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 1080987067951743028) (lf 7046897705) (lf 7046897705)) (node (lf 12396716465226405969936) (lf 134148203995216) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443547829) (lf 801734197529428010) (lf 16443547829) (lf 16443547829))) (node (node (lf 112709673787531) (lf 927853686511222860) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170901) (lf 127558314950719) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029609626) (lf 74772696727560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 9003056040948131495986) (lf 909407) (lf 909407))) (node (node (lf 12147925139) (lf 1134990677302902808) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512800755778) (lf 122605479329812) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 9002812825677532119052) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 1098987168515063878) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875818004) (lf 918833285130780712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129206375243915) (lf 122609640030264) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389533805) (lf 801722102901522452) (lf 8389533805) (lf 8389533805)) (lf 3342681))) (node (node (node (lf 13356032135) (lf 810737553593761820) (lf 13356032135) (lf 13356032135)) (node (lf 892971) (lf 9150666024534118629430) (lf 892971) (lf 892971)) (node (lf 16443482323) (lf 14966161496) (lf 16443482323) (lf 16443482323)) (node (lf 2039929) (lf 93464394498090) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 123159933378650) (lf 5301985295) (lf 5301985295)) (node (lf 135252212596886) (lf 122604674023432) (lf 135252212596886) (lf 135252212596886)) (node (lf 139103053766861) (lf 990866690986868744) (lf 139103053766861) (lf 139103053766861)) (node (lf 3318163) (lf 111057922768952) (lf 3318163) (lf 3318163))) (node (node (lf 10268893319) (lf 1008906382290108440) (lf 10268893319) (lf 10268893319)) (node (lf 118210990497927) (lf 122606687223846) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1044912086343778316) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 134148204101712) (lf 3359031) (lf 3359031))) (node (node (lf 778273) (lf 1116994970222805032) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 6376063044) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 1044916484390289428) (lf 16040714415) (lf 16040714415)) (lf 3506535)))) (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 1135043453861691432) (lf 1466531) (lf 1466531)) (node (lf 14765629580) (lf 1044957722384859206) (lf 14765629580) (lf 14765629580)) (node (lf 16443662515) (lf 801731998506172454) (lf 16443662515) (lf 16443662515))) (node (node (lf 7379382255801213173892) (lf 138551552344104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174669969) (lf 1008919579919499340) (lf 16174669969) (lf 16174669969)) (node (lf 999917328870719638) (lf 630578719991365640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 891810587452309554) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724123619464) (lf 1008908580776525840) (lf 79724123619464) (lf 79724123619464)) (node (lf 11585104751532957843482) (lf 122604942393356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 9002677717688710758412) (lf 1827023) (lf 1827023)) (node (lf 3522835) (lf 1044943972181000260) (lf 3522835) (lf 3522835))) (node (node (lf 84628054252200188107210772) (lf 1080987066072694808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729796874309) (lf 1004418177033715754) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 1098955282677628940) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293509))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 7527172400960118521908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523155985) (lf 1098989367538212938) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114419) (lf 91265371340838) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 963877534855512118) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1080987070233444438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 765686708812726280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 891810590002561074) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 783709901133512728) (lf 1220629) (lf 1220629)) (node (lf 138550948823196) (lf 81370236256276) (lf 138550948823196) (lf 138550948823196)) (node (lf 1990887) (lf 765688908372852748) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 115455969345604) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 1008926173768138780) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 122607492595762) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 6567806583544469602324) (lf 7315742763) (lf 7315742763)) (lf 3211601))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 2617319431) (lf 2617319431)) (node (lf 3959808043) (lf 7527172402059630149686) (lf 3959808043) (lf 3959808043)) (node (lf 12470512453668972421186) (lf 1004423677276291154) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 93463052222506) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093893) (lf 1080976073842098252) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566751380) (lf 1004393985495842824) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398229021) (lf 1098953083654176776) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 5369266232) (lf 2056415) (lf 2056415))) (node (node (lf 99516071190661) (lf 8855220865286147522584) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940561512599404548) (lf 1044957719029415956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 893029) (lf 76971183112204) (lf 893029) (lf 893029)) (node (lf 3162411) (lf 945866979670638666) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 837769590141796392) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314768011) (lf 127558314950712) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 801722104780570644) (lf 1957999) (lf 1957999)) (lf 3473755))) (node (node (node (lf 22541666230281) (lf 878304192388087836) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 1008923976758116410) (lf 1433647) (lf 1433647)) (node (lf 16376365266) (lf 1044957723861254236) (lf 16376365266) (lf 16376365266)) (node (lf 66528306077753) (lf 891806191956049962) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 131956429316208) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 1044957718224109576) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 1044909887320686600) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 127550328799288) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 7379535382582227583000) (lf 14429642899) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 1044926379995160614) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 891789697402585100) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 1099005860212736104) (lf 3506487) (lf 3506487))) (node (node (lf 778263) (lf 1080973869248479272) (lf 778263) (lf 778263)) (node (lf 59928551710733) (lf 127550328922180) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722695761) (lf 81371108868116) (lf 62129722695761) (lf 62129722695761)) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 1315106070263562244) (lf 1008916279371300910) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 43435743043599) (lf 1099000917913403462) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 91264028966950) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803498022609028) (lf 819754099167117364) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 9150566957436944203852) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882121) (lf 666607515399782408) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 97862440910898) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1008923973939544080) (lf 5570453523) (lf 5570453523)) (node (lf 12550758555) (lf 122604942458892) (lf 12550758555) (lf 12550758555)) (node (lf 843877) (lf 747674508521160716) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 111056580591684) (lf 3326229) (lf 3326229))) (node (node (lf 84122774184073) (lf 9298275989428408090648) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259970569) (lf 1044957720505810986) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1044912086343942156) (lf 136905372803301) (lf 136905372803301)) (lf 3227975))) (node (node (node (lf 73733) (lf 3506559) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 9298059832039456702516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418185) (lf 6376063056) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104933028069) (lf 945847188461338662) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 1080966176089964602) (lf 1155085) (lf 1155085)) (node (lf 3557187605) (lf 1117015867520909402) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139083) (lf 801715504221143048) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549853) (lf 1098976173398556722) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182836931263069331474) (lf 900803493189976088) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1597507) (lf 1004411578487455764) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 801717704049704972) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 120953527566404) (lf 3522847) (lf 3522847))) (node (node (lf 12550627467) (lf 9150666010240467468316) (lf 12550627467) (lf 12550627467)) (node (lf 99739700883462732043010058) (lf 122607492759602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 7748398204264028389396) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 9597689991) (lf 918823944382414872) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 9150503894947532996662) (lf 129204361715851) (lf 129204361715851)) (node (lf 14698602707) (lf 122609640243282) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 93464394399786) (lf 16712130775) (lf 16712130775))) (node (node (lf 918820095555379338) (lf 1080977173353726030) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855654) (lf 122604673859592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567303803656044572) (lf 1044909887320522760) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 137455464202462) (lf 7248314424) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12147990677) (lf 7379508360984463310872) (lf 12147990677) (lf 12147990677)) (node (lf 98530627489893313900199942) (lf 1099000914557960212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 76973062160396) (lf 16443580645) (lf 16443580645)) (node (lf 3440943) (lf 115455969345616) (lf 3440943) (lf 3440943))) (node (node (lf 10537312397) (lf 963870381587218472) (lf 10537312397) (lf 10537312397)) (node (lf 8634058123378647646346) (lf 108858027065412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 909808493555810324) (lf 16175194347) (lf 16175194347)) (lf 3277149))) (node (node (node (lf 79791760533807327459983364) (lf 123158389817372) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 1008918480139419720) (lf 11745452199) (lf 11745452199)) (node (lf 134155184259220) (lf 1099000919389798492) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955258445950812216) (lf 1044928579018293290) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892968591) (lf 138553499082876) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 666609717040283660) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 1098953083654602760) (lf 16980353229) (lf 16980353229)) (node (lf 3440907) (lf 120952453791800) (lf 3440907) (lf 3440907))) (node (node (lf 7896026202252887867526) (lf 7600959361861928157208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1646665) (lf 1098969576328912934) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 9002902897670079692812) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 1269911) (lf 1080976068271767592) (lf 1269911) (lf 1269911)) (node (lf 59929625501773) (lf 134148203995204) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323209296) (lf 1098959680724205588) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 1008926174976098350) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717199) (lf 111057050468426) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159669) (lf 990883183661088806) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5033517067) (lf 927848737702264884) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 9150666036628746534988) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248486510664) (lf 6272640657369000624136) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846119099) (lf 909824986230325298) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 1135030261064368144) (lf 12013707411) (lf 12013707411)) (node (lf 1532085) (lf 1044957718492545036) (lf 1532085) (lf 1532085)) (node (lf 942187) (lf 8560036924712169029644) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 1098989367538040900) (lf 3490073) (lf 3490073))) (node (node (lf 10268885128) (lf 1116978477548240924) (lf 10268885128) (lf 10268885128)) (node (lf 57730333745161) (lf 122607492333618) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 9003001976861882023948) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195211))) (node (node (node (lf 172037) (lf 878300893047848976) (lf 172037) (lf 172037)) (node (lf 31338833174537) (lf 9150512901047276126260) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226540220488) (lf 127550328922192) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 136905641205941) (lf 1044926380263669798) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5167521805) (lf 1135014320964337722) (lf 5167521805) (lf 5167521805)) (node (lf 7852204085) (lf 1135043460572610680) (lf 7852204085) (lf 7852204085)) (node (lf 138003407790235) (lf 9002812823478508863496) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 97863783350322) (lf 1007727) (lf 1007727))) (node (node (lf 86321931657363) (lf 981868287690604568) (lf 86321931657363) (lf 86321931657363)) (node (lf 680003) (lf 122605479264276) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 801717705391882252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 909835983628353606) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 123156979630120) (lf 1286173) (lf 1286173)) (node (lf 129206509478091) (lf 122608834625592) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 9002776801278559600660) (lf 7584194667) (lf 7584194667)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 123156242300952) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 1008926175512969270) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 122610311200856) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 1098971775351849002) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 123159665205334) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 122604673957896) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 891787498916200456) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 1044943972181000248) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 8855247886883911794712) (lf 3691192343) (lf 3691192343)) (node (lf 118211393167559) (lf 91265841004582) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 76971183210508) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 134148203937872) (lf 3309875) (lf 3309875))) (node (node (lf 990878240020267148) (lf 1135007169977434152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132727140427) (lf 6375997508) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 81371108671508) (lf 16040943823) (lf 16040943823)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 100066497314856) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040452263) (lf 1008919579651063880) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254355) (lf 1099005867393450088) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905708437736) (lf 9002956957358282653738) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10035172900632860393480) (lf 1008889889078575120) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279021593) (lf 1004396184787566604) (lf 66524279021593) (lf 66524279021593)) (node (lf 9298167940976811278492) (lf 666609714423037964) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3408145) (lf 1044956066809086008) (lf 3408145) (lf 3408145))) (node (node (lf 48932092846103) (lf 1008918476918194200) (lf 48932092846103) (lf 48932092846103)) (node (lf 40136939708425) (lf 93464864260138) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 8117477196528920117260) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 1826967) (lf 123159664312360) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 122608834707526) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 6567806593440074252326) (lf 1990771) (lf 1990771)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 138553498501160) (lf 2214797329) (lf 2214797329)) (node (lf 120960038027404) (lf 990900776048754758) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577896691) (lf 8560054953404329705510) (lf 16577896691) (lf 16577896691))) (node (node (lf 110511187370117) (lf 117660831105064) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071952929991475342) (lf 1117015866312949832) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164759) (lf 6272523563778688778248) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 9003056036550084984874) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 1008901983706660880) (lf 9731956877) (lf 9731956877)) (node (lf 11584834533905444192282) (lf 1004411577950584844) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843423) (lf 666609716570521612) (lf 1843423) (lf 1843423)) (node (lf 3358995) (lf 909835981346619460) (lf 3358995) (lf 3358995))) (node (node (lf 48932092911641) (lf 8855364980474223640600) (lf 48932092911641) (lf 48932092911641)) (node (lf 48933166964745) (lf 93464864358442) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 990868890010124300) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 7896026217641687826484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8781650092016033906830) (lf 1044957722653294666) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 91265371242534) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 1080971125033140276) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 1135030265225117774) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 747672312182259720) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 1098976173398458418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 1008892088638734360) (lf 14161240211) (lf 14161240211)) (node (lf 1482909) (lf 1004393986301149204) (lf 1482909) (lf 1482909)) (node (lf 1876163) (lf 7305676342096147333132) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 7248412740) (lf 3473693) (lf 3473693))) (node (node (lf 6107389979) (lf 1008918477186629660) (lf 6107389979) (lf 6107389979)) (node (lf 127556839325832) (lf 97862910869554) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621449416) (lf 8560036929110215540756) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490127))) (node (node (node (lf 10000375941) (lf 123156242235408) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 1117015864970772532) (lf 7046766601) (lf 7046766601)) (node (lf 1728595) (lf 134155384815696) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 801734198066298922) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112710479093899) (lf 963882483530252364) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443154611) (lf 630578720997998600) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956382669815962) (lf 990866690986672136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 1098976173398786098) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321931657349) (lf 6641611576436974796824) (lf 86321931657349) (lf 86321931657349)) (node (lf 11953832472922519257092) (lf 990873288258060308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 860261) (lf 76970377805836) (lf 860261) (lf 860261)) (node (lf 3326247) (lf 111056580640842) (lf 3326247) (lf 3326247))) (node (node (lf 10478164982626875817996) (lf 123157382332456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314800843) (lf 14965997624) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 7748434233061047418900) (lf 7584194637) (lf 7584194637)) (lf 3359067))) (node (node (node (lf 1122313) (lf 878300893853155356) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 7527172404258653405242) (lf 7315218445) (lf 7315218445)) (node (lf 14832787605) (lf 134148203995224) (lf 14832787605) (lf 14832787605)) (node (lf 66528440393817) (lf 1044928579018194986) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731956875) (lf 123159933640794) (lf 9731956875) (lf 9731956875)) (node (lf 135252212498582) (lf 990866691188293640) (lf 135252212498582) (lf 135252212498582)) (node (lf 121510733389981) (lf 1044909887320621064) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326211) (lf 115454224498744) (lf 3326211) (lf 3326211))) (node (node (lf 12282175639) (lf 8855256894083166552088) (lf 12282175639) (lf 12282175639)) (node (lf 127008023109831) (lf 1004418176765280294) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 76973062258700) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 127550597431384) (lf 3408183) (lf 3408183))) (node (node (lf 221207) (lf 918844280247222312) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 14965997636) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 1098959680724041748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539303)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 434217) (lf 7379508373079091216430) (lf 434217) (lf 434217)) (node (lf 1695823) (lf 108858899685446) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 7748434242956652068902) (lf 16577880275) (lf 16577880275))) (node (node (lf 900799099506311300) (lf 878300895061114926) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974417) (lf 8855365009061525962828) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951382) (lf 630578720528236552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 909824986230226994) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 1008916277358034960) (lf 1204243) (lf 1204243)) (node (lf 12550824107) (lf 945832893937762316) (lf 12550824107) (lf 12550824107)) (node (lf 15101313244) (lf 6272640659568023879692) (lf 15101313244) (lf 15101313244)) (node (lf 3178773) (lf 108858899480644) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252196339615170568) (lf 1117015863091724312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 44535120437257) (lf 122606955724842) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 8560235083095773691916) (lf 136905372803303) (lf 136905372803303)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 7896107282434980642868) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843434569) (lf 1099000918181838922) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905641320629) (lf 1044926379995037734) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624369291) (lf 123158390030390) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 1117015867252473942) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 765686709349597192) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 9002902918560800620594) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29139004497941) (lf 810731499300388888) (lf 29139004497941) (lf 29139004497941)) (node (lf 516155) (lf 122605479067668) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 8560054939110678544396) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 127550328864836) (lf 3408159) (lf 3408159))) (node (node (lf 14698127515) (lf 1080987066341130268) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 1004423675128807474) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 765693304271880212) (lf 7181262891) (lf 7181262891)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 1008916279908171830) (lf 7181033515) (lf 7181033515)) (node (lf 12470404365078690807826) (lf 1044950569250971730) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 891806189405798442) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 1135019269370642508) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 1004400582565707784) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 891787497708224520) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 5906137144) (lf 2023663) (lf 2023663))) (node (node (lf 10268876933) (lf 9150368770466037219352) (lf 10268876933) (lf 10268876933)) (node (lf 1630279) (lf 81371108990996) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 945832893065134092) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 111057922883658) (lf 3457325) (lf 3457325))) (node (node (lf 10537361557) (lf 900819985864507432) (lf 10537361557) (lf 10537361557)) (node (lf 8634058124478226456770) (lf 7248535608) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 9002812830075578630164) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 918841536836894748) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 1080987068354396218) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14765670548) (lf 120953527591004) (lf 14765670548) (lf 14765670548)) (node (lf 66528305946681) (lf 9002902914162754109482) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706443) (lf 136354475565176) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 74774039224328) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218701) (lf 74774039166984) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 7248412728) (lf 3260681) (lf 3260681))) (node (node (lf 12282159239) (lf 1008908581313396760) (lf 12282159239) (lf 12282159239)) (node (lf 8486430125394151096454) (lf 1044957720237375526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 7748524300655548481548) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 516111) (lf 1117002666804314152) (lf 516111) (lf 516111)) (node (lf 51132727140421) (lf 127558314950724) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323242088) (lf 1098959680724140052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1008918478394589230) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 111057050402890) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 891803990382542886) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 837768497676632116) (lf 1138699) (lf 1138699)) (node (lf 11289920813158069854226) (lf 1080987069562355788) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106505241) (lf 666607516205088776) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 97863783088178) (lf 16846315707) (lf 16846315707))) (node (node (lf 82814444134824463330082835) (lf 1008926172962832400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845856939) (lf 990868890211549196) (lf 16845856939) (lf 16845856939)) (node (lf 942181) (lf 747674509326467084) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 990902974870536260) (lf 3375385) (lf 3375385))) (node (node (lf 84122707067016) (lf 819740897712603164) (lf 84122707067016) (lf 84122707067016)) (node (lf 57730333810761) (lf 93465736896554) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388489) (lf 76973062422540) (lf 132506789388489) (lf 132506789388489)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 1008918478797242420) (lf 3825541159) (lf 3825541159)) (node (lf 44535388905489) (lf 14965997648) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980582645) (lf 1044926379995103270) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957195) (lf 1080971125435793466) (lf 1140957195) (lf 1140957195)) (node (lf 7852171315) (lf 1135030266030424154) (lf 7852171315) (lf 7852171315)) (node (lf 121510733373595) (lf 7305712368694143107080) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 945853785531105330) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10182836929063844724740) (lf 918817891967893528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 565315) (lf 909808494965243924) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 7305712370893166362636) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 127550597431364) (lf 3178789) (lf 3178789))) (node (node (lf 14698111115) (lf 9298275991627431346204) (lf 14698111115) (lf 14698111115)) (node (lf 99740291179273090748661770) (lf 1099000916571226162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 765693306419363860) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 10134560903) (lf 918841536568459288) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 1008919578443104310) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309215443) (lf 1098993765584724050) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 990885382684344362) (lf 16712130743) (lf 16712130743))) (node (node (lf 918820095354028164) (lf 1135020368882270286) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 1004411577682149384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492372788972978204) (lf 74774039003144) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067577) (lf 134148203774008) (lf 8658067577) (lf 8658067577))) (node (node (lf 12147925125) (lf 7527082313574408159256) (lf 12147925125) (lf 12147925125)) (node (lf 98531217785703672605851654) (lf 1004396186532397094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16376463589) (lf 1098955282677432332) (lf 16376463589) (lf 16376463589)) (node (lf 3457327) (lf 120952453791824) (lf 3457327) (lf 3457327))) (node (node (lf 121506572181645) (lf 123157516566568) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 122608834625604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 81369229623316) (lf 16175194343) (lf 16175194343)) (lf 3293533))) (node (node (node (lf 79791760605864921497911300) (lf 1080971123422527516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452175) (lf 8855355999663247949896) (lf 11745452175) (lf 11745452175)) (node (lf 16376365204) (lf 127550597431391) (lf 16376365204) (lf 16376365204)) (node (lf 113643749955258445145505848) (lf 93465736773674) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7600842263877932630150) (lf 1135043458626453624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638497305) (lf 1004384090159480844) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (node (lf 3490059) (lf 127550328864824) (lf 3490059) (lf 3490059))) (node (node (lf 1253401) (lf 1008916277894905880) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 1099000915765919782) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 909804095912099852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)) (node (node (lf 1269903) (lf 1117004865827602472) (lf 1269903) (lf 1269903)) (node (lf 51132727140365) (lf 134155384815684) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132188991568) (lf 1044916484659019796) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 10846928735012546469894) (lf 1080987067549089838) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1071978770998051014) (lf 122609103208522) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 1044926379994841126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 80396297311661228071944203) (lf 963877534721294388) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 133602945179827) (lf 1008923978100293710) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549287205854838808) (lf 747672308692598792) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9298289549712696230074) (lf 97861904138290) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 9150666003643397701648) (lf 14161191059) (lf 14161191059)) (node (lf 1532061) (lf 76973062479884) (lf 1532061) (lf 1532061)) (node (lf 13060808272824844976194) (lf 747674511205515276) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3522841) (lf 115454224498756) (lf 3522841) (lf 3522841))) (node (node (lf 10268868744) (lf 9150368772665060474908) (lf 10268868744) (lf 10268868744)) (node (lf 128106595147913) (lf 97862910771250) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465828) (lf 1044912086612508684) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 819744752043212816) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 1008923976355463220) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396576851988690042896) (lf 127558314950736) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114357) (lf 9003056034351061729318) (lf 16712114357) (lf 16712114357))) (node (node (lf 5167620109) (lf 927851487487967304) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864341) (lf 9298276037806919712880) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 74771354550280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 1098976173398622258) (lf 1007711) (lf 1007711))) (node (node (lf 99516071190675) (lf 123155503185944) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630403) (lf 945837291984273428) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8117369110137863028748) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 108857557385286) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 1116988373152940072) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813212455051) (lf 122609103093816) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742797) (lf 801722101290909716) (lf 7315742797) (lf 7315742797)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 123158389784600) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 1080987068085960758) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 127550328922200) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 891806189405896746) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 1080981571400237142) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 945830694914506760) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 8560181037701221892104) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 108858899480632) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 9297969744653746339864) (lf 5838675991) (lf 5838675991)) (node (lf 127007486189767) (lf 122606687125542) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927719) (lf 945832893065232396) (lf 7449927719) (lf 7449927719)) (node (lf 3326259) (lf 120953527566416) (lf 3326259) (lf 3326259))) (node (node (lf 270363) (lf 900822184887795752) (lf 270363) (lf 270363)) (node (lf 59928820162635) (lf 14965932100) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 1098959680723943444) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 110510650499207) (lf 109962102112296) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452239) (lf 1008923977697640520) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587159) (lf 134148204101727) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712122612) (lf 1044928579018358826) (lf 16712122612) (lf 16712122612))) (node (node (lf 10035389073414974177288) (lf 810727101253877776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11511025036863824265240) (lf 1004400582834143244) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 666609715228344332) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 120953527566392) (lf 3440913) (lf 3440913))) (node (node (lf 31337759285257) (lf 8855355973274968883224) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933703852103) (lf 122606955561002) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129453998121) (lf 909804097791148044) (lf 62129453998121) (lf 62129453998121)) (lf 3522875)) (node (node (lf 1826959) (lf 1117010363385823272) (lf 1826959) (lf 1826959)) (node (lf 59928551661581) (lf 945864779774967878) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 765703199876530214) (lf 7852679251) (lf 7852679251)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3277173) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 1117024657037197352) (lf 1368227) (lf 1368227)) (node (lf 13758972044) (lf 1004423676470984774) (lf 13758972044) (lf 13758972044)) (node (lf 16846332147) (lf 765703203366191142) (lf 16846332147) (lf 16846332147))) (node (node (lf 110511187435657) (lf 15033720872) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433745) (lf 1135030264822464584) (lf 1433745) (lf 1433745)) (node (lf 135804116066455) (lf 630578718380752904) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 1098971775352274986) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956873) (lf 7379508356586416799760) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957909034) (lf 909804096918732812) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827035) (lf 8559955859918876213260) (lf 1827035) (lf 1827035)) (node (lf 3424531) (lf 108857020432452) (lf 3424531) (lf 3424531))) (node (node (lf 48932092846089) (lf 1008923974476415000) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729259986953) (lf 122606955659306) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1044912086343876620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 1008906384169156660) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523156041) (lf 111057922941002) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936103172250566708) (lf 1044926379994939430) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476787339) (lf 1135014320561684532) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9150666037728258162766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 765686707202113544) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619436) (lf 7453376416366379712562) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 8855139800492854706200) (lf 14161436819) (lf 14161436819)) (node (lf 2072757) (lf 1004396185324437524) (lf 2072757) (lf 2072757)) (node (lf 1876131) (lf 765688907835981836) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 134148203872324) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 1008919576698273820) (lf 10537361555) (lf 10537361555)) (node (lf 15570903176) (lf 122607492530226) (lf 15570903176) (lf 15570903176)) (node (lf 1925227) (lf 747678909252026388) (lf 1925227) (lf 1925227)) (lf 3539279))) (node (node (node (lf 81373256810629) (lf 123158389719056) (lf 81373256810629) (lf 81373256810629)) (node (lf 10920940896786378440712) (lf 1135030263480287284) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63228026216531) (lf 115455096979538) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 801734199408476202) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787525) (lf 123158993854540) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573461) (lf 666607518017028104) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 1044909887320424456) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 108856349327416) (lf 2056439) (lf 2056439))) (node (node (lf 99516339658901) (lf 7379481339386699038744) (lf 99516339658901) (lf 99516339658901)) (node (lf 97926681079912863791333380) (lf 1004423673115541524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 891789696731381772) (lf 7852630117) (lf 7852630117)) (node (lf 3375401) (lf 1044946171204337738) (lf 3375401) (lf 3375401))) (node (node (lf 10478164980977407000588) (lf 1080962874132037672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410416439435) (lf 120952655151160) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389501005) (lf 801722103438393364) (lf 8389501005) (lf 8389501005)) (lf 3391835))) (node (node (node (lf 22541129293831) (lf 819744752848519196) (lf 22541129293831) (lf 22541129293831)) (node (lf 892941) (lf 1008916280176607290) (lf 892941) (lf 892941)) (node (lf 16443400341) (lf 134155384815704) (lf 16443400341) (lf 16443400341)) (node (lf 66528440295481) (lf 93465736675370) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956871) (lf 1080983770423492698) (lf 9731956871) (lf 9731956871)) (node (lf 1107986125593821334) (lf 1004423672310235144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 74774039101448) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 5906235448) (lf 3350935) (lf 3350935))) (node (node (lf 14429659287) (lf 9150404799263056248856) (lf 14429659287) (lf 14429659287)) (node (lf 118211393151111) (lf 122606687289382) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1098955282677530636) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1099005860212703320) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 927851479636181032) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 120952655151172) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 9002902902068126203924) (lf 1974385) (lf 1974385)) (lf 3178857)))) (node (node (node (node (lf 9518817189505810874372) (lf 3375481) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 335877) (lf 1008905284254859310) (lf 335877) (lf 335877)) (node (lf 44535523139655) (lf 122608834936902) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 801732000385220646) (lf 16577880243) (lf 16577880243))) (node (node (lf 900803497552822404) (lf 123156980588590) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107552912) (lf 1008923977966075980) (lf 16107552912) (lf 16107552912)) (node (lf 1108007568553853078) (lf 630578721870413832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 97861904039986) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 1008918476381323280) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 1004418175020449804) (lf 12550824091) (lf 12550824091)) (node (lf 15101313244) (lf 6567788564747913576460) (lf 15101313244) (lf 15101313244)) (node (lf 3277077) (lf 111056043720772) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107210760) (lf 1135030261601239064) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57730333745221) (lf 990885382885965866) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 945832894810177548) (lf 132506789404873) (lf 132506789404873)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008916279773954100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523123217) (lf 115455096930384) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549875) (lf 91266713518118) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 927848738104918074) (lf 13624500363) (lf 13624500363)) (node (lf 3825639475) (lf 1135030265761988694) (lf 3825639475) (lf 3825639475)) (node (lf 138003542139091) (lf 8560054936911655288840) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599029) (lf 9002920932959310135346) (lf 16980599029) (lf 16980599029))) (node (node (lf 83417800140907063963435012) (lf 819738698689347608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516151) (lf 81370236354580) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 9002776796880513089548) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 7248478276) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 1117015863360159772) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 1044957721042681906) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 7305676346494193844244) (lf 16040943819) (lf 16040943819)) (lf 3260753))) (node (node (node (lf 2617368583) (lf 89620398538776) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380318601226) (lf 9150485880549023481910) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 12470512451469747699730) (lf 1044957723190165586) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 93463857528874) (lf 16712130803) (lf 16712130803))) (node (node (lf 7526974222789667537028) (lf 123159128072270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772796967) (lf 122604673761288) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 74772159954952) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 120952453627960) (lf 2023647) (lf 2023647))) (node (node (lf 12147957909) (lf 6715425574329711493144) (lf 12147957909) (lf 12147957909)) (node (lf 47834058006599) (lf 122605479493652) (lf 47834058006599) (lf 47834058006599)) (node (lf 958565) (lf 76971719983116) (lf 958565) (lf 958565)) (node (lf 3359023) (lf 990902975944425546) (lf 3359023) (lf 3359023))) (node (node (lf 10537361549) (lf 918834384642424872) (lf 10537361549) (lf 10537361549)) (node (lf 8043708269824413548682) (lf 14966161464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 81368424316948) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 40134926016521) (lf 927848736091652124) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 1117015865373425722) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134155184259220) (lf 122610311331932) (lf 134155184259220) (lf 134155184259220)) (node (lf 66527500640313) (lf 93464394596394) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222791) (lf 136354475827320) (lf 11745222791) (lf 11745222791)) (node (lf 31339772715033) (lf 1098953083654496264) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890863261) (lf 1098953083654438920) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326217) (lf 134148203872312) (lf 3326217) (lf 3326217))) (node (node (lf 14429642887) (lf 8855274908481676066840) (lf 14429642887) (lf 14429642887)) (node (lf 8486466154191170060422) (lf 91266713640998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 891789697939456012) (lf 16577781959) (lf 16577781959)) (lf 3277113)) (node (node (lf 778255) (lf 1135017065582231592) (lf 778255) (lf 778255)) (node (lf 59928820162629) (lf 7248535620) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 1044916484390453268) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 9150503890549486485550) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 122609103142986) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 91264834273318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 900827139937992756) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357093109778) (lf 1117015866581385292) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 66526426882073) (lf 666607517547266056) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 1098976173398360114) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 1080987065535823888) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 1004423672578670604) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 7748380185467472363532) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 1044946171204288580) (lf 3408153) (lf 3408153))) (node (node (lf 84122707067016) (lf 900805692213231644) (lf 84122707067016) (lf 84122707067016)) (node (lf 48933703852041) (lf 122606955888682) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835899593) (lf 1098955282677694476) (lf 136904835899593) (lf 136904835899593)) (lf 3342663))) (node (node (node (lf 106501) (lf 878287698908119056) (lf 106501) (lf 106501)) (node (lf 2751782921) (lf 7896134304032744914996) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418129) (lf 120952655151184) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028021) (lf 91266713583654) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946296333) (lf 1116999922454822970) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 1117024664016584816) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 801715506368626696) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 9002956961756329164850) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931262867980292) (lf 927825091356852248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 581699) (lf 1004413777510744084) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 801717704855011340) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 1099005860212703300) (lf 3195173) (lf 3195173))) (node (node (lf 14698373275) (lf 819750793317302312) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233316286277107722) (lf 6375899192) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 8560054943508725055508) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 11208302727) (lf 963859940656201752) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 1008923976489680950) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 1099000918718709842) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1044928579018096682) (lf 16577880279) (lf 16577880279))) (node (node (lf 918820095555379332) (lf 981902379597906006) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123407757334) (lf 909801897895477256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 1098953083654275080) (lf 15101305051) (lf 15101305051)) (node (lf 8658067569) (lf 108857020432440) (lf 8658067569) (lf 8658067569))) (node (node (lf 6641530511650192507012) (lf 7896017195049270280216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 98531217821732469624815622) (lf 1004400584578973734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 891789696731480076) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 127550328864848) (lf 3162419) (lf 3162419))) (node (node (lf 14832345237) (lf 1080963973643681832) (lf 14832345237) (lf 14832345237)) (node (lf 1679437) (lf 111057050353732) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 81369766494228) (lf 16175194319) (lf 16175194319)) (lf 3342685))) (node (node (node (lf 79791760605869319544422404) (lf 1116999920441557020) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 127558314983528) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098971775352045610) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 684626310882066448) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 1004393985764278284) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 6272559594774731063308) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 7248478264) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 9150485864056349065240) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964805) (lf 1004400584847409194) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7748542315054057996300) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 1826971) (lf 1135019264605519912) (lf 1826971) (lf 1826971)) (node (lf 59928820162573) (lf 1004413780866187334) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194345) (lf 9003056024455457079316) (lf 16175194345) (lf 16175194345)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109426215) (lf 1117015864568119342) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 999912930287337614) (lf 990902975072010314) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 91266713321510) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9597722763) (lf 981891933230809140) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 1008926177123582030) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900403601495359512) (lf 747672310303211528) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 945853783786160178) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 9298275985030361579536) (lf 12013723795) (lf 12013723795)) (node (lf 2072763) (lf 122604942622732) (lf 2072763) (lf 2072763)) (node (lf 1892581) (lf 9002758782482003574796) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 5906235460) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1008905283046899740) (lf 1269787) (lf 1269787)) (node (lf 15570903238) (lf 122607492431922) (lf 15570903238) (lf 15570903238)) (node (lf 1080992019110461640) (lf 1098955282677858316) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260747))) (node (node (node (lf 565253) (lf 918841536031588368) (lf 565253) (lf 565253)) (node (lf 57727112241161) (lf 9298122882434240004148) (lf 57727112241161) (lf 57727112241161)) (node (lf 101553901283135817486237712) (lf 7248535632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549861) (lf 1098969576329019430) (lf 16980549861) (lf 16980549861))) (node (node (lf 81000833945388945089052676) (lf 123158725419080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852171285) (lf 122604673818632) (lf 7852171285) (lf 7852171285)) (node (lf 8191345281055680184474) (lf 891787497708126216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007679) (lf 9003001997752602951730) (lf 1007679) (lf 1007679))) (node (node (lf 10268876947) (lf 1080947480969150488) (lf 10268876947) (lf 10268876947)) (node (lf 1663171) (lf 1004418175557320724) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 8560090967907697573900) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 1044943972181082182) (lf 3162407) (lf 3162407))) (node (node (lf 10477894764999764770828) (lf 819754091852234792) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314784459) (lf 6375997496) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194661) (lf 801722102096216084) (lf 7584194661) (lf 7584194661)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 1116999920173121560) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1117015865104990262) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 127558314950744) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 93463857627178) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 1117010368419266646) (lf 5301723147) (lf 5301723147)) (node (lf 100617260679318) (lf 1004418174752014344) (lf 100617260679318) (lf 100617260679318)) (node (lf 16980353243) (lf 909801897425715208) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 111056043720760) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 7379517368183718068248) (lf 5838921751) (lf 5838921751)) (node (lf 113812943986823) (lf 1004411579695415334) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 76971720081420) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 127550597431376) (lf 3391797) (lf 3391797))) (node (node (lf 270359) (lf 918836583665713192) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 115455096930372) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 81369229721620) (lf 16040911055) (lf 16040911055)) (lf 3195235))) (node (node (node (lf 110511187370119) (lf 109964249595944) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 8855401035659521736776) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 134155384815724) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122600) (lf 93465736839210) (lf 16712122600) (lf 16712122600))) (node (node (lf 10035389081661512728588) (lf 900799095143464976) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11511308765289750364184) (lf 122604942196748) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778331) (lf 7305577262904345001996) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 127550597431352) (lf 3457297) (lf 3457297))) (node (node (lf 48929945329673) (lf 9150503878454858579992) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874311) (lf 1004411579963850794) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 9002920912068589207564) (lf 66527500509225) (lf 66527500509225)) (lf 3350935)) (node (node (lf 122056126677134) (lf 123159932780584) (lf 122056126677134) (lf 122056126677134)) (node (lf 59929625468941) (lf 1004418178912763974) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 765703200681836582) (lf 7852679219) (lf 7852679219)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p32566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c20e44238a16108a118c207046108b6103822c8467081c119425d841209727bec0a71ef90a8e10582a2854f082c153446186821182115c20704550dbe19e836e89231424248448f8a12123a246c50909190aae10582aa854b082c15242a984160aa212fc20904bd0dc619e837086db0cf41b64369867a0da21b5c33d06d50f4619f83d087a70cfc1e944898a121222245c5090915131628384c48983141c26044bf8a0e12fa261c5070985143e282850ea0870cf48335035841240d229cc53920853e9e2848fa69f77082c7dd5087808640f40ab50858aa6191238cc8150e31420e2e18cc88e5b1cb40f85081807a0d2283fd00b069141f6088904ca0f7154c2ce90798a5619123a4c8150e911d9e40a8766a0ef016c0ff5075a0de188a839c62320e30d24837c78b101141b6087904c8e8f1d3c3a3506b8e222022834c5710ad219ea833c0630ae60dc2832c0ef01d600b21a4c3350691418e2968021045d418632a905f82ca0b8a286c4e90a1941760d081c28e531e04394505b8ad2168282cc5d50ba614ea82bc16505bd204e40a8812a0ab15a42ce505380ae010c044505184e609626bfc3e307fa35fa827c6c70d69413619a803d026a402c1a4504b868211c2824c5090cb60d842475047867e16dc29d5045808a024a821c52d004208c2820c0190042022281fd039207540f600e8088a077015c11850398ae215b43695037840e15a4116427181b609c281ac5b7015e0972819c6d50c3a1aa2818c5430b0d40be2f085dd0a7540b623c849ea05740ac79683871e1140ae1c9837b1e8140a624c8a7ca04f125c24a8a84a047408c0c3817f19f5408e6a7817d1a0935ee6bd90231ac20f8c6cc50239af6408c1f08d64a04b0e4c2a18348a0470f9c6bdcd7d1af60fe46ac5021994e36b40bf8e52a03f1b1c33f501d8dae1aa280dc167091940661f483e51e65405e01c834aa02b07cc0cb434b8a920d2a3c5c7d90f15404e0f9819a8e231f6438850118bee1b4a807c20b02c6047c118852b054d403617d8622a0171e34389c77f0e254026294852b0d393d262b98f48a00f1b5c34285c109921aac2f890059042208c3fb50038b9e170c2f85001866a0fbc2a483468e1b0a543ab870c9fff1a2c3694ffd867a142c28483709b9f061c0bf8dce8eaf206c3ab4ffb8b86171454c4ff981d2042a7fbc241046e384a7fac54f0a963ce27f9cff31e4a15347b14ff38a8e15247934ff1824e118216ac32f05a901ce01a834700e61bae37587849fdf00d41a34f559e3e0fe47aa4fed9e3e0ff46c14feb814a0f3a3a7c82f0e9d1c8641187209fd3059c0cd468b8d1a1a2c29d40d78b5e1792069c0d30026035a117c207045d3e0e05283d09e93081c7c14f0f9aea3c947f08f0e9aeb35d41f283e31b1135d67a483fd1ae93f9e2a986350b393f960f380fe9fc7068c2554fe187d60f8c6ad44218a1603cc2104fdf814a0f4a7eec69308b21302790cf211e4a0fec6c44f2187f20ffc6ad4d859b0a3d741fe8f209fb7011408c802c9fb305940cd4fd78d1206941844fd58d323f162e986d29f7f1414275850c9f77185409382a69f6f0adc08781369f6715141094fb18abe01441ab4faf80ea3e4639b86eb903a1baa371cef70dc63ec41338d4f0a4e14942908bc504c63ebc7c88fc51ca6386412d8313046e09d466180411f7e04240ff8f8501111b8e7668ef71f6e1cec371878b1d9a0cd401f8fb29f633ec477a8ecd007e154c77c8ef70a7a149c290821304c63ebc7dd4f918a4e14841318faf1f22394a7e9c40f1dcd3f46222846a9f9f1b743c14fcd9a9e0fc47734343866a0d0a7e2c5270a42098c7e24fcb84ce353a7e4c041021203427e3c33506953f1612e8e529f8703340e581fe9f8304240494fbf80aa014c18981fe9f7b1e1c3f8c80d0fe13eee15a8fbb1ca53ee61318e529f633bdc7dc8fb11d9a00fc77b853d0a4e14942908bc504ce098c6a78e5304b609741398275061a3864749823904260ab41598dd7008a074c7c780cd1f0a04240cd4fbb84ba0c347494fb98e761b8c3c58ecd007e0cd429e834b1f6f0fbc7734fb58cbe05c41714fb38a7a0d2a3ccc79910361e0a7d8cef71f5f098c1338e530146353a7d6c19303fd3eae2a6803d06953ea608881369f4f197c0b8848c9f4b0cec2fe811108a13e8e09b8fa18e721c3e3f9870e9f3f19dc369418f82ba19240c786751f3b1c6c3ed88189f370cbc0ad864b05ae3e6633a8763105e203a049c0a30199024604980110121144628285109f2f0cfc2db80af07a13e560028f8a9f27028c7c8c27304b53e3e0ab81198232045c0ff44218bc610827c6c50b0bc610927bdc20b058e3dea7c5c5ff05291d1628584208dcf1b9c3a2478f90361e6236ec6dd0f1d1d2e40d874a8fd31e443cd47b782ce07fa3b8c6e70ee11b8637087b68dbf1b7c3f447918dbe1e423a0c81d0e810bf616782fc8e7f206c39f4007800e001422746ff8ffa1bfa7c4c16b02de00b27c3c16d02d200b27c2c16302c200b27c1c06304613e0628383b9084107b60f681e70d0e0c2c3558773105e207a7bfc0b701f53df6103827f04ad3dee08d860b054d3de67bc8ee307fa3b227bcc3eb07ca3b4a7bbc37907260e3c66d4f758cde061c4bf4f73885a2a2a7b8c435084e24427b7c433085229ea7b6c05b00be07fa1a2c3350689) (ReplayFast.packedGroup 6 0x3f6e05182091fb5451e32582f30ce14516664817f1bb5450e179815b0c960b5a7fdcffb1572171c54a5141a2823bfc3368f6aa28319a43378f02a05340a44c689750926261a814d02720522ab22f9c57b0be53d3e0b884909e2b192433941259af6206c78a83fd1e9d0486092812103fd3d367a68d9507ca3cba89fc453091144f60a1802ca27724642158aa2a27306b41df84c2834f13d485d81a7005944de1598daca1d7096c2ed90eaa26b2adc48c8431154544462f180f308454236076908ca1fb057c88850d3a1fa07122d2c73321a5168e2d1851f0b493f9610187010e4e3f92899c13f029a00b2385c70b01fd44c602080cca25f114c246512d88b611b2895c5b504b944a609682010385449e34286aaa24b43f40e15123935e133c54b51218086022a88fc16905bd447616f86590551069e0d3814103b53f5e1498fd6a237046c151511982e2123a88bc167091d07b612581eca22b114c36384c0a2270d0419f84be9eff13d40f9816302c2423c85d8f7ea223193416a510f878206d4261510d803a055a885c717037d442636b82030b8602dc7e247a78e121e9a883c1b103fd441639381c2a207130c880c1f50e8943fe41581c4a1fb1c9c3bd50ad83421a1c85681c4a1f742bc0e150f9808a033287bc4531f4d1bde37b878ca1eb1aec35550f38dbe1e12878c07d005943be0218fe300591bfe37f80faa1db3f8c04450eb8b6e1d12874c56f06dd439e2228470a1cb1dfc0d1868503e211f42544a458a222912871cf49074943860a490df82ca066286ec35b073d436e6728239193d4366279840aa1af42e41a450d5834e06a401642d983fe0b64142470b8dfe1c2a869c7f50be1434632b86d2a19f174420a50cd8c1e1b4a865c5d104dd43262c390c78dbe1cda862c0db0b9e3f12861c1a10d0e0c2a3dbc5090f6d43060a2813b005942fe125830aa17b05240ce50bb819605440ed50b98e7a1e32255c689075612aa85bcf8705c942d634d84c4a167114c26250b1808a033a2e0c5c10dae133c0d1868507561aac84984aaa15f1c8439650ad8d5620ae394882a9a4f099c6934d2b9a56099c73f5017838a405c07f50ab8c5e1ad2854c4f50815429e0b282e4a14b15a485050a38772100a850c057045d3f967f281c4a13f15a4117509d8b9a105284dc57306dd4266277850ea12f07d40855095898e143a849c77f105142460438ff8a11f05240ed508d877a02c2416c3b908411ade343882d0b9e092c0f3c7f50e9e1dcc0f3826e83db1a1c35581ed103e1d3c13745f589ce143a2f7c5f50d6e17ba845c6ab0d7617c2844c4f10a1d419e210828ea0a306840e2503f814a035238bc7210e2d079e0f3830aa04b3f8c04645f38b9a17ca381c5692075040608087030be540660e28103202f1bfc392500f8dc21e22802c6850951400e80286aa9fdf07e40cd4fe380a601540ff4fe183e21f727e2c0ff0be21c0e38188009f87175c2114fb7808203347cdc01b01113e4e2a690729eff03140164f218bae17e26c2c35b091d20d60938615055120ce0228f8e906301147e1482f840e40fa039c33500e5063e24b818e905b1b5c801482385e63e6a410cf211b0920761018f7e8a1b1414286481b87d6406240ac3fd202d203601a90248d1b1a347e24807840e4142138c33104e11ff60b2900e86970cd41a547fb866a3fba3f9c4ff1fc51f6e1ee8fe08fb300f47db47cd84123e4a137c33104dd0d4619b835086af0cdc1ab42d7865e0b5a1dac33907690b4e19782d285a30cbc1684307865a0c1a136c33104d90d1e19a83468f0300f41a2444f8676113a1a9c33706a50d5619b835486b30cdc1ac444b8676112a226c33b0899129e27f84a6895713fc25544158a061052384c7810e111bd63c086f48efb1e043be476d8f021db238ec7810e391c0e3c0870283e31f6c0f841158fb6045204ec7db01391c9e3ed87268f4b1f6c3d2477f8fb61f32380c7db0e011c6e3ed871a801f1dfc007473d8efe1cf237bc77f0ded1bbe3bf86ee8ebb1dfc3ae47d58fb21f523f2c7fd0ff51e8e3fe87a28eab1ff43aa474d8ffa1d32398c8150e611c1640a87048ec320543b046e590461b923f1c82310411f1e41187c68eeb208c3ba475f90461d7a399c82f0e651c1e41787068de720bc37947c5905e1f123b9c82f0ee51d8e41787628fc31fcc40347d38fe61f4a3e0c7f30f811dbe3f9876e8fa320343e847ad901a1eb23cec80d0f391efe40e87be8f5720743d5472b90361caa36dc81b0db51ec640d87b08d8b20d436247df90621b123eec8330d891cce41686c48ac31f942b047318fc21582397c7e30ac114763ef851c8e571f7428e41f18e6207c2385c72f03e11c2639981f08e0f1cac0f841158e120452382c70702291bd638581148de71c1408a409d8dea0272378c6f301391b96378809c801f1b9400746db8db6003a182c32d06090c26196830886170cb418544a989fe12a2240c50109013dce2198f7287670ce41d943b786720eda1d8c3390761114619d8450a077081c81d501b8a12406a823c209208d3fae19f8fea9fe318547f84fdf867e3f7a7d5c3351f553f5e1968fd69f070cfc7c14fb1866e3ec27eec5071fb91096285842484af082412b425b8412096a12cc20904b112f628384bc87ab0cfc1ea43cf867e0f3a1e6c33f0799107e285841e883b)) (q (ReplayFast.packedGroup 6 0x28ee5f6803d24b61e3438985090a0e0d047f88463175e495463d4449a4b230f2223d24b184a31dc2d48bed07c6496c3c1878f076e152419c855d243e1b3c0a7846508d2313c62f867918f6112422384791476302c01a872b15d6155c7fec0591ff9496e63b8bed0a92492c61283e324b9496663b8bed0a92492c61283e3243e1124223925915d6496c3c1925d8686204c62f525b98ee2fb42a4924b184a0f8c2d483390f1e0ed42078c0b00b23ff42ab872aa4b331dc5f68549249630941f185a9067214242858035071a1fec3c1878f076a103c605904316da012c36d481390260ddc6055257a47e11aa92ac10f056e04d2927c3e51f8d28ee285921f08f2302c3d885fd2496309419c84510db601247fe85570e562f2c1d6866d057628ea925c5090a0e142c9268b93249e313c9258b4b023a118429883d5014a2c6c1328c76a4a714c4230524b98ee494c58d924d249547b68f6878ca4a71424283833f249e313c7f88baf021e142c7f58c7707ae2fb42a4803d1f8e49463c68713056604d2927d21f0a0e142c9228b1b014a0f5429492358a12142c62f91eb24694936283850b249302bc2db83d4a48b099c63b50338c160aa22aec55d18bd209600d80cc8abb157463d86cf0cf214144c686cb8cda2f2a2aecbed24921b2c1eb9245098e487c56185050a1213f4283850b0c3211a42318b4b189e00f4088847908f6302c8218b6d10261e043c1878d0f121cfc38987c1026a260c4c484a10d0a1572409c5090a160dcc1c8836b00b22baa2aec6d52066209440f88130e6619c42e8855d05ee0bb410f524b84ca2e4a922d245249330f436885050bf249244bd842913154926282850b1305491e06f80e10db54916365850509e6263a921c7e30d4d49063518c76a47b054c91e523f8a12141c908523b8046007408d8ffd175e14a48ce83d5094a309291bc3fb1f8d458611b9160a0d7043c2ff854f007604d483586248d9748dc36586b50d9e48dc33d8c7b0a0a48ec4c789590c3a263291dcc6b0a0a141c192923ca46f31ac2828507246e48e491d8641247b24944c484cd131d48ee91b8325247314144ac52379796487c0fd85090d9e142c15c82af16962ebc7bd8c5f08ce0b948218c4f246b11e46055233a44a3092865c0e3219548c6365922f8c821ad2916d00b026148ae24e92218f7e1e1290fd21f244148a61ec8c3ca44f075406952258a0e142c7f58b1b07fa31da8a8c68922a23f5a910d221187a1414284850b153a2aac216843114fa244c04383a6a44714142848507155148862828509130d487e36885f8a43b124c4fd521b873e023a90cc11d08c1485e24b8a3c95fb1424283810d0222043c5878afd0c2a118290ac713026d484e5878afd24230d047f8520f857e084a57bcb0520862bda906c05906d53e562a6880310121d5c3c58f95069118063008687052d426e031909aa41743cc2c25209871e150c337823d0b0d46c68d88918a40f014411051db84e608ba1f4c09707d2476a658c261196148162b3836ca4070c3481a52018d9a17e28ffc44f00160d5a8fec669093547ee3348580a3f314a411751f78b6e0f4a8fac30d055147be04b85a923dd47ce2ac8387009a0d528f8c3990bd616128f7c3eb076947b638981349e9f197c7a751eb86d20dc402c83a6991300dc0198c88a3d3403c7e351e7838a19d44098722a33b044c3018450813310048ce404f8132013c00751e58f163eaa8f1c015004603428f0c01b01a1477e00a8023019d4776807844ea3b712941db51d987321564026858500ea10c41aa51d78ab217ac1bf8584a3ab15642c247e98fd20ed28e9c21321720d1a8e8c1d301a9473e15d8212a39b00d41a486eb00e9472e36e8783069147263778076a34f09648d382569e2b057478a8f9d9f3a062a8e3c10f026947160268076a38700ec0be82411f2147062988644a18f431c2c151bf807e435e86b821284bf16dc057825ea37b431c2c251b9a3722a3a8ddc5ad076946e654b849712f546de08885fd089d46b62a082b7235946d63708794a19315148648fb2a367153c15a8212a363125c48951af8a06038c0f8518d821e0acc8c651ad8bfe465a8d5cf7114f610ac48651a980760ae40be918ca34f14a400d8232a34b006c06751a3848246860c38076a33f15641a8519d895a3f7a8cdc05906dd466604d85ad076d465e3348622a32b049c30a82aa8eb717fc0879195052a1d6c3ab8711100640368068134a32b0bbc1789193826a41ac311519187220d228c7c0a304ad463609a8fa11f65462e01d81351f42084a8c4c03f229d461e2b3836ea30b180c089844ea307060409a5181a2fa084a8bfc7e10c4545f631187e10e7145ee2ff8622a2f3053c0cc517780ae08aa240c497090145d619686870e6545ce5418a7b08622432866c613219945c634386aaa2df375415f8eeea2db18bc31f902ea2d707cc26250cf81c6433a8b4c167032d459e054809f080d45961c79030a2c700cc120854f05763e4603b8f9104254586025803500ee1bac1a2515f836e1a6c260515d8c6a19f28adc0e501ce00b28acc08100f600b28abc1a10d0e0c220afc64d02be0b5a8aac24b218512060ae86490901454e3b38776a2a31dd43ef49439286170c49f514f8aa20d22869c1a121a6430a8a6c1210059452e7c3802d05360b8a8a4c7e50e49) (ReplayFast.packedGroup 6 0x1564914824317da144c1f490d7807e0e3c86b52379742410c5ab52358a12142c5b2904317fd48ce284850b15aa410c56552298a12142c5dd904316b12bde284850b15ed4896051825aa43f1424285920ca4330424044521783f61b3c1728f7a9f23012c7c84baf8a0a14245a7d21712b111465a7809708a22eba8ffc5070a1602941ea445188a22cc25d7c09716622ebc59b924d04c62c9a5d7c545175e00fc1f183470f0a1b7c59d85eb0b0a090c596516587060de45f25143854e0c6287dc55b0ab22fb2861d0f3206140f61c7916521e60d1a7e8c5fd0c450ce619c924d172d2b0e284850b0ab61564561445188a20de45994b9784ce09845cb4c7b8236055a365c40f0d9531de879834898d70e4c3fd4c3d8a8631aa605c40f08f2260219cc3391816099c01b8469012e2fc42a28261187a1e3439e8c77179e025c3678c7f0cf619ac15d8a4498ef07ec36782ad1f66090c11c824516f22d6456782c300ae09cc171822a98d70d1c62fc38f071630d2627c5ad0e5530f69278fc707e2305a605cc0b1661309620384fa98172d3c59b809707ca02cc36885050bf22cec20385eb15291146284850b06e60e4c1b5805915910ce6228833908e92ebe284850b0ab6156459290431665187e30f8baf18cd1e9e3348c1c882b1e9c20a4a3b8a36145c8ff451d8016113a1f4c5090a16156c2ac83ad96ba410c5ea43399476114404b85090d9e142c33c83e917b22fd45f28669184a2d7460584a506722f841b9838316962f5429583688673156c3348541067212945f08b4b075a17ec28e86df0b0f08e42c34c2597ea2f94334854106721424283850b20862f542ac8c0b094a2f841a08ff116962e7c1d685fb0e56200c15a8622981714142838ab29797141454243e98d9e114433c8a3b012e2f2c1f4861f8cd619a45e243e98c3e0fa25f6c5090a162d9c8218c029797025c5e5855b0ab22a4a5e5c09718ce1b3c33c83e9175f19bc5e84b9380ae023a30fc5430a32156c2ac8a930072142428592370f121f8430f86a315872dc48218c0e952714242858b752086304a1f4c3fb0072150c19a80b30a0e2b0c61692370f061e3c1f4872b075a101454943ad8a0a142c1d68aa296971424283921887d31424283851b0bf60fa490c8c56958700e42a192370f121f84561846a9637046c1544ac38a86142428383411fe2047423085fb0c3e188c35182b5176528ee22880970a12141c639854114762fa45618c4b06823fc45d68c5b0bfe0e3c3348aeb856a41ca561c4511fa128ee01c8be888a31144409c267169d1576252919c858f182c08d82c7055111462338267016610242828507185231bc6298bf107ca12945484097812e491458d43af8c1647d210cc0152079025e62f8451012e0864635846915850866228809702ea141c28583af10261e0c3d882190aba2bac2338045189e11e451d8c0b2476055a575c09715872d2c0c08bca8abb0ebc409878d0e26131c5f685090a0e06ec0e98b4b08da00f41a08ff1175e043c159813684330ebc40987830f62025c0ba8219008a157451d81d302ad28ee16484508abb11442338c4f021a046c2ae481397da204c1a1854918ed0ebe5f683d707c248ca10cc507098e11b428484510c1211840118b4b06823fc45d7810f17da00f4409833503f61414367850b153a29f4554839f208647ac5b682e70a52295c1ea8c25075e1b6c10c89fa8f9310047f546cb80a2157c1aa455d975e180c227445197da11441eb922524523092228cbed007e157422284510c0304ac238445198f611443658c5e88a32d2c63d855d0bfa11442a68fc70f121f843c187b1066a025c561850509fa1b3c285861f0c4649046358c7703ae19e4300810d089e057455189af248e08040d190fa8c030ab404b817502ae01141338b1a8abb114463d854d1f8e1e243f087830eae1e3404b8ac30a1213f42838c4f06823fc45d785ff009e2d2c2328c5f18d61574920861e8abb31ac63d85ff012e125c15a85050a12189451e84cd02a626a2027c5ff0e26153419a82b70fb2043c31286230402068c3008297052a1334254815b0f921f3c3b3877d0e12450c02790c288a3025c28286cf0a0e317c33c8ab3089314142848507092e2aa2223c2fb031d025e9258c2518ee16a45f683e3012e31ac2238c4f094a1ed42248c7b0bfa11440068005076e1e641a54449888e313c04b8c6b249630942528bed18ee1ed48ce8baf08922d2c163855c8f6b0f8c2d487b50dc21e743c483b700060d2a2aec44916962fb404b8c6b088e313c9258c25094a31dc1f185a9007e0d2c3c1878f0f620edc8ce809b175e2e4c305811b23e911265f68447189e492c6128c7707c600f4088834b0f1a1c4c09a82b91795111e63b924b184a2fb41f185090a0e0d047f88baf088e2d2c01e810f24a20d2a223c5090a0e0d047f88baf012e31ac63b8bed0a92492c61283e30aba04fc233846118f6317c2fd86a310260d0c3c487e1056a189204bc097189e119451d8b4a812f492c612925b0f0631dc5f685490b520ce490f8097169611a463d85fd0e56155c91a4097888e0034001925b0f1a1c4c09881bb0256492c612809b1726025c58d855d243e07ec284850b18be065c23c8041181601641b580870125111e92d87830f1e31dc9258c2517da0f8c2d483b7088e2d2c51d8449189d))) (q (q (ReplayFast.packedGroup 6 0x322601f8c88a273139489c4815866a2052406c33510192db60748fc2826304c45b64c6b8a8631aa93fc54d232149f625683d2a4f70ef493cc0ed083d446632f9118a4ef158c2b286d2a3b715a48ed527389c249ca93ac64b05a949ce2299270a2e749ac8b95271835a1302937c06106d549b6936838d07023c22936ccdb06ea3342935d26b085e10e4550526b922210b448b52698b5e0f52932c56b06d93dc602e81fe99cb3dc4487842f1515337666e89170866243a66ec439086a2a52073c0e703fd334e9348cd324ca0e1c6724cd3a4d23374667837f19a549a6935926524d23392935ccdd199949a693283991e0d33966728f22a4cb0e349325267a4ce0acc15f8eb2a4cf37b415a8dc2a4cb0e4c1bd8f3e99cb0e641c08f0a99bb3374672837919b133761c5837519b941de81c823102c641da931c1f710b34334154485790ae216429d42c185260b02930c5db0a75497e3648744a4bb170c36b85f0a4b702b425a83d2a4b3028c12e52558d921ad2883c507220d486e31e8680a3bb30b49268b98a1030de484051d9962e45961338c6e95ef11e4301811323b92b2e3d8844e94ff11e48c249fd82520d342bb89fd159611442338ac30d9e15dc33f854322ca29fc6318bc5007e090c61a8af7200129fe2828a7f0cde2a1253fc6d10aee17e42848bc3179e2f0423c85eb14fd2b2e0949165069a15dc565839f025607ec282819912e946a6088810f1751409e08790268d7f12a435f8706a1f714242838b638c121182565c13116c604a41a685090a0e15dc0ba8acb0c12118400a805724352b2e4fe812922ca150c01e83490f0a1b7c56590fb07d216042c282fb178943ee5658c350bd6318a565c17516c627f4094916502620d34282857721f646a423c8c4b17962c3c1cf8c3107e22b2c53984f5134546a60949165069a14142848577073e29f287dc12b1fe3131c2364b6393fa04a48b28543007a0d243c6873d02562d8c87d84c708da142428383411fe2465c5718bab056649128cbc18102fe2b3a87dcb6321f6118c62d817f15cd43ee5b18129069a15dc1d189fd22ca150c01e83490f0a1b7c3c686ef0f06141428490fb02fe46a456f50fb8dba00f42a1812915c609148ec8c3496c704ac0fd819702520d342bb83a322ca14144ba49fd825245941a681fb0a0a15dc5f289fd02562d8c56983a3032e05fc4ba4b6396c6099c5f84b638262015c5818b63232e43ea4fecbe5025215dc228846717c211e45f285090d9e15dc33f8bb90cde090c4fe523b8c1619127d1c03b1f46084a91bc1d3208948d61318afaa42f09cc18690a10a5209628ebc2b9042546b60ba8bcb80822f2a7fec72b0b4e47fa5e5c05724312bde3c286df23ad04c60988b6694771a7c27d413196ba465c094838307d21b3c2bb8543007e04c42288a3b16ca119c33c8af7179528ee19b847906921e0c36e87b114761cac2fe860316ea485c5ab4131807e150c8cb81290706141428483490f121f840988b691ffa2d948d4c47914f93ff6284850706823fc42318ffc826304a41c191970a0a142453e84c7007e04a41c1854306921e34389812b232e1414284850708f22d941a08ff116ae11d4087860908c2005400e81311596409e159904c9597409c096863d145d04c6087813102ea05fc0478acaa32f04a41a68ac2a303008c00a80cca0e700041a44ffd96ae46b45ba4b6380822c0a57bcb750cd22d9a19dc42913f104a60949233048a151428485070aee2bdc228833b246a0d047f88467246e2a4c5f683ad056a435a19dc33b075a04a491982450a8a0fa4284850b101a1e1436f8b632086303c8f88bfa96c704a491982450a8a0fa45b891f116c50eb6284850b07592bde5f6812924660e6c91482450a8a0ae48d4800b23852bae8de8212825304a45af8aeb15ee3ff429487cd24952bae0948267181d04a6285850920862d742bb907308a2487c1b98543007a0d243c6871300b22bac7fe852d0a56141c0948ff108c6118491b8b69002a04341598135026e05d40de923a825341cc2858509208601647fe852f0a5a14a40948af704ce2dc2094c12916aa098c5b84129808207ec0fb80a3005a09741868128a0e7142c28490430aee04ac19c8af716e2098c5aa8c4f814604245fbc1d321f12bae7fe852f0a5a14a41f485090a1615dc549854123022fdc8218059243e2fb45ae83730cd241cc0958c4f246e00fc575507395264604284850708a211c401e8ff120e60adc91b4c4f866a0ce42288af70086046c8ff803f005a2d841a480a30f06313c5aa51818a12141c2fe85ff246a3fc491b4bf796be2a4c2a08ffd0a5614a41f48577232e460419c845115ee2d2c8ff923517ee0cec39585ad0f9a2dfa8c0ca930a8200ec15f92290cd6090c8c0524b96fe098c6075197900615048cb82bb2451460e08891829ffb3ff45af924b2141465e8cb8beca4972b0c5af805704e62dfc1308af7248f010487dc10901192b0e2bb839e87d3156c2ac924b0aee155c2ad855921f648cc7fe83e908a248a49238a93058e0c34561826316fd0fa62ad855907d20ae4914525188c211c2925d23724520abc1f450fba1f601942ac855b03f6141436785772452066c33f81870cde263291bc5090a1648da923c2bb07d149161228212a48300ec09a523b8112042457b47f18f0e1fc42e443e98ab6) (ReplayFast.packedGroup 6 0x99c6424e7f9cfe09846ca53b988522a8a9dbcee719860e6477a53b58c961da610b8768a377026c8dd4e1d848208dc7104ca38a8a3daa64ece1d193a090c11a8ca2993b32746634e1d8482091411b8e1ca76715142a585511e694ec62b6822ea75f15b413d822e993b08e464e53ad847243229d5c0351f254ea62fe8f92a74f387c1318dfc9f5f08dc7d753a58bfa18929d1c79907694e6e11b939aa743330c11b8e189edf3dbc539521d918e10cc47450dba43a280a64fd0db0482327a86dce17046e3302741ce8321b5327e11a8c9ea73f3b2c66083931dd54e0649e849914054bfe2bf857d15353a0e12282371c5932be7418ca9195e0e2c6554e83a5fe0e649c04c8584c63212658c2611d05323e6588c8e9f5f012c7d74d2b84c634aa9cdc04b27354e767b28f59073233b29cdc54b1f5f00cc7d7821281af105c06b53999f0a066a03cc7fb006a01e29cbc03d1f254e562a58212a727098c653539184c6392a9c7cd5307be3b8a9c6c2671dfd4e2e982838b06fe3b1a9c4c7790eaa432a9c3c017004a03527b7cf6f15054e162bc8f56a707103c45e44ab915a234443988c91162239432584cb095529260d181a1149109b6125826ca7030e34732476985ae1da4136537f8c6e19f29bec0c3018e3e1a9bdc1f902154de619e83a0a6ef049c238482b8d0e0684355c82b0d554d7e55b8aa3085a2a123bec1b126bd1b160f981f901623e12184c32d0c960bb414986c50eda1df40f2d27503ca0c226bdc4df0d69206e6bd812510360ffc1fd8f18a6eb02e485647df85261f7c3ba9156a6e7014411147698eaa1da29b8c42b15413d6e7738f5b0cd63d5a1acc05106b14dbe26e9250a64f1b3499392609e8b3c7c7ac83e31e894db608e846aa6d720d4163846ca34b00448d250ab8d9242aa984c6c90d9a4c229b4c37923a94d9e1499124a57325d4216898285cf1b4436682e703fe4ae4368811f25dd4d9624c88bea247448c55d42d182b60b429b1cab71316125c55553618ad60dc29afc45b09894d7630582a6a6b703a420f5359856a372a936c45709193cf69368ce11e3e0dec79e535799c23c7c1c98f56a6ab15ac1b45319a63e4c6230ac60b0c294d4e8998196a6a323bc46d8493118149563b983048c7f18fc92a534f8a9201d29a6c0a1013e07fa9a5c123061e0a8a9a4c5b104b54d1e14990fca68b02ac0ff534385763da29a0c46d08ea1824322533f868211aa30ac61508e14b261a092c8a67b0e4c646533b89ba12f27cec5b104b119d67ce8674a67301540b9532589c24c9299bc6cd02e24cdc7a7833d205e081c10582e6a66f17742f086cd06821854817820705cd4cd68f5839e8f8f158c2cf468986e20e82255c50309561a243e3533385c60b840b6822ea6631154246532f808a055a996c20704160b823e3c7c70fbd4cae2b1859ca24b455c0d09124a653158c2cd532786b64c4a930c5df24c14c9622c9270a6473bdc76683fd1a9d4c860a78a44a63f0d0419e84888c2b082c1a086150a754c7614e905ea637185423853199f12123a98bc2910c2d4c5622a901aa6271154244531188aa3e9a987c0f503fd4c36053825aa6173d5c78f83791e794c2626281f309214c1e34281a30d5220ae41581c28e5b1dd439653059dd63b5c1bc8eca8e2f1c5c0c446739f3a19ca981c30d04b1454627f9150943328542158a18a603008c00e80f4a5ff39cc1c98e5ea5fb1b3433c5151865e454297dc20512014be618d82ab05954bde096818aa5eb0c7c19382a8a5e72a0c24c8ab6a217056c93a502b825a0804885818a9eef40ac7bb52f1807e3f1a321c6430aa94bbe09181fe9ef33de4976cd531a8a0f8c6a452eb898e100a1acc55f06b1113e088844ea5d305c417252e785760abc75952e5807e084a971c01d0115481e2af92069f333e640af41df82464ae20eec1a321fe449a0e4d2bb0985071e18682ca8323071c0ee81c8831b06440ef818c9a830ad46a05031a0624b868798342a5bf00041a352dd898e102a96dc05f046147d616291f4a5b3028495652d783b2100a96ac40301a14b4e92c831d01254b4641a82e6a59f015424852cd938224cc0968996a5970c7489852c988ae00b2963c5c30b8a29e2962c1b706314b0e031822e80f31bac03c52c18b8617144fb52bf809601d252cc15d02b6296295ec1d901993dde6758f7719a14aee0db81ad06554ae618782a8a56f171405e83ab1af94ad626e845308d54ace2318488a563004c00d808e9fc3192c0ad8fe0904b004441252af9e920e82956c1cf01994aae1f187faa53f011494f529580264a521abc7830dba0d5a954c31304b94a9e08d82a6a54b076406952a389e613dc06952a18cd63da294fc1d302ae008c06651cd8096473294ec12108c101d601a8074a5370e7402c920480eb01d494cc6eb0ff53e0e2008f8285030a042f252978146034294ac01b01154a4e79c8f5107ca367a948c11f054d4a3e02080d0941327cc2e38a08a51b01641b6528ba06a101a944c5ff021e0a5a905d20b068d4a1e00d825aa07b150c81e475b857a1d6a78ac4971e29493e01e924ea1af150c86b51f18a7e47c28c6c03b2319470e15c91c2a4c7048c93152458a8a4912942c1092261475e01d91d6a50700e492750818a864202904c55b241146be19891ae8957069425550bb89ea42ea940c5510685)) (q (ReplayFast.packedGroup 6 0x127463e8c5908ca311a112c0b507de1e3c5a894390a4230aca0886f904ce098c1128b0717622e0237cc26704c62c345d88b88844b00fc940878d0f121f4c3f087130e7e0194290853d0d8613fc0f481e303de099c07d86fd0df21bec3a487670e9e1c84131826f103a170c57c91d3287a41c42688625038a14642ff81370266442c00582fb044a091aa1ecaf3176301049694af985760afc595481d89fe2be404c85c309a22e3a05ad43900ca14f4361850309fe078c0f786b9007e403ca1b8c2b250250443c1878d0f1e1c4c36e8c51287650f45a685ed0ffe1c0407d881d016a09843ec83b3172a2ec49018c26a87b149c292850309fe13f4021811d005a02541d98c27015a02a47d68088a877140c280804900b20d4c606543787da0fc41ec9436a87303dc29e943107e20fb41f783d9007e50dc807c349201e4532a1bc521286b31b458e8c2701323142a18c503087a1e1e3c3834296232c44a18943387160e2462e5431962250b65f5839517c53f7e7ef8419096a07fa8a6c5fd09fe14042254b11962245345e9837d17c550a602b91da98fb13fc63e519f814a00b28a6cb1106e62fbc5f1839715a20164133914d1602005408493e8a29b149c29282671602098c0208b7b1837028c0164b118a7a0e341c4837517e631845708c01253600fc63c8c471f8e01643c1878f16a2306c20c85270a4a13f41338b11008202948a64c7989fe14042fe8c79069531f635184d098f3403c2254bf387de3182577caef18fa2fca632c7b10f792dce04f80a50e892bbe5778bf296a3140c27f85a907612c862818501233d2bbea148b7316a2140c280943118ca1e043c187890f0a1b743e087ab093a126c21d843d02ea05fc63c8aef285a03dc36186c10d7215dc3388089102e01043f28b2104ce17b2a18cb7316a250a463285010f020604915542f8f821272a13c24323ad31e6a138c78a85700f41a2900f284950a6a148bf2a84b13fc280811108992dce5b98bf2a84704740164c718ace466c02c85a1011e3156329901a982301341a94b738a0614042a88c7115de508c5b98c11009a0d4c36e878318fa1fea615c50328552dce63e8c7115de50945b98063067a081ca11850309fe4a043c187850f1e1ec43d5843d01f22c840228c55005a025405283b31855315627f8501021a04742268c5498fb0fbc63e4c71a85250bc1f88c71164150be02185030a024a043c187890f0a1b743e087ab087a03dca178175093a3192a17c089285b140c280804900b20d4c608542ba5021e1c21e4c7187da0f646388c2b03aa40faa08c503282150a61c48c64a84f17ac63e5425809608dca1280f701f22c84a11942723a60ab4a14542787ae0fb4a1380d2a853154401a83470f1a1bbc03b8175253d509e0ea8c70a84b1544a1191cd846e4732a11c39718c950863018294a83f01ec0cd43b78b520edaa0ec431147146ae8d58a7284bf3e7412f8744a83719543694447840a01ac22351f7815e47da2b9c0630ae550662c9858d0a753db67b682329a7b0afc15a8dbe91f30ad469e45738ae60db2037c07100de23e2a0bc65b091d44ae18a912aa82b14a429085a0a8274334152460d8c2218343695411a5021e1c21d540f8ad208c2221c4430f0f1eb43c3540d8c0e1814369540b840602dc0e254098b3217e29a9c8db11b201940359353130d2f165e281fe84e3174410b8270a80f1944327853a8be3173421885f0a80b194c33c540383f2108aa00c5990cfd4ffe07985e31f4210829fec5910b2e1a2a9fdc35b22214fe674982b51df14fde329848ea7eb15bc36953f3828a04ec83281ff035243029f8c579138d4fbe10382849f4340d41424b6388ea2d8c236436b80ba0daa097c03b04263e8409753ed811a014c02c8422a7d70da41b7805d0e894fa602c808ca7cf080c05b81dca7cb16cc1e653e38d9217e29c5c58f0b2a1a2a968c17122323e9c96192d093fb164c2c6868a827327f404b41338272001409953058ace0e742cf519195622ae426689ac9db74c149c58ed106ea3b6a018c03123210a062d88280a663195c998510b85e6442a989c657262549fe01a927ea48b00cc922531d8cb24c72992c69326494c5632b9314a5d3197c97452c38ae64b0a89cc6972271439627f90e4882b140c20a52cf80b24b3a9f0d30527160e2476850dba1b627a29efc57b0afe2a0a9eec243046a38d29edc3f707ba35223edcf0f07bf0f7c1f787da9c2f3bac11c8e169df73bec9ecd3d907de0fdc6a253d99a960ff47654efb9dda3b4c1f88d529d930f747644e218472388270dce1b04723bea9dfc015003a023a81fc0411af9349e69393bf04c236226bec401207d1f6e3ed83f71ab1348e13382631a4532c66588d9c87bf35f41ef83f11e3135f66b283d91af94f5e11c8d869e7f3cfc78383831e453cfe1c783771e7d4f5602c9264a7a70ddc1c783891e7d4f4650189fb092e24f29e7c5630bc94f361ad91189ee7125c55144279ee6109c54a53cb88662802213cf73084e2a829e4c05727611f463e88786a3a7154401f91d2a78f014411250718a9a00f48388626a78b280419dc33b13e14f0e9db939fa73e0e241cb8cbca7834e044f44e7f9a5639fa9dfcd271ce90a062b682809a4f098c6934ca5a77e090411a8ca4a77f332411b8e1ea77b354c1308e58a77733ac11c8ca0990b) (q (ReplayFast.packedGroup 6 0x3a40768419122a10d454887a12176101c20189ab0166011402084c722d2502c4c4872500da1bfa3d0c4ff11c614049648aa88f3f1e7c27f850115521e742818a9f06ca0d9c3cd8a8111c60d0403387450f5e2a443d0853b0792115c01687bf07122fca3dfcbe317de0e5c1fb8ad100822c023d7c50309fe2a7c3cf87450a022aa43ce836511c60d0403383bb08aa14ea3d0c4ff0a021154554479f89fe140455488e30a062a7c1a080670f3d1e7627f879b1502238c2818a9f0a022aa41a080670f3a108c3cfc45524c11e7627f88e30a062a7c2808aa900ce07e40749417091e24543668657086a107429d83bb15211e6e27f88e30a062a7c2808aa90682019c22091192222296c50d9327084607e407894170f0e08cc54889ff042e2d6c1f78b6e8f0f505c6c286cd0cae10741dd853a8ed7107420f86cd03f212423aec41d26b6175c4898439155512fe25e84bf0d9244023a9c1b721691d2628088d90a062a7427f8aa911b61b242eb92611556116421984bd0e631374547472f98460f645f54705a612107237ec6930d2e14ea37cc5d70e891bd62298a908d832f9c1f78c6c8ceb1b040f181eb0d7219d2379cc0906ea2faa378c0e908451b962818501151e2a7453e8433086a2aac5b689128d871b3420b84908c370e3457445bba43a22fa1d9c5650cae14ea1d8c375071a303494d8aec84df09cc961411786fe0e5460040b595de02d408b826f0a022f8c5ef83950cd20ec424d426f95de02d42f585030b760e5413780b50b760e54577811707e62f9c23283b3165d16ee57780b517c6045e2a0838b022d000e28184ff00050ec6632914c822b1eb43c940b587622fbc5778541016a00fc80740b58a820454628854118da11945a6803d016a31822b0c7bf1009110628184ff0a022aa41ad8a9e876715041d987c30e7a509c5db43b187162fba137c43b0f5e1f041d94099814a3f22033c52115de140c588806704de0ec41eb8bef07ee0f745808bd701322f7c8a687b30f5615842e2844089ab090c8e743b184de019c5778b110a42140c5f783b109aa1ea421e80f70ac210045eb8b510f421d740ec826316f649648228303061a2cbc5ce8d3d2511158607b92a489ab14843c787b116a22f5c04c84d48763019c1d88b0089ab45345ef43b38a0247f21d8c067076109be033826f16020ec61338bee84df019c5778b1117de2f9c1f986a30a0613fc1378bd708062d443cf879b0fa61eac26a843d037603dc069426f814a019c5778be717de0fcc1378ad1021201045f38bef0d46149c29284ff09fa44c495681bb03a63f8c26a8b2f005a1f5c01d82bf021a4852137c06715de2f9c5f783f30a4200cc1318b7b206a1f341868b5b173a08dc15a93950e761f5463e422187e62fba04ec0a501a1019e5778b110a7a019c04e8221022b0fb41378114844314f4636811787de1e1c28183ef0bd610ea05ac5010cd208941a4409d80ce2bbc588853d0a0602741f8803904de02d41a3409d80ce2bbc58885270a4a148429e84fd013a0884807914d005e00d401e87b30dc21e443c48b2106860f5c1f783d9169a30345768c27287602947c1802d022e3f7a001c7930dba1e743c183b300060d1a110caef1622019c263852104420fbc1ec9434844314f4110826f8a0219a41a18225a442126a110c53d022b140c1a180b58f0a1eac21d85eb18c1027629e8503163a0fbc2f587870875019e5778b110a4202d437c8783044a1e3c0338aed07de2d4401f8c7915ae2b7404c82671589019e26387850f561e0c3c7873f0a7a140c01a900f04420fbc21e843b01f203dc3c1878f16a214f401a900f0a42027403391d304c60afc08a8b0d08ca2bca08ac26f166a026459e409d8f1a131c3c487c10e2614f436081e903c61ae4280809d057e470c8e985c300d641c41d8849d23cd02763c180f70f1e2d4429e8035201e1e243e0878d013a04548b1826316561d24137c6fd014a028c5c041158ea6140436e850306a61e3c5a88035201e1cfc19a86c30d8207a40f181eb03de01ac8e982630b760aec15a86f104de1b6c08a86f30dea1dac38a82d50316087424d85610c361caa04ec5010dba140c1a980f70f1e2d4429e8035201e1cfc19a86c30d8207a40f181eb03de1c643b3873100d6474c13185bb05760ad40c5870505aa126c007861b0dca027439587510e5e09bc10e47318a021b7428183530a7a00d480786ef066a1b0c36081e903d6458c03b82370e6216ec39585ff0e0a003c04a8b2b0dfa1d262328b0c8dfb075487c43b1857e04ca110c5210d86140c27f81ef0d7250dc615941101f22c74a1a85ed07660ec43fa80090136145c3a78b9504de1f345b7823704411be629e86f9006a1fec8079001286d1be6576803f200108963c487d3044a2bb457283ef18f9089629e8035201e1e243e986c309fe07a40f186b9044a1be4a1b8c6d1856504426980f9037e45242f646f98f121f4c3c1878f07de2d4463e9431168a307c07b80f9162a02945fb42258f121f4c11283ef18fa0afc8e98241178d089629e8035201e50dc15f91d304822f3205acaef162202d41f7853d0a06140437c804900b20d0c3c187890dba1ec43e98353229a31f45fe8c0508ca089237cc0b507de14f437c878306851be63d8914d016a0fbca1c853d044a010c044817506861e243e987c10a02) (ReplayFast.packedGroup 6 0x1a2c930853b086a194ca0a4435891a07e43a285b30da50a860e2851100ce13fc27e82a111ca238c25f843506b60d9420b8a81281a1a2c29d85b307762a442198ab11e423e7ca0a468b8d16019a21ac1c500ce10d43048674886b14440e282a109fe1bcc25f88e311ca498421181f901d224543c38a81086a2a441dd875c8f0f13fc28882a111ca238c0e286f324c2108c0fc878704422a42379c06709fe154c08b839f150112fe28882a109fe0a7c2018a90854307141508453097d1a2e2a984b88543071428883b9054207d420d91150f350a861dc83c5038a1444033868b05421b1c364860708460d6c36186f3118d1b0e19f80670a76154c379898885430ee40e2851100ce114c26081f30d86108c1ad82a10aa608844c4c4b914e50a860e28221054107160e285110a0213fc55490a3038a14442808221151d071603385110a0213fc55484df09c226a426e8a8f155e131c30c86bd03d2078c35c86a910521c9c0e2891387ee20761f88bee8faf181c30492708fab159c8cd47c38ca63612360c5530bf1186e360861b17d51efe539890d086e2a0a3d7c6c7090618023cdc0e903f213f436987af067a0d9420c835b00ce1e6c37e8553053e17e466e8a728f5f124425b841c8f37231c45f843510891b061c5839915a1088611086c08e5f240421b8a008de713f411086d309661b02110c3ed04411a4e1f794108d17177c1b28422822f045c37944b9a86650b2150c42306ca1d141dc833f09fa0d74150445d87de17ac5f5429f853e309c1ec8bee86cf1b343cd867486bb144446342a18dfa1b4c3a28657078a14ea14fc3dd07de2f5a05ac52b0a5e0d943d040678a220a7c345836700ce2bbc28080b508ba0cf41ad835f06ba236437e846b08e2180426384df09ba13840958aaf151e26a425c83c5078e14ec1508617280e2ab430e8a3d02aa44f2150c50111b244cc4c3812b0d7a07a40f186b90522046c892802d14d6055402282a1147a295c17593d90d5512e628088d903c61d4c3a28a6b0d9a498498b912488bb02d414f836708ba0f1c93c445d86ce019c345829f0742140433a88db11b211c425c869308d61374547804308ba108c7e186cd1556185c21b811b21e2244a22ec0430a02236446d845c8973010c930841d08460f1c22ec0e901e244cc04440b5853e1a2c1b3806709fa14041a080b50742114c46c845b08b2498420e83c7097212b48778474816b0d0414f868b06ce02d4033850106b60d7c1ae88d90dfa1164930853b078a1d140fa81f901d203b4261845d09ba2a3c397839d13f64d4c56b83d915a11176280884512260d6c22e87a08efb06c4016429f8f5e14042818a9d0d160d9c0338aef074e0e842b38363053d0f2e21b8aa0853f140c46788d10dfa140454e81e321ee114c235847124e6295426384df0256269c552829f0ea613143be8a69036a00b48928155052628e214fc50309be2a9446788d10dfa140454e9273134e04ac26e84c721ee295422981e31f2e12d414f83d10a620f2c00a815514720a9c18c936714d10f2e28188d1119e140454e8f89005a12340a1865314721874551429f8a06233c46886fd0a022a7493989a70256114c0f1801300460f2c29d83b3262a185c0ab8291053e449453447af8a0623444678501153a1a2c1b380b500ce114c235847109ba010c54586ff073a2fac1f78c748dff114c989913f09161b1c32d81f31f1214ec1e584c48d17140c3458a7b0e62140c3458a7b0dfe140c3458a7b251a1d22372c3bf26751a2e1b3868b08a61b923d0d261083a108c1e281f90ebb505c29d47318e622f8c1ba8c008e630df41c48bd28dcb0d9c2808a7d0dca0ee43d085010eb91b9628086e514f91a2e1b385010d1629f439883b90dcb1b943d0c7a10dff159c37f47a1a3361d263a48be3071a2b823a4c39707122b42398c5010d1629f41b380670e6213140fa87490e891cc61b384bf0a021a2c53e86c90e8a03a448984350e611e7e0f981f924be1312345c3670cea1a2c366879b8d92105c8b5848c8d170d9c34581f90e8a1e6c259846a8f3719d43cf868b8cea0d9419e836700ce123436386570c021d141e2853b117e1bfc33a836500ce123432985a08c0307d420c84c486cf019c28184ff0a020d9c2888aa9153e180433a844106ca2a043d7868b0f4212340748653122a10e43cd47af8a2213fc1b385011552140c54f867508820d9405a80670d9a175c3ce859f0cf11e8628884ff06ce14045548503153e19d42208a8106ca180447188e500ce1d14345848d0cae194c29d83bb152210cc3cdc79b15611a2e27f88e511c614045548503153e0d94345879f89fa121c3694675891612240fc86cd0845180627f851111c6140c54f8501155223941b380670c02110499394030915180657783670a2213fc55a850115523e9c52d80b515021804559861d148219d4238479d89fe2acc5408503153e140455486cd0bae406c99489890932317233ac4ff0256053c4c482f30ce918061b386010f3e144427f8a8107120e5c1b385011552194c80d848d02de11c43ce8ad08f3f144427f83670a022aa4329901b091a05bc5408b4117c60e34570879d8086023a3cdc5a10bf119d624c86748dff02d437f43678a220d9a37fcc5d07122faa1b3c50309fe07a40f181ef0a022aa454f879b15021e741b3879f03ea))))) (q (q (q (ReplayFast.packedGroup 6 0x16ee3b6880089cb099472d44e384ae029c9a244d18caa19fa25fc5290a620aa49994435886a367c6b383ef1b1512e625c8a4505f6270a25cc2f505f227d222fc85510a600b222ec3f507e6359221dc113284110d621a83f107fa3d8a21acf3907ee3c9a1e5c6cd27920b9205fc6f7017d078e1f781e2878b34f475282b31bc90ebe7f683f707de357a1b3c5290a4216721b2c52d0a4a1672184c52f0a4e1672183c20927dd0b4e7d38f488543446496192e8853f05a4977865505c507be14d82de83d7348c73382611ac907a611c918c83cb156c2c241e390420fc41f68d98836f2d2c23541b1a3b206c40f28ae7036e07ac0f4840303c609045e441eb8092012c09c91db16d1078e5f481e9184231bc1f181e323a60ab42a881e515ce4aac3c686ef036e00fc0d88077269e05d407b929f23c62d1c15983af175907a692681b683cb459458b8c6f0082098c5c8924d0146042496a41e397d2142c61c8c5f06ea0e3404b8c0725362b9a0d8c1b1036f06dc5c841b587b24e8c94041b1836a04ac5f481b1175a48fc23941b1836a31cc15f803b03624934610854f18de0f8c1a587830f1a1d5c389873d1f16490410982ef179106d66398b47036a153c6378267162e028c0e9928515ce2f2401982bb04824e5462d87390cda45fa0dbc26318dd06c6088810f036106d62ff85fd03632eb491f8c4a832f0bb414986870daa18740cb881f0d4e06c43bb8263060d06c630e86870daa0a4c1768197103e1a9c35484c70c96203c33885770ece0b4c93a823903d60c242e585e90a1e17e450041978ec61dcc0f241178c7218ac29d40b58ace0da2033c511016a019c2818501153a045c0f789a706ca0a7c1b1836103624a6c2bb850309fe2a7c46888cf0dfa140454e861903d2078c35c84531f4e29540cb8983036e18c4315933114722a8c0f9812d228e3f7440c84c72209065e22988d1119e059c0da84c108d2065a0dac1b5226640520dbc503119e234429d8501153a13fc54f84531f4e29542bb86fd0c321af435c82a11546451c40788110ec61f8c8858367036e08845348293147219040aa8aa508da131c354436791a2233c37e84c1098e137c3548aa48543114c27e8653225e07cc7cf85af098906c608b80b50a0613fc54f88d1119e140454e8365053e0d8437e836308a60e9c0d889832036021c04286cd1222088426084dd151617e41e54221836a1df20d8c5010a0602d454e829f09fe2a7c229836506c607bc4d388d1119e078c35c83a7054206d40db81b114d200b40218083008211b448884c709ba137c5458aa504424dd2150c5010a0602d454e829f09fe2a7c2298fa714aa0a8408b88d1119e0d941b086fd098213741b38a8a876301048cf4367976e0fbc5e6429f8a0602d414f43658a0602d41b2829f853e29ea1b2c0b50a06045c46888cf0a022a7427f8a9f07420d9404286fe86cb045c05a850309fe2a7c46888cf073e0e840328501153a446452a857700ce186435e81e303d61ae44c182a106ca194c55191471032204438d87e30312114c37f812b008211b426384dd09be2a2c55282210d490d962818501153a13fc89f8a9e85430bbc4fc429f816a1d2425c929b0e6108861fb83ef160107be05a850309fe2a7c27080b50a06088420580b50a0613fc0dd86bd03d2078c0f780b305420f5c0648911053e100c2a5826306ca29a481a830b171e2dec3bd870101f60e343fd87d109a50d962808503153a13fc54f869b24e50a7e14f82a18a0602d4110c22115150a7e03380b50a0613fc54f87d7022e234446783d7227214ec05a8bef053e0ec41c58c74853f155c2808503153a29ec94083610f06303436e8350822f140c05a84ff153e019c2a9811706e60a7c15082211516102c1e0836518da2fbc615928101ee1e243e983670376134a1b2c0670542088408b83730aa60d942f58c6917d64a043c487d309fe170c2684365853e02d428184ff153e019c150822115160f04205811706e623444678501153a2a8421d87a90dba0d9406583c524e2117c016804906c60d4ca088bd2878b1b243604367a2620e9a1b2c5030aa62a2c2059285074d0a8614f811706e6019c2a98521016a140c27f8a9f1f060a844898a8b09ca019c2a9811706e6148414f80b51f060a8428184ff153e269c1b28aa106ce2a942718a8b08ba20721b3c0b50a06019c2a9811706e6148414f8f830542269c1b28aa109fe2a7c25684c70d7a07a40f186b90b8602f43558c5128562fba1b2c28d016e2442150cb1d16322c042f58692853f019c05a850309fe2a7c30c86bd03d2078c35c829f1516100c20384e5098e138c05989a7154a43fc354411780ce154c28f80b50a0629ec08b928d0c35071666e87be816b019c28881c5016a182430282a10ed60d6c1b2879f09190d9603386090a4613fc27e8a810c56503425c85770f390a8603380b50c12071427e940d082e19d205ac365054207142888067016a154c3458367053e437426e8a7286cf02d429385210a3e0d9415081c50a2213f425684b509660ee433a83670c020d6c361848703fd02d60e28365078a0a8428884fd016a005c22984dd0cea0d6c2dd88bf1e4231c43a443c586820cfc19e8704816b498405a87a10dfa14ec1e287450f5e1b4a1b2c2a1038a144403384ff09fa239447184630cea0d6c1b28a810972) (ReplayFast.packedGroup 6 0xac00c8157163a227223ec5370056006419f834111aa0b0c63d8865054e0aa43a9889f08fa124c522847f8caa19f223ec7c503461404095889726f2021c41d820310ea070c38f847f0e0e11f435f47c58662117c44646bf867a0d0405b8d6c88ff1f14280847908fe1afa46ac8d511a60cf445a84791d163ab401f866d27512356469833d067e0d0424983771d4e3aa469a8ead0aa217f483a928291a70cf41a08e9f08f23a6245dd04b10a314dc01585250d6611a4469864511760a9c154830d11aa2c5c44e8479067a2cac6a38cff0302437c4284b2b867a09841338e6a91cf355c1308e5c91ab0d0446a8d2904c6363a46ac34104c2099c73c48d3858a22ee45d88cb9a66099c75148bb916a22ec46588cd99f2099c6e548cb82220ddc2a8904d030222f669882671d2922ee19e833f1d4e3a646e08d351d1600fc2a8924f2016460a45ac3411a72099c75a48af851602322aec1f70da50f8601f855107c247a42ae48a783ae055a424c45f004e14cc12d8849067e39fc0848fc925ae44c2452c55125c9226e73182631e5d22668be92e48eb319541704741859e10ec3ac87410b811e661ba840f10a61e648f7488b829e11c2441d30b06ea0e2c7a0487f8aa24a0a43cc8f30992239243ac0dd10ea226c588888c90d73d344358f1307d6357a43ac0db01c620ec27c889a90d70f8c435486f82fa3782435c3fd1af1212619e8f3d1091218619f8406909708dc71a4849a6f221fc4248cc31096090c675484b867e337c19e8cdb26f21494296859f09da4e0c6704849a6f2212443f833d067e3b8476c93a120c62c447e988bc9093090443f484388e22106359846c907f0aec3d447e3856a3e4a3d2d29900ed1b0e363867c8b83157c9b944f9867a0cfc9ad44a987ae2cba23dc47b095113c62cc839e89db0cf419f8b0689b72cd447944d989e6100a22fc2871622117c26c84ed0fc60a2436185c11136229421884db0ffe229444d85cd004e006492e88a709e213e226dc43101ba1e9484e88a309de136c5a088988b8308342e044f989f2034441f46c38d861f8e144832709b2131c1928b1110de1f8c43c41018db2037421885cd0af604023f1c8750862173436b925d0fee1f8c18d888110d520fe19f84070fb62322361c865041a21822e0c4eb111113b622f85c10512136405b81bb004e00640668203098e2c4419f834109da234c06e86c301fe1bec390940b20a2068c45a875311cd1b0e19f842b080e232a276c4d9016e080c2638b11107e1b0c42088d509da22ea420c0b704061b5c2e190ad167a22ba41fc883167a222a361c341067e1d4c26c831b016e080c10688a7113e1b5c2e186c2906f0cfc61245c188be0a2427484d91622131c18f820311a222c447580b709db037421881a1202d1366588802700320cfc4208847051221244668837019a170427684d9107e4adc42145c19092170442548cd8b9a13bc27884db107e212c4218429200d170627384d7107e170442148818b8645c222fc45f0a1e211a22fc8810652117a40dc8ef0db223aa29cc5370a4a0d042368b2b08d5117e14485370a4a009c2998341063a0c9412e85390c8a11cc0e98149003200ac0108027067e102440d845f119a232c25c85c3277914e629b831d00560c941548525003214cc580869d16220084296833d1f7e2bcc29c8289169a45cc046859f16892d361a0846d02922d1e8209378968b334c741887e9103009c00c80cd110123e60158019068211b4235863d02ad111e36c857b088d230e47c8d9a91032c4419f840910362204461886d01ba0a2446584310b9a44244668327041a22625a0c3ab113d2cf606e84310b9a442259ac873099a2392597c02700320342595c1530c892c7619e83411633059c2454b178ca64c7a58ac635267d0d9619e8365073d2c462f1833d067e03cc2124125867e0494586c40911912c1e2eb841c960306b48894af981e63e32579c65505c60b840fd816d275e1b4a494c9b505f624a2577ca2f09322562576c56f0cbe466a573c037007e3562572c0ad07a92b5e2b78653233512de25b8472958b175c9ea4ab3a69a4c3a52dcdf3056a371a50dc65522b9286631d855485a7108416949ab8a4247024c4c1271f4d245622b846c92270f8c76f490585721ea2471c65324d918ce366867e879303b41e446298c5218cc29d48c7a5423d9242ac56f0ca60dc2429c3f100720d1a40ec20900b20cf40208c1a9023074c997480f87ee344a3ebc3ef0fad20061b8852907a91f5e1ee8f168fa313ec256847086c30cf41b093110a751f3621589f88f7f286448247af8a86156c90543c987921d123d4c551237d1e862eb93608f3f194c33f479da0860e823cdc5690ef91e1e371859d1de91df60b292da8ef741fc099476d8726430c63544e59e0613946aa476b85263f5c8a990fc8ec7061c8e2423b809608ea169c2d3208508ee11d91a08ebb16cc25983d28e93164ca034731815e16dc12d471ba85e1e52382c4b327c91bde36e91f28de7195485346c3899a077212fc25701da097a360c52b0a46168235ecd6f06ea357a35cc50921a11aae86682aa8d4b11d493e84708d2717f408891928d1709e41174631861e0aaa30dc35b074107860219422820709cc8fc87cc81fb03f40f081028c13262c4bd842913051806879880c8bd308b41158529250d)) (q (ReplayFast.packedGroup 6 0x1864190830b0a02136c47281a30d0a4074414881f0efe11ec39941dd804207740078341029e11b20eec36503ba228a1b2c41503ba4d4444482f706ca0084007935106160384013833d067e139442383a109da2344212842b250a2c3220ac1dd11dd0f960078b148617236c0eec00f0a1d0386010800f068205242364021801e008428788da8043003c01088f90a2211f2010c00f004211f484485388043003c58083410a1e2174472846b08da1f1424a86190c6a228c22f88c111e62244342831d03a622c412581a506161dcc40f80210dae23ac2cc84d1115a0bac3b5402191ca23cc342833f0d5221e4586400f8042003c0138019051a4af2010c51101c2003c01085250a5a006419e88c10b3e07740468cd283bb0cf40848cd281c3038400784e5004e00640688027003213d406640e1968e14441f288eb09f223440ee83d70a220384426800f004e00642e280d50d7e13841d588e483bb144442e800f0166131c41d88c9040213cc26e88f311ca1b5c2e181dc87cb1444070884d07ca105423ec85d092e23ba212c33d06823b5c23c8ee4882b0cf427843e5867a13c41f284e5082a117c28880e1109a140426388c9064223bc448864901b613b446884f309ea13742e888f310e6239436a8685040643943ee44158a22211a1f2c4e50952003a070c41509d60f9419e83a101c2003c0138fc881c310540dd84ef01c1105619e800f004e14441f2928507410f9624c88c086af07cc0cc41138942037e9108344801f003c06f811286670d042994331872a3c2a190c33108be2242145c5cd0b9e234458888908227218428888c881bf0cf41a0811301be0a2c1f583211ab9044e19e834102261afc1f28d8f08f235c2190c4791aad0a2e19e833f0682139a06fc3fd07c6037a089c33d06823cac23c8f0c81bf0cf419f83411ad211e46bb400f909a003c06f84d71075038627a887281bf0cf498f833f0682122c0f986c7098a06ec06f8511106d037e27484f31191003e19e884d263e1b3419f8341091607e421281f30d8e131423e832f02b22c7458b8f4f06ae131c1eb80df0a22206c428885d037613ec477820103760f5c19f8341098a0ccc47288d111d6068c1d584290b9a2b9c00784ab0f9e0c8439491291145037e2888357109a215c19e931f0d9a0cfc1a0848b03f210940f986c7098a11f458e84c710ba056419f88e511a20eac57383df034613fc100832f0666003c3e587cf0f461c2486780dd11220a2c423400f83461fcc25386bb0226461420a87b901be038400748578a2221461a08b170a6e149443984f7064a19140eb847089332c5c428849911dd214658e885c907721cc27a88c88f8b054c31e904a8d7f0cf419f83411e9611e479d45338c7a222a273cf1108f23c12272c08726f1135e27384eb10d911f619e83411e9e14444564357868211f41568357162e2c743e284d70d6611c226bc5370a4a0d04322847086af11f415685370a4a135c331835720961acc322435788fa11a426b80210a5a117c27282330a6e0ab401582a7067a0cfc1a085330cda38247448d311d1a3a2c74880510abe0ddc43f847906ad14ce29b82ad00560a9c74b885105da22aa272c2ad0032075c015815708d214dc29982a925ea20ec18688e10c3a139417b88848a67117c831905689af11f4156853700561494299852d09ae1afc153883b11be215c32a90df08d219f241dc537055a00ac154830d067a217c234883b10ca09846a382b919fd219672682b91b5d20ee23c883b06820ae468182611b65217e29b82ad00560aa4186834110be219423c8d9104c239ea432c33d1ae60984736485f867a217c15d8d4704c2393242fc479057620ee1a08d4d04c2394235fc47d067a0d04426883b08d2214415d86be90a30cf41a08eb708f23ab2426c51111b520ee19e834110a20ae435fce8b08f23a4226bc47d055a14dc015852502ea1f1482586190d66191435f883b1f7e13d447988c9063a0aa42e384d69077125415681750f8a21344698851025a20ec273887290a30cf41a08dc508f2370241dc33f030204b4698883b1d192136426812d0a2221ca426c341067e14dc156802b05521d4c0ba87c5209614943598645054e195430c84c70a2221cc47288f31182080498394010dae23aa3e2c02b0032229a35fc47d055a131c29b802b067e0d0435f82a70552195450d87530622238446b84d1063a21c40968201260e1b5c46e88db0a0a404235fc47d0d7e21c47df88da8d7f05d4156802b003206ec09681571b7a0bd444244d79d2a3b1415c84691b9511f626388511176075c23e86bf0586135c38fcd430e0f099c76244d790a222ec0eb84c708fa1afc38f812b0a6614b40a785250a6e215c43884d70586232c19e87c50e0e0ddc46d8d3509ce0f9446247c58a9a22d42fe86231f26200c0028aca89af0804263833f11b6139c26b84e9118a235c47086d5260e19b47bc471f917621440eb84c708fa1afc0a782c302560cf419f83411e9e2c5c38f87c510ee213443482f310e63a246988e8d09ce20ee1f2886c8f8b2c5c19e83411e9e20ec45e80210a5a0c6c193845f04661f143368e11046a1ea241dcb171d123a94336831b064e1f1642f88f5116e0804892471f8e3e0ddc1be8e9c8e3f0dcc19e814f0042006474c8391011e32d2383c33d067e3a6c1bb8ea68d7f) (ReplayFast.packedGroup 6 0x280a46dc01123c10ffe2fe85ff17c20fd691f8b9e87b70fd41ed83f307ce305a1edcc2907b631021fac5070a163fac1ff8b1f07ea31021ffc3f307fe2c2a46cc4f30c6a413a25bc4b3096d235e36685df0bb62356316867c91a70afc9ac48d19b3e0984743463b808243b2316c63b0c5a14ea467c4f32371232e54e8a7b130616647b948c981da03c443848c58236204232bc65702d6122a460c401254922fe51a84c9148122f628888ac9177355415a8d3091730afc6de48b78ca619f2296c0170416081c29648b5a11e05241ab48b39d1e0acc6ea48b184964e248aa48ad802e221a455c0611ee122a62cb85910a75229e26693e6817302e47f248a38c6a20da450ce43055e393a3bbc86503b50b463bb876705a1227e078802c913b4b0c2108572912f10c448046578912446432b82a6800300040058134901333b4797838d1eb10c8e2c983230dfa06e2219c54d0c464e5c404843323c9030609d80c08b17030c08545898b16144c2c446298ad64fd2007c00f0c511d26007874883c3003c0f04117801e045a1d8c00f07611bf600786fc8dff003c37f43b3801e0eca110c00f0441225600790d49127003c4fe4891801e501a447c00f27e5223600790b69117003c9c54889801e5062442c00f27312206007937c8d8b003c362487f801e498243dc00f22d921e6007915890ef003c8ad4875801e452a439c00f218121c60079132834f003c0d3486d801e3f6a434c00f205d219e0078f7e90cb003c8774863801e4162430c00f1ffd217e0078f8690bb003c7c24857801e3e22016c00f005914ee007853a90a30834427cb4f148920f630884af08c120e60078f9f0b6a045a299c2bd0fc21c3c80640bf80720d241fd80be89d722fc476849311b1005e255883d042e20e4255820709d6092c00b853302123294146831b064e22cc2e188b8909b0a342cf483d90ae082c10390570a6612ac275824b063622a2275c017040e08242758dfd0482213c084883889d7005c1048237046a329c08484eb04ce348200bc53310ae12ac0128209002e0c6c1928537019a213410b883d1152219c12580b7046a3482426c025002e14cc19280cd1073081c10484eb0cf3098c1338d0c8a67215c255826b041600941038209002e415c426828f10ba085c33c8533063a0334106883910c602dc68682631a3919e62558217003e081c10480170606092c10686791bfa2144178808d0b32291242ec20d112501ce2a480728cf312ac1038209042e083433c8e05048637f242bc01f002e21340448850909b21340848851840e08246528263109e08dc12093a6909f081c1048ca7046a326a426c207041213ac13182671a4208d468644eb841213ac10382091093381c1308d1c908f042420548458b321e7a41dcd110472354230ac5230c291e662a48798906f1a3c6bd44d58a8a135240dcce5235518c609186308fe71514a1347f182c6507a0f7c16903dd1f7e051912a8793176c1e4406780ce2ce23eec06717b51f3e0338ad88f97019c61d47c580ce30da3d2c067177d1e8e0338b848eff019c584476b80ce30fa3b2c06718291d860338c2e8ebf019c621475380ce2fe2399c06718651ca6007826b09564192027c4ff009d1c5e1978fe08e134dbc23a46158a56185235fc4cd260d1aee2138f6e8d53098c65645c98a92172233cc4ab04962252326c0e90e8917460338ba48b0f144427d45398416081c3ac45378416081c82b4533841a2252296c84f20ae21ea292c16727ed13c631a8680895712ac2888886895712ac14484f08a2f3d741318e7089f34f5c68a44f189e213e428b8511108a144425583070862233a28bc511004a082400b8d27019a0c9410688a089f3144447444f1850e12aa277ce1f04723bfa276cd11046e321a275c23527790c1e07985e3060d139e27a815308e913962cc8f2089b70814035818889af1b5c44044ab8a22223a254c2010e2e4172253c3b9220505162ee82848183003c0a290c122b6030408544998ca6445c0b3828d1fd2066402193e883cf092c2e781e70bd911f62a8838d1f5d11ee2ff8f950c45117e01e854d0eb5109600786350d8e4ff433c441592b6170c4ae43eb83aa029485843e58a2e1fc21b2ca87134613345404341a1362bb4853433f8ab615142c3433d8ca215d2190c03d022248b41a4430b9e7a0c84185838906ee3362199c4fb16c50c8e00786950d325062190c30b199a0df4667430b870a0e5c1c88f0685833ee477b428ba72633220eec65505c9036e06d90af2815049601a87a481c34a4c6bf8f1b07d6359a015c20d1489009e40193a480433214647401985ea0bec522400f90920cf41a080210916003c2878159163a2c5c7a7802b0032217447788ad05e611ac23686190256009c479864102ae228c19188b1052649d43b2875f0581009e007834100422c5c235846d0a6e149434f82c90c8900860078027003203840ee850f07ca0a2c475802109b60a3406681248043003c01081dd0a1e0f9447980e110e60ccc451834108da04ac23586190a6e00ac19f875311620aa483088ad0526455c3bb876105820ba4444428b801e00840ee850f07ca23cc19988a306420384439830b0a0214dc015833f06820a2c36b83650ea612f445882a90d064184456864d0fbd0d9600781dd0a1e0f9447986d705160384439834108d6))) (q (q (ReplayFast.packedGroup 6 0x1e540cc8b63003a1ee446f8b31173e060447782cf281e2d7246fc7b90a120f6c19b84c70a0e1e545b1810d000e48fc53e837307ae237c59482b911c1237e53e82af11bd23be282896291c3060401e91ed0f01237e3dc850907b60cdc26385070f2a2d8c08681fb0d9e001c91f82e314fa0dcc1eb855123a608d412088dd164a1c0c56448dd830241323dcc50907b60cdc26385070f2a2d8c00e810d002a07ec0cc8007247e29f41b983d717ca2eac5a182b1007a04dc1a281bd0f1a2c4c38981352432286a3cacaed000e2d2c29891ff1629001e1ed833706e60f5c0038be525021e0c3c78795249a2e341318c628f2b131c235846d07b60f5c4708c1d11de0b1c8cc830d1719001e0db8337098e11b42358a7d000e1e54103856903f61b3c3dc82e30c1614ec08d834d0742081c1ed84c700ae010c01683c308051ee619b84c708da11ac53e80070f2a0dcc7bd870307b60f5c3dc8be117522b7c157824123a51ee646e8b9f15a629fc0c3804d048200cc8e487b891bb0f6c1eb803f25021e0c3c687b10dde29fc5668187009a23723cac3db06e60f5c0fd86cf05ca2d945ae8f7b25022bdc5ab4007898e0f6c235846d069a0dcc1eb81fb0d9e08541728f7b000e3ec43ca8b0911be2f8416782350b821d0c3c583430a92314a3cac4c707b611b423586cf03f608541728f7b06e60f5c5f28bab059e1e541a187830e7e2d323cac79517c9001e263846b08da0f6c1eb86dd0f06001c5f283430f2b152463140078dba1e0c3ca86e10d9e07ec10a82e51ef60d341ed83d716d2237c5cf8ba906860d1428a800696d31e5c37382cf169b08d42e04b01a4223dec2354a7d87b64bac92686db96f2098c5e743658ace0dc219bc1fd03f607dc59a8337178a2eec1b286cf0a1214140fb81fd03f60cdc5e28a7d033240a433e863d165a131c2838a2f05661b6c5cd4a7d966a0cdc5dd81f703fa07ec5e28a7d16b21b3c1728b4d160219f42338f7b17862e6c23c8b09236a4612580cb35066e2eec0fb81fd03f62f14282850920522e3c0a78bc1041a2c025a6cb35066e2eec0fb81fd03f62f141b2c37d17810cde36781fb14fa0b9419b8b6d17120d945a6867d0c7a2e125a6c33717120d945b686cf03f629f417284c70a0a1424814814f170a2d321b2cb3514fa0cdc5b68b690d9e07ec1ed84c70a0a14241b2915d205205340a4819b0b460a34046840b003643e21b2c50506ca05244ba4b8996da0cdc36781fb14fa0b9459a850516be08d45c7867d0c7a2e247bd8ba1055e28ba5c7c5050a12436a5c4c6cf03f60b9433e863d08ce2e225b4c6cf03f60b94282850902ea40a433e863d08ce3dec5c78b8516d208d45af4b8f8a0a28bc1758a4c96db0cdc59a84c703f6141428481f70d9e0664814915d171e06045b681871592024408481db172a2cea5c7c337098e1414367850903f6066481485070cfa18f491c82b9055e2ca436dd21108d90cde53e8b3518062d9c5c78c6316860ae401d823500a20cdc28485070a964e5439a873b0e7e1c442e082cf1756484462481111f4604d436d81bb037a286c04a928516252e3e53e8b670d9e07ec17283db07ae08d45c78c670576153c5ceca8117c92e162338f7b17092e561be8364972307f40fd81f7178a2e3e7bd8b8097133dec5b4c6cf03f60b941ed83d7170a2f545b48ba0970b14241bb8b5d173e2f8416782af08f228925c0c3db07ae2f945b48baa96f7154415c8a8096db300c0c08b3296d315441578a80943707f40fd81f7143529f62b481b70b3e085459a8a7d16da0e045b44b6d898e07ec28486cf0a0e015c81d90a105c622bc908804308d929f60db905b0d9e19f431e915d042a2cd41ed81fd03f614140fb8365145e42ec5b6819917262da453e8bc516df0ae45a14b6d87b607dc85d81b720b62db40a48b92836f154c0db4b6d966a08545b4838107b6131c367915d06ca074c2054a7d870207ec0cd85050a121b3c814867d0c7a28bc4ba8a7d13d2465c23c82f5165a119c5e14b6983f6066c2828bbb17da2fec9198187072e25d25add21117fd2d3e14490a082af010c0ab41b7898e148c0db4b4d8d8206da5a3c5690b3d2b6e1c2837d15b52d161f491fa96831424283850b0036007459ed25307a92ce629490a0965f2cbc5ea4b358a12142c05a4b2f86fa2f721c0c38117ba0dec56d4b2b872a0e0c1cd8adb243e2fea53dcc3507320dfc53d4b1d9a56318a58bc095005929ee53d8ae2962b4b741ed477b807a1dea588c2b315012c366298b09181d04de01e813720160d12584c4791f61214642893d086cb1414283836487030dd41c08ad296030df451744a5894a27fa573c3db098e2b9c576d2eb07b52b9e20581b70a6247fa56cc5090a0e2e8c9088c1895972c149428ad4953314242838bb32422314a540d2f12172229253dd21f1805286e5e28ae302fa2d0a4fec8a50aa242e4978495d97462e9c2078ba091f303742e685c31f8923d601d93ac91e7153483a92f091bf2ea423c8ba091bb090403b43db91ba14141ed88df11e628d246ec50507b6237c51a832511b9237e1ed88de81c70cb4071872d217d23ce263923091df119c60e84a5189123ae084804123c20232472c01b011923865f28bab18920f8460e48df8a0a08344f848dd87b614142838a99152213344d241b7836e11d230eca050c3a) (ReplayFast.packedGroup 6 0x1f2246fc40f087d1ee6143903687030dcc1c08a7b012d0e061b98b350702300a374c3730f711906569803f0dd1169e30c85a715a600fc8a787890fc21e0c3ab878d157e2b2423884450c8217fc15b86e9009e11222d3c5a715a51ee659a8adb15a9169e1bb85a687c30e842b3859c8737148c2ce41fd806643220fbc37307360e141cb8097166a2fea0cac1fd03f6141428481f70d9e2b3c1f0812b032a1ee41b98bc520520e1433f8b3517751ee60fd83e103fa07dc3dc91971789231612287a88f732ee411280070362154483e8bc308c648fc5e882b717350f861f08b2c8f3b00cc11b8f9087c307ec0cd800703622b3c11285090a1611a41f08bb906e61ea411b879d16b10ade2a682b687c307f40fd85050a1207dc367867d07c11bae1d390288dd308945698f9315e11b6e91f8b768c8314242838acd24222b7a2d3c37308e6025c59a8ad507222f521edc03307b6453a239c37316550f6e3758076864311a456440778066012c11b8076849f48fc5da4225849e2f3c127822504c62de2112c24f044a2f4415f8b2d07b62e6c15681fb0d9e0c3488d8b1b05ca14c44034225849e0f6c5cd82ad03f61b3c30582250272085417282a5061a1b6a112c24f07b62e6c15680070362154c11286b32475089612785070a120f6c5cd9211178606dc59681f703fa07ec5e286cf0a16198c8ae8bb9007a0c8494d8bbb08f20ddc112914e8643154400381b10a0a141c5679197072200c4190878903761f0427d902d07ae458491443db8566093c1ed8b2c87eb004488643db800e06c4234824f056a2f42127c3f516de0f6c0db800703620f6c2318473049e08d415c85090a16169c8218b3f08f22cca239c24f05ea07ec282850907ea06644c343f5836e0f6e12782f70a0a1424367867d155a0fd41278007036211cc23282bb046a315c23c8a92849f190437483db05762dd4549847317ea154401f837706921e34377876315e2093c90b8b988dd30abc15d8bb48c830ae4284850b0d9e07ec32082e52086001c0d884630a0a11a45a18b3f166611e44fd464187b604e400381b108c607ec284850b036e06642d390430e060ae45a18b3f16662b2423c81871271169e15c8b2487b70ab400381b103f61b3c10a82e507b60fd423182b9055e11445a18b3f1652182c153801d16621e542a8803f16660ddc8e58b0887eb0ae415d8b5287b71b3c0fd821505ca06dc15782ad05762ed488d830d1732093e1318c7e836f001c23481b0800f07ec28286cf000e06dc1278ae70272085417283db14fa0bac17c8a5e87b72b9c0038139012e0f6c1eb83f51772151411c8a8087eb1b3c0fd800715ce04e410a82e507ea093c04b823d172219bc1648a4488e70aec63343f5898e11d40db800708a20fd40c08139012e08f41ed83d70a8a0ae45ce43f5800e114404b83db07ae131c5dc854308da11d491f8139173608e458843e1a0522f120dbc1b7000e025c1fa813904720f848c68b9b0256141c28492111fe10f860db86cf03f6001c1fa8139042a0b9404b854507d20f6c1eb84510672119c7bd8aff17722f0c5cd833525e20f8430187831ffa2ef20dbc6cf03f6001c1fa8139042a0b9404b823907d20f6c1eb81b708a2093c7bd8b810cde11cc52282af173e00fc81e447387ea14142838641029e48f20dbc6cf03f6001c1fa8139042a0b9404b82390a8a475c15c918b0e76043438890fb2352182c0db43f5800e025c2a283db07ae131c37482430b4e04ac15c918d08e62a041fa45a78dd2001c26385090a0e11443dc82bb055e169c5da47b9800e025c37482430d9e19ec2a283db07ae14145408bf50cd629140a7898c8dd3001c04b854507b60f5c5dc8bd125e21e243f086e917360ad42ff861f0c451ba626392568b4f484423543378586231215bc2b720d9093e00386cf0cfd06de920810d23520b14153400787b60f5c0fd85090d9e142c19b837314fa001c3dc81b720864a6c3ca82e50092093c2d384670dd223bc01f92810f061d5c50d8adf159a237c9194a1b848246845c848ef97ca0eb45698235030e00cc03b46e98dd21bbc3ab878d25020eb45cf8be111bf0b3c157843a8e97054c87c45a7836e1e54263846b16822bb2127c4c70a12141c58041b78f72001c53e83db066e0dcc1eb84c703f61424367850718062f540db8049049e48442358f7b05ca00fc94080570f1a2b5437791a2849f001c1ed833717aa29f41b983d703f61b3c17188ee836f001c53e88df036e0abc5d041b791be0ab400383db066e2f5450d87b906e606dc1eb84c703f614243678507041648442358f7b058e182c1728303250215a43c1853b0e960c342d38b7f049e066c46282611609093e2b48043045e00b41358095049d237e00383db066e2f5450d87b914fa0dcc0db83d7098e07ec28486cf0a0e237c5d0820b242211ac7bd82c70c160b94181928123a615a43c182410a761d2c1178ad523b6169c135804316fe2c5c12748df800e0f6c19b8bd514fa0dcc1eb81fb0d9e0a4417188de94371ee40038a7d07b60cdc1b983d703f61b3c00e811b0f2a0b8c5ea88ef97420abc46fd1d3046a09045af870315a91ee60038a7d07b60cdc1b983d7098e14242838b6308da043400e923f0f2a2f545998ba10562238460147958a12142c1b2400794fa131c0fd85090d9e141c003923f05c6)) (q (ReplayFast.packedGroup 6 0x6d42a490010f061e3c098813708c62ffc60c840f0b520ed4006841311ba2f0a09bc131036e00f41ff8177036a40043c1804f025230b462b8137049d04c60da804f07521f2409887c9036a001c0d88463064106d60278007036231fc2318c52826f043c0bb804f0a160654000929b1826103c1ff82250dba1d5c3c786cb031e2dd409b8294831f146c28c8354826f0b34381412982ee06dc00381b107de0f6427e8c7f08c63062027c177036e04dc09483d909fa013c56c41378c3207ea094c1291532013e0db854d07fe00f41a487890fc21e3438987830eae00042bb8381032a019411285050a12141c2ff82b7021e117c7c587d9272e189419782010daa013c0c78aa8825306dc2a683ff007a0d243c1878f0a160654000929b0a12141c13381b5025216ac09b821b0f92484a10dc1770a12141c56c91bb12ba103c5ad4137836e15341ff803d06921e243f087830eae1e34000857707020cd411285ff056e043c7c593970c4a1cac19786d50436013c22488228253099c0db854d07fe00f41a487890fc21e3438987830eae089400381290bfe0adc08787d9052e189410090d2825306d40db854d07fe00f41a487890fc21e0c3c786dd0a160654000929b02ee0894094924d15b216a409b86250a3210442078355876a00241aa4137836a099c0db854d07fe00f41a48225000e06c41f481bb03b22bf409b43e98d3e04a43c287ab000e06c4282850709f6170c285819500024a6c1ff817700ca49342038ad90082028c0498acb01ee237a0dac1b70a9a0ffc01e83490f121f843c687130f061ec40008577070206540328225022217f47d493a520fa14cc227939704021a840c741298db62e2a000c381012e08e400087c9075204e40948c7f02632c8c13291dc8253025c09c80010f9249340fd81290cd22c72094c177036e00f404b8541187a1e1436f854307d20ffc1128581086617ac2ff8a98800305dc0db803d012e150461e87850dbe150c1f483ff000230a42f58581026204e40944131812e08e41c041298f4e30b2000c0970702000411c8128800300040bb81b7007a025c2a08c3d0f0a1b7c3c186dd07d20e041ff82250bd615ec19f81290272103c63f83550866002428d81b480031b440bb85f9036e00f404b8541187a1e3438987830dba0fa41ff8195044a142c365840f02620d545468001235a101a2a0c1b702ee0fbc1ec8c2909fb06dc0bb83f107de1f2458f4413800e06c463384631891104656081b70c321e243f0878d0f061d5c1ff803d044a300c0fd8bff247e2e842ff82b7009e11249cb43ff836e05dc0ca85090a160ffa1c0c177036e0654284850b07020ffe1b983750712483460143ab8c1647d21c0c381036d07ee09590e682ef30d40fd817708f230c40fd8177036e0ddc11280070362118c232923f188a2e9c59d85ff056e125c9cb41fb83f6025c09481b7071e0a460db822504721ea20fdc1950a164a6c5fd417787fe05dc60b924d0f922c2c1308b8682ef001c0d885050a12104c20883ab0a8215842d391b9119e13d40fd85050a1213f43678507155a261c5548aaf13521a1436a81a304021c5c52b82e30402142428385051552068c00384fd05220a64535832d224a455c0bb872c8b4f15840fd91788ac3089428285091479150611285050a1228f436784738c7a19f21d5c3ab24450ffe28285090a162a721d6d13b152d0c861338b0e84770c6c12c41b7836e2f920fbc1d9250906de0db850b0a1206541b9920d165d06de0db85050a121b3c0fb823b0cfa40a211ec52b0a46167a11dc1b717ea08ec3368bb8847706dc11281fb0d9e19f4990819883ef06dc5fa83ff032a089411d817500fe07dc5ea8795012e150433486230ac212820fbc23d03ee2f7211ec23b044a07ec282850b22f228e211dc1b70a0a1424367850b04762a744c184970cfa2a8a11dcbdd036e2fd41ff8195044a07dc5ea80590f2a025c2a086690c46201436f8b450bd62fc20fbc40f17b249343e48b0316fa09945f841b783ee2f945dc800703621414284823b08d22cc40c081b7012e04e411e93d0836f06dc58187c917b2001c0d8846317c20654284850b25362f546058bdc847718f40db8b030f922f6400381b108c62f840ca82250a121b3c2858baf148a19fc94d8bd508f228dc2078bdc836f001c0d8846317c2065411285090a1611a45f28b3103ee08ec0db863d25362f545dc84790302255a11dcbe5000e06c42318be10a16065411d929b17aa11e428481f717ba11a459880b3177206044c0840f17b22fc49268d22847714242828be503ee40a41b98007036211a45988225012e04e41f48bb90cde23d20fbc007036211a40fd8198836f2f9404b847307d204e4112866311e906560db8ad3036e2b8c0ca8007036207dc578866d047611942d341f7807e06dc0ca8ae303ee089400381b108c62b7c8a7878d0e26460c1904381844a1ea211dc1b715e207dc56f85fd0c8107de1b981b703f6141428486cf03362b8c81486e90cfd06de0ca81b70482089411d818703ee1ea45fa8195048208943d4854f22c61e7402683ac84770654120822507021ea45f241b7836e0e040ca8241044a1ea45f281b7800e06c42318195048200cc11281f7036e1ea41128be104762cc4376870f230508ee11d8763075923161c988c48f93001c0d885070a16) (q (ReplayFast.packedGroup 6 0x2c8e2b39416963f04dc576c17715d92c762dc83b2962f050c016480990122c5c66a838919cd2c5e1c883971e492c5634a831896270e441cb8eca961f1b1c5874a999532104a588c49515552c062da8b00961f16e4569469b8d364b12586c09301460c7412b4b0b80824b6427e4b058ab6156470a4b0395e20b62559c01b156510ce0e783a9086600440684b01862a096257fc3bd0e892b9e5338a4d15ce28ba556c64b15592bf6000836e95f7004496c85a895ef16a41154af58d6204da578c6c706220b8a560cac11bb52bbe0da82308caf3eec32b4aed8d2a14ea35cc6b90cb614ea573c19715092b8e43a8c99030233b2463d141118d2b7e8118c810302323256dc4ad24912b668118c8695ab07640494ad38cba196429d4acf84d612ac128831310ba04c2566d1b111f52b2e29882aa8bc309ac25585e10bba045c97e4ac98b6604da560c2b31d292afe36c8a82951b2a346a84ab3804605ca556c5cd22a12aa609b8319049e198254cc3130261121e03084869527029c07a4a8d9a960e2c6a24a89807226a2540ce4b1cae0e2c7274a7d9b264cf46af4a7b9f2e1f6a535c0a1019921d60c3817d1be105c632f8171075221d252dc66b1d0110fe363867a83a307440984115822a10fa52bc2b9231528ee0b98130946f0afc3d44a1b823620ca0cac891032918062a2860123a926a62a1920a934f0ea40684987912a04c24c0c11b00592576082813092af15142a58d9c8b3740cc15281690b3524e642e819891eb2bbc52248ef815a04c246fc6fd0979166e0ee82e50aca166a459c54f0076483a455c8570915223e2fe917c90db1e545224865822e025a430c0ad01520ada374c64b0dd10d3e4fd89e9069e27e242cc2671a0120e66c182671eb120ce12782a69063429c37985650b410c8e00e801f00361634191482f885a269a411ca2f147210b45214813902635c41308e6a9027098c1338d24901717dc3e348058b660f523ecc8d903291f2614a85a08f4f1bf40944795945e124c51e477794b60afc1598ebc8ec722cc15c82af1b851d6e15982b91d251d5e68a82351a951cb61068a2e8e2f06cc0d7802c8c77240421789f8890f121c87440cf808a064c1d4863b019e072c0fd470f815a0f4a376cf3f26151ba610b82f11f311b960b2813084db173c13646db827a052c39446d38de24fb2368ca0113d210b448086f113f11b3e1d993188d57411c20346a188a61b92346c45309ba457a342c1a30dae133489390932009190618688348c7722f41d4804510e6033a314c1670331188e2a892f08c3f1ca4142460d84e61cc22d4c05f00b604c22d3c05500fa158602981d68a8315448134533808610ea28ec0ab0261146e32a867a8a334b1c53a85c71511142e2a782b3007645ec3ad880b0e7a475a284c131112a10ea283c31f1451000600088aa8a0b000487644fd800218ea271c0010c5111460008776889f000441c44498002504a21dc0011f1d10ce0008ab288270004271441180021aaa14fc001053d0ffe000885887d3000444743a980024d321c0c0010c190d56000940c867300047b643218002409216cc00128350ade0008fac852f000483b40e78002039a14ac00124ed0a460009010849f00048664225800221b2090c0010241086e000886483ff000416c41fb80023f8a0ebc001106106de000868c836b000481c41b1800220ba0cac00110c1063e0008f9e82ef00047ea41198002046209cc001106504de00086d2826300040ff41298002183494e4097912219f2027c0412431003600085b11071001e3368f92800300040068813001a099c1ff8c63036e05dc00683f104ce00e42a88fc70f061b745cb80070362119428581950002003419c929b161a50a45b8400d836e089400381b1001a1f242a8803f02521194027809718be0a443d4914f0272090c3c487e117862f4430f8fd0809f05dc0db81950a164a6c02783750712300a027c50b032a4a6c00381b10f9204a423281b7007e010411287a9229e1e0c3ab804f17fe04c45af820700ae1c0c166843b1742046c01680a3249504c62858195253608d45dd404f836e00fc8a787830eae1b7400381b10f9204a4232804f183204c45b08b09183904c600381b108ca1f2460c81950082089410380570e060b3421d8ba3023600b40518b8304c630a2027c1b7007e453c3c1878f0dba001c0d887c9025207540ca804102ee0f6420786cb2376013c7e08b54809f05dc0db83d9007e453c3c1878f0dba103c0c791bb0f62001c0d887c9025211940988b8b171a11e428e804e826350a40ca4129836e15440008177032a142c2288b3725360f6459992f106ea103c3c186dd0f1e1b2c8dd8b2528522c9a006cb1f036e00fc2a880070362000457a8465161e05dc11285050a0e0fbc1a5878904c61f8457d846903ae4934591840714764e92000c001249a1f245cb9235163d00060db817700020fbc1ec8c28800306dc00683ff007a08941a2878d0e26000460e91831779000611281b7007a00341ff83450f1a1c4c285819500024a6c0949183177606dc006803d07fe0d143c187b10f1e1b740bb8479081e063c2274129836e00f41ff83450f061e3c36e80010a16065494d81771806103c36591bb16ce50a45c6404f88f2103c1a9400d809e142c0ca800125360ffc0db803d02ee089400381b10252) (ReplayFast.packedGroup 6 0x1ad45e18c4b05ea0ba465285c712d1312e14689e914122022624ca2f00de2712623ca2312a60bbc4e04c4582460aa2504d2c114112f0e5e18a7292cf006417b896688df20cc7dd811b08dd310e9e08c41841a23d261fc437121130f643f841c987711c42568474987340d42104c078e12301a61bd0a90a6512ce205840709662012614c39507122bae6b182671e692086614836e87ef2ff4096882e83c720840f183f6953b10dc9b8445d953a2b321fbc45d1e660fdc6b04ab98a8a08e42ad8aea813738a47338f0d01363c6248dcab9123610c45524c359a82367a469c43507de234a619cd9304ce3d92618cb8b0e1130be6c382671ebd30b62148a388ed3173c3b44c2b8a5240ec0a24c29a012138a613c285184b178c9b04269817a09a2611c41f0de2176c92d44b188ea12c42384c2180822f540684c1f8d5e0a5206ac0d516e64f1260ec1cf0261306e31e84e685a70b4c9614c198246447a60bc6cd161d26fe28f9078929f29144a78a45137e0bcc4964c15824600b22bac5d50ae9304e3568294981f12e449a4c0d835a303235fc9c5127a2804502899913fe1b5c10086be929f0bec4a74c0d89c2076a605c9c105f224ca604cac90799301e23884750d4a12b49294c05a6ba048e091811f026128c65228c05138215ec5184c058afe4fc253aca7525fe27cc2bc89f4896312c42304c0395920f4a4b3c2e912cd276600c82eb13b1300617d895897bf1a045928bde959316bc5644bff89ba44b25fed2b913150636096818c97f74f243784bf9948650744844bf590d20f2a5f9c2d915dd2fc608d9376929f0bc44a746bf825a1afa5eecbdd0e612f6e01f8bda97df444453d4beda5860e7a5f5c5290a4214c4355465d8cba42825f4c5290a42167a5f3c2cb17cb4c6c3844bc3978625ea5f0c65d0cbe2b4c1dd837097bf0e743784bdda2223e5a5edc037007633f25ecc90f151610c454a4bb78e62101a56dc40715b6102a1cdc52b073520be4d1882f135929a62188a68912f280444b89f894ef21fc2114a7593ca29dc2bd8a748b4f40240da4339a14a0ce22c5c01b0b4d07f612281fc81cb03942c546158a621852309c613176d1a8634b86a087d710041f547d5873a1f52471c16b11c5036e10180da8be71b642f94bd78cbe4b4254ec42b2276260c24b8a9c97ab004c7cd4a7b87ae29ea4efc3af1e5e36541f88f589227277c1f7891293bf3b8c1ec8eec87e70fcc4ef4b35917a2cd25e9c2cb232a11c25e8c0a701560ada5e7c47108ea13842304bcd969a45ba5bfcb7f080d2f2620383d5178f13742054b458c620b2a472c01311c929e641b84df08ce12f2532cb45040e0b7a476c9a3099e2a1a1f9c8ed07da0fcc7694a4b89f612c4238488da65a22324fbc3851d8d23b67768ecb07f23ba242dc8ed26ca216a4efcefd1d9e0fbc77448d5910e2cb23cccecd1db2353c77b8ee70f323b823a4c58d0e9223524e1c0230366450a0cbc9c313ee273c4ef819713e904f609e8198945728ac53b8a6514f2065c5254bc593aa28144e28a03032e2782573cae7150d2f0e24a8a8e978314c42da8b53026d2cd64318b34977f11b40908b62907b20f423a44af895e11c25dec52502ce4a6c0cd46b98d7204da5ddc04523a12ee605685b8976f0c441524bb5815a0f3a5d9c5a9045d2c762ca853a90974eec122884a8f431e842fc48798d8e2c720a5c14b027a00b20d7c1af10f12ec61618b1a975f48048534bad8dca077c82b4bab8472387a5d4c6330bf12e9e7fb8cbc974b115c989802d078614ea5d1cef5048a330a5cfc241046a328231fc63f173d2e860da822c973f42ac43146618a5214c43308176973b138c57e4ac5867a045a2d9cac50bf112de09b8381096e16ca5cdc1f30162217a5b8cb7306e11c3e5b98b2c834f088438740e781924dec84b810b01ce069a51dd0c71f65220e0fd8a3a899727fc26589988ddb3fa486d437d899e2662198c6ed0662220c784837f1e590cc69e9837d066128464f28b71142116062a1858088af05ac22b4b999c2608e47684b97846a38f25cac5d927912e4618c832a971f01840b38370971b00b45c5c119024211c2429c25b01561edc958444390a60fc42214b87807e156c5c34b8984c6099c6964b87847226a235ec6bd0dd92e161318e7297070b1491d4581a5c216025c0c66f1cfd2dfe1ea84b508152cb659688848fd30e342d6c551046e4afa08ac6cb081e045204dc5ad0136103c3f486ca96fb098c7274b799cbe2dde1318f2496eb098c6544b71842e292a2d9c5b30d392dbe42e802d0232066235ec6bd06fa0e246ab4b6d9da635141328e4a964740a459185a096d32d645b3c24100412d961208cec96c34f6c9c74b5f84ce3b4a5aecd4b16b7099c7764ab384ae2acc2094b59a77a099c1318d2096af3f2c77b4b5582ce198241ec83d08e12d4e2b28660969b0ae415d8dec96970ea45fb4b4595a60b8a56fc1f903312b6656f8ad8968702ac9544b41a2321c0a481c90300da27b259fc30d054a14c492c43399fb2404c19c4b3b8046095a59bc483026d2cd62dc853a96670a542cf4b318156097222bc45709151a5634c869511512cbe4f0868714092cb6022819c9657154c1aa8644867315a419c4b2986aa0e0423847a78f4e04da0d3c0e5034d1a162e18684964f0aec8e94b258d9a19f24c4c9891f69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c3ac820d12b208a431a82d70302061c106806d0452290c29c8597097e1b24579860b115221a42d8802103be0cdc4268235192112fe29c86770b22165c0c786950dfa21940068021097e24240108a4714821b5c2e188a71932074c4cf44bf850e041425f8769183121362d4909e8ed3427c00e84be845308a416b475992b21cb61778a268b77119c7d342d780da166c106895905ae083403686351486291c2e1872d11c616ea396c6770b223324652806b12120a1c81b86ada13e4ccc2d4860b03bd0b5e106806d12b21a042cc867d0d862c9416c85771486191c513815b05ae0ca44cf86ad121201ac05b8c8711b2034a356c2870a0e283c125876885af056c5218a470dae170c16b8a0f050e16ee484806b19910b5e2e782170bda16ec16b459ba802166432a806fa1c63272036c59b138a01b42cd93c100de1ab4624872d051a240a396c06d0d5a302c2cd93c100de168c3968941127e15e415d8f668e5b1ab4036859b13ad1ab6036859b00de312a2cdc06d041a23d45228c0118a50e5e1208cea839301ac486406f80da01bc9e081c913d228cc37193b70d82421460985a080df01b40e4806f1816083447a8c5f0d821acc842406f80da0724629902910b6118c2458c9d0b46505436090850aa617dc35686b880db0e5c4e28397127a01bc0368397164a1b0c17582d913a90e5e037806d0453083459286c312b20bbc16c8a2680df01bc0368229072e2714036806f045231041cbc96916e908a61cb89c5072e01bc0368229161a1d62114c8bd04510e5e2a9867700de01b45ba88bd048208345d0858d18b2181c29d8ac90b6a2272037ca2f13d201b417a897480db166c39693b70b361b8c396806f19860e5c3618943125a01b447e828d166501be3718cc327422e8c1068569109a01ba396c59b0e5a27a24a1c6e31016318436189079df24fe416c82bf049e0a9c08d8dd68e5b1b8c66193a1174608342b489530b3e01ac14689068b371cb42cd89430e5a0e5c9e1459b8e5a166c3618681188e12541068a3d0ca645741488a3e8b371cb40e48397193a08344ac8495147a118c24541c98392166c6348c6d18d6310c5198c5f993a317c14492c31eed31b66358c690b36310c9db4c6b8b3631ac605cc0b003225dc17b895298d7166c6218c5313d1122e7d38f490912122c2b892da98d3166c36081c9210a154c633cc1f0b41166e2cd872d8e5a27a2632cc6304ce098c11b84ed0fbe37f2631c28b04ce1f7c64346bf87220ddc65f459b8392166c1cb93b70392166c9cf839798c21afc1cb820d174131862a9880b18b7063c5becef704ce098c6a787df1ca51afe35f8397917a16342fb844f05160e5c444cb7d1dd91afe2a987c70b3e063c2b386770c3224f424a89fb0c6a44fc35f831d2011166e0e4859b11121cb45bacc5b16ea3274319901f05b23d247bb4b7598be22f42a9858d18b2181c29d800d16ca083403786a891132224396859a9113166c444896996ea134433f865312d12dd62688414911307242cd8c5b117a19dc630806f1742163462c860711120034564889d96ea22741854b75994a327c1c48b7498b319dc1484ba197423162630c20d0b35317e5cf8241048633ac2a98b4698b70a341068ba111c631662a9859f0ad232925d0ca430b8618d452348e3993a407c26882871741166e4f489c5188207242cd88e30eb31d6449e4c578b8617ba3acc75900da24023acc55310160ae4157818f06aa325c65b83111635166e0e4828d0eb2270449982eb139a134432a85530f8e08f42cf81370ad2166a3acc9c518ae07222cdc7590622166a471c1c913d2271462088bd138a08a649e86770aa6125417589fb13aa18ac47182a11f6a4ba4114886920662c7c2cf4c57961a310649e82eb09a22752586c28d0aa6167c2b3830a839307245868c4b1882314e3718ba320b64e82620c1c9161a31046254c51a5e601c42be8cc698974f0477c8ef72782099c6a78c4b253e375c15f89c498970a342d18ee71dea4edc2f589ea920724f417c890298930aec6774b0d83922c3400c8c47841a2562605cc0b13d92c360e48a33938a289649e89d785f2280a0e4c1c913ae330c3408b250d863bdc512828d05b2098c1338e531a9e2cfc9fc8c48944b1b8c59949d783921b0c35a89d7161a311c625890712a628cc0358a24989701bc6658cc519921a8c5234c47841a2c364f486c30d6a24f44808a0500da28924ebc6c30d6a07244eb8a2f138a0a344ac8a3f80e2290c8418a46944b332c66286a31991275e10689e9128724f424a88b713f507264a181c90d02275c4e28b6504822e7c1318267195a32344edc27323b6004458649d7841a274e3618b2505b224f417589d492872c943618943138a19f416c8653188e25a64ac849505de28924a1cb250d8619f416c8653082a27a449e849505d6274a20ac2f505d2258a0e4c6c303921ad459286810d86105416c8287206e2e7c4e24415851a2c94361934305b208341a7c34f05d6250a1a7c9d70b86276a0e4c6c3164a1a0414686b5039219f416c82870ca6311c81b8a43138a32942e18415092a28fa0e4c681051a08f459286c30d6a19f416c82870ca640dc62581c905ea0ba465289650b8625a20e4c47508d611bc08e8461257607245ce83b9069e0abc15d8eac98971a043618287164a0b6481b867d0ca6) (ReplayFast.packedGroup 6 0x61c17783730c7a198c1568ae319aa33cc2a6836188f608161618cb883e30dcc31e8663055a33247818ed302fe4eac6ed817b8bfe0b0c74a40c78e122fc41654061874e4f0202ec05d127a4f449c0800d064e28045018a050b86081433682f3030e2b8c4ea85bb19e50176006921b127a003402e836113d101760638a0100ba27c42e2893d030e0dcc00682ad0f52335202ec0c7127a061c006805d12020f5c1b98a010c7a139c21586c3164a266444b817b13fe01840c2c5c30dae229a0bdc4dd094d01762c88577018e24f40c081871402003402e865326fe28142e1867d0592326202ec00d00ba018650288d926fd01761d0893d02f606142e186d703e227e41b885cd00ba01842f687ff050e04c44dd819f235d07c600683a1127a07c4571442b855a474c66740c7801a486c063800d13d224f41b0c495045227ea0f8c88703e108a63298472818f280406380f7045227c42e2872f1dd908a60638887127a03dc2c885970452330444b828f08420eec432422987ae0dcc00682ad23a603dc7658dcf112e03e414784211a8a0c941de90f8818f280406389f10b8a0dcc0068205855a1ea476940c786e6003415683d7018e474c65e40c7818e00320b8c2872585031e1d0893d07ae24044438373055a474c6e781f1040a384c1378f4900c6410c5b680c702e108169cd8ed283e3235c326835f077a062e0aa8b1682730a24073c2a1206d0036006806d988e24f2006c229001a01b400c80e7023b0be44e240e780da003400c8a0280db01b4073828d001a17dc77b826304ce394c6a7929f023a27144ed93a0823b375c15f875b1df2093c3208841210901b6073800d00da00649e889c505ce040614482a080db039c0368595051a22f4006885102020474106890900d6186c51c85f7085633241458a3518c6099c09b86b9190e0e842db929f0906100c23884f3135504760738101001a0a34428806d0b2a22f44e28a031202186c4fc842b13e20e8408e84f31116436435a929f0c5e11b44318b36823b187414689010f4a16542bb88bd07420d6c4fc80dd023a197c4c48fb526220d8415486990521047650286d5051a4bec4ea8bc5065e056c8a3868d103227fc0f881a3063a2662080c28d198205fc6ea8eed253e099c6a540e78272256409c8a4300da0e9c08e800d0032039c37190552741039e0068367023a006409c806d109e039c080818b040a28d42e29144840b186c279846d21b2100c22980c307a9062e006818a82032914484806b040a040414793fb1471039e1848019148e216c6528cc9091601ac0bf844508a624246ed8a4108ca1a1477e899f01ce22fa0c5c367050e0ca4082831f04b22d6209cc20d023904160828138823b27140068a25023a00340c5434f8bd63bda0c5c6e3138a280c49e8a010db20d3c1948999025a080418f89e108de062c4fd8bd71f6a2624988933707fd062e0d08201025a057478a818b20560ad438a826124a911be6eb89c513aa192c0ad86730c32446c9fc434f94021294502411d845200344e28a2502390cee15d8f6285cf0b9c4a082ed125d0b9e17c89d8823b003408e42c79e060afc15a8ddb254e3a5208ec2c7023a0b5660f8fe6823b4f44163839b05aa280c08e8a0085ab3ed44c492f4823b1b6441b89ff13aa192c08e85cb22a20b5208ec9d505ce17144f884f3063e11bc235847513c20474149881104ce34c2173cf03063e0ad42248e94858f41ec500861d140a170c781400d801a08a61d3806c82f318cca04400d845227140bc800d00da08a419d863500da08a40068179067624f433b8599069e4cb417382b9055e0b1a173c677265a165c2cc85910d922bcc30588a910d216c473f828f020a166c17383371102282457142c78b22063c22786950a72098c6da82c71c8914e657182c71d750d3e1a78ae3055e3dec75d433b8b321b0c59282d906760c7c22482af05763af219dc34f268505e6006806d0b3208a4661803302f20cec3318ef90a9e084c39c87e10a721a7c3134539938e2724252c5c31ded05e60bc833b96fa3bdc0c7826704c6353c72980a305af09dc9a441798d862c94483400d845227140bc8229001a18d44e9400d82f201b411489d3127a061c2c88599110e280450285c315c60abc08b8cb9001a0cdc010417982f218d4114806d0b32280449e81790cee16442cb8a050b8633240bf8ddb08d23bf44438467022e3bc456488df094a3b8a0bcc229127a08a44e2806d0b2e19f41148653110e224432786c3164a0b6429c817f02f223644f885990aee28044ea89fb0b8a191c2f782d70675191e3fc8767268e0b5618f89e082f32c9436182d90a72060c0bf8179045219f43298a0500da165c44388910c9e191c3618b2505b216642bb8a0113aa1b5c2e186ad18ae1fe43b382d5113b0ad477746ad8b3228042c8857705ae27e444b85cd050e17b41d089bb0ffe0dc48d7819f00010b5e2cc859705ae1cbc4f883bb20cd0b5e1e484bf1ff20eec5dd8dda845301b416b822900da1ab45cf88e3113a40da471c22900da1ab45cf85910b32195433e859b051e227613986a996ca0904354485b94861da62e18a468d5b16442cc93a10d5a40dc13982c08d5b11fc62d827b051e166e32a82870d5914e666582b5057e32cc50d8c92897f21fc326422980da166c036822905af13440374229841a)) (q (ReplayFast.packedGroup 6 0x101c3ed91b8820311cc02e84a1051a003408081432782056c145925901462fdc0e3415b962607244ba415586362f4a0a1c10108e601743d285f7051a22f400685950b1e14ec12783810596054c5fb80d3208a027c05284030742131c26e82d309b64ba414288790d724cc42738b1f02b20692080c47300ba17dc250828d001a14a4a0a84a702ee04dc1d0829b028604045e941438942505402e800d051a17dc23984a702ee04dc2da83a10a520a6c1b1869715921e9445e814302a6055401680d3013e056c201814525d2131c232848d02b2139c0d2c9d513c224044dd89ff1332036e19781a501b5139e6328ca48537136c1658bd3053620f226dc15317ee20945b844a7a82a14c429085290bee0a3400686c7094a2cd405183a104de129c241874b08e1129e0518531001a4f445e08ba703de244c8dc870909ce43e2252c5310a4214a414684a5094d11ce02e8b590bee128426684732782136c09b8315100e01a226dd0292782136c5ac447396b217dc45e85950b1e14ec127838108e6185c1448b0088e72d6445e83b315a611cc9e844cd80ba2d745ac84a1051a16dc2da840716c20a4426689f109b7197c239c47300d1133656691b901764bb2250c00d0c7a0174340867d0c9e2c9436182d9001a22f43a485930b1a1284254c28d094a0b2c25385b9061a2f4a253c8c108e91296146815302aa2fdc069809307862cd2250c05d0d02166433e8653092a193c2c9858d16d2411c20387db178512564f4893d092a27ea23dc28904ad11ce13985e888df257c17889768557006c0dc85a8823f0b2c5a282ab002a008c08f895d0199116656982e083070b2c59286c3064a2fcc02d805f104a2574187824f030510ae1618af317e61ee457d40df81be127a1f0cca506c308d4120826719050846888828e841f150c2a48efe840b154c2ce41f19152070e2d885b5031d070690d800c80d301a465241919602469c7ce8f7d026e0b7454c418385b203be09182aa818f0a1c035d2c3074101a613384ec80bb0174006806900d603bc0c1898b131a15ec19380c7048233c20c1c2fb030e2adc1938abb0b86090c67840ef80d60174006818301de0c9c063417b8636095a077c47b00ba01ac0c18069074e314497985c3150d01ae034806b0aa60f842d140c79316170c4c7406b80d20174035898b131a11ec4c785c3018e19b41208cf2818f0174035898b08f6263c2e18ca500d2263436c85a306e60e6c1b38577001a3b4c0f887830f121e3c3e0849d08ee03bc23882cb08ea031c90884ad122625ea077c98b131e170c095815502a624940bd831b12da201c34380ef16b239640f384cd233225247718287014a03320c4c27301cd056e073848b04e611945ac8071814a100a035c47b0aee01a402e800d00d60bec0c38181064a2adc4d78abb02f6170c038815e80d711ec03485a306120d9c02e800d02b601ac0c883a082b7057c0c48263038e4082035c3a106c60d6c095815502a6050c161802d1f6a3d246528c9f1ff64ad418d80e51236170c48b89ad14da2ac452e806b099a056c2544191a6c606442e18ca52586018c821826f08422d640af80a5008a2c5a0c8cabb092e2aba0c4c15f04ce098c56c9259204101a600680692435060e77f82451991057e571914481df1b5c2e1868703ce20ac4a48203050e23ea034c47b00d2263c4c585c301de20244ba40ef801a18f40af847b00d2263c4c5866300ba16440c1898f0b86003431e8ca505962c94361867d049e19545f98b45206e4b6c07781308307262c2e1857700ba00340958153124a05ec120807082f71b5c2e180bd099e064439287270fca20a487a85ec82bf11ec034898f1316170c331800d0c7a33240af897507223b4a0afc37309421f043c481f080d30174006863d0d862c940af832700d20bbc0e0863d0d862c9403482ef085606040c3866303060f5c2e18c9900e30ab46798cd511e617fc10240698c7a01a445b818880d3198c31e818307ae0ab403491450b862a1c0388ccb197a324c239803d02f501a6331863d03060f5c15680690b862a1c0388ccb197a083c239817ba0de0d2a034ccc900e201a40bd41839ff6060c0c382ef15c633cc1088cd510120d820c1ccc900e2060c0bf8a8314e62a1c6ed86d702a6268c476882b0636299a0c4cb111505057e006863d164a1b0c02e818908f611bc0af82ef03830b6452e415f8c7a2c940af867d1652194c063415f983626b4100863d164a1b0c095814302aa070426384dd1562068c0e187230e321d9c33e82d90ca6297452c8aab02be136c10b8917050e28720e0c8e9080611ac1d0840b014a00b41b1835f03822cf422c88a888f70c9c0064189801a0c9c0c444738c4e14543104189801a01740c4846f9ff60dcc31e866308de061c1778ae319e6084466a8361855a0d82237cffb06e63324034817f1bb605ee78182ad1da605ec7c94189801a18f445b818883e33324781927f1da50626006863d164a1b0c02e81f10b860624177842b85b229820c4c00d00ba07c42e185bf0c7a2c940c484710702031a0c4c00d183626c4557815d11e216442cb863d0cc60ab40a18155031221940e0c531077e16dc2308b591afa11aa0c4c3a1025608041eb8373080e100c0598465098e13741698ab5174e068c1a181c10f121c8c3f087190c4e38740c441f183e2) (ReplayFast.packedGroup 6 0x1a0431b821d06c611ca10ec84b19863bd477b8e191d9a156c50483d70ed900ce006805d00e20e5c0198b9f023e20241568c890a964e54133873b1abe1e2c22a8fc68067003402e8071072e0ab45cf803319da11ec6684033801a01c402e839708e60dcc5f48b9f055a00cc4048263272a11f473187351c4a489492c873f009609ac186821d059e3a8223ec2ad173e11ee22a89fc88e72e7c156847319da334422a91d288e70ab42398f2f1c4a152c131804b2736398c8e180f701462fdc6f04473973e0ab42a891d307ae115471b8faf0f3a03dc43a845d83a6034a22ac3d7064e2822220c2ad23a50e5e1568cc31dee3b342208b571c32330c9d0839688831b8c1b9837b0b3e159c76c4397a3a64e6c1eb83f901ee4a94779436995a60b920e4d2e906d249bc2b782e481c7296c73e40c7818e038a0a1c14304c64e720a1ccad1cfa0e6473740e380ba0c2c1d3836313d1031e03885a306e6017400682ad018e39fc0a180e3173e047e73f82ad063640d443591d31e5e099c6af40e3a6463b349d091d2818f01c42d1837306ce017400682ad01c603dc08f80c702ef05dc6768e371e5e11f47ac417784c6380c9cd8cac823f0a1c91240e3801a017403881770b460dcc15680e3064a034c1eb86a9023d038e1b380e28383178c0e4417786ce0b04071c31b24b101c600680712436070402e800d01c6036c73f40e380e2003445e87490b2616340e0805d055a277c29880e31cfe2e7c0bb41c1872e0704038439780e222f4006858d0b261d242fb85310c7a1b0c16c84a886c74d5c1b18ceb071633421b1c399071a3cb20c4c18912650cbe17782fb149d08b617989ce80e30174006807101b608b473f430b9746090c1cb422d845a0034038828d05120c94412829ba76217e2116c00d00e20a341448325104a427a0afcf5904c639ba08fd1d3113501c602e800d00e2047c1568325045a212c0af828d053620e20afc84b051a179c47f8997016e364c68c815f19190a6e790863a81c73b347e680e2845b0a24a0a823b1cfd07260798284823f003402e8071023e0ab4146832501a60f5c0718b9f104a17e42eb9265034b3ddc4f44189939a0bcc4f6411f855a0a3419280d307ae038c5cf85f7063604e436088250ace0dbc90285a125d22dcc2a990f9023d04e618589e881c7330c9d08ecd23a60e347734071874e0e842c7859500ba00341568139173e01c407189df1cfe0724298817681c70c942c785f7051a034c41280e306e22dcc06690f9002a2f9a071c325051216541ad831b127a0a3497d918f25d2034c39985f7117a2f4c95a90f9014a0ea443c815905221a0c07182f31405038e4e889cb136e265452480e280e3163c2ca85f700ba0d5403889df1cfe05de35589f080e30a34006832506e6034c1eb805d001a0ab4038893d23a621bc668413999864e84019813882bf1514922855b237904e61b98ef71dce4e5439d878b20023b32080c2ef14a5036e139831b0321017606d805d09421baa030c2cb0636465202ec00d00c2122c06d805d117a1154321886301b617e402e406181b6128464e806081cf301c2dc40db8202154c250805d0bee0d5406d80e70271050e13991db003605ea09cd0290b1e4f445b490470285039e080855300ba0a3445e85f706aa128406d90290b1e14ec07392af074222f40319043258603cc2108ac917c20b7460e80d281cf04042a9805d051a22f42fb83550942036c814858f0a76003409c815f03de039c16482c505c22c3c4608b63064a0efc06940e78512039a0afd3d1194a2f0416941398942036c9e8805d0202154c14688bd0bee0d54814858f0a76003409c81ef02be0b2416282e1161e23045b183f3077e46e20afd3d1194a327c814800d208e0e845d383ef2372100c27a882506e210840734139994a17dc1aa8b5318ca0a4206dc13901b601742fb81010aa6128445e93c1282a062482d8ca518ca1ae209cc05d0272036c080855300ba22f42fb83550b1e14ec26684a125d2069482384070fb627c40bb8a9681b701742fb81010aa6128414688bd01b64f04a0a905b0b422c8c64f83b30d72159c0fc8423227e122440d84630806029440240db80ba0a24080855300ba0a3445e85f706aa163c29d83730942003419280d30d420e842208071065e036c073c31b231d036e2008463098e1a8415080e70aa622f411685b910f21a6424681590536036c0af826320410cbe201846d09062b2214dcca5080231942dc422d855a08b414d893c80e3034c234807121f10a6e0c381810f52325206dc92f11ee24ac498892101b624ea116cca502ee26340c3829a82ef0bec178896282b711748dc41018202128402e815b02ee4f04a0a902905124894073832e82ef056c02e828d001a05dc1928289208a071c8c7417780ba1284080815b045a003414480e7065e05dc1b982ad140619b43d48cd6865f3294169c241053708d41318c9a845b163c2ca85f7051a22f4006829b049e14ec11680a317820a6423d429b8596136c1d0422d851a0034116869905360e82116c4a50b71056e080815b031312849e0902916d206241f0415b80ba0404006815b034a0726144823a82b704040ad85b50349056e08084a102b606942db805d080e0404148865f0b1e0a2411683e10fb627c20d2c02116d205de0c3893c82b74f445b385b70287))) (q (q (ReplayFast.packedGroup 6 0x330c14b8ecc858f27544e282eb12790b063a28c3d01e20dba060c317018106960d2834a85570754858429786f63b62145cbb71cfd09560fc8b9a844b12e4607895505ee25fa10ec45b24e107261a383e5135105360a68967129d06967de85c88287050c4f84177a7223b4a0b1c6bf13ee32f20a6c2e7129d050e3e689008273244c7698ec91d95042e00e82aa81c723fc05b899681870bc44b040c18b6a1a7203cc1b5176501a69c68d50801b1444006405d8ae60722019c89d1d1d003600690bd00d200340ce805d00661a047ec8f7b0fe2407c80982c90cfe194403c8319018101e631a82c90656082408b825510e101a6034828f00ba00cc3408635001a017401986331fde404c7ec901f052e0a140a6819c806700348098fd900f20a1c57b80c31fd200cc50180f700ba00cc07182c1028605dc1d382ed1399038e02e8033021501e6061800d1fd23f64034828f00f222f4006819b02c63fbc02e8033021604e450182c1118e098c07141398d5e21ec577828480f300cc50180c3001a3fa402e803300f2042c73f407980d20a3c45e800d00f2178c3874079801a0674019805d1fd201a4085889700f20cac1648f5a80f300cc44b800d00ba0c6c7ad819b02c63fa44df8371074601e2085c3a721b5030e006820901863fbc0ce803300d23f640cd816302160a3c09c814d063e30e209cc139140505360a7814d159e0caa09cc209029e053443889c5159e02bc1958139140227544fc89e113fe1b6455641398d1e29e2072c0e51389030e0518b2c818318d4195406980ba2ea4006819b02c601a203ccfe903361bb493781a480d301740198fe90f420e9437681a480bb01a4060800d1fde01e409c810b001a030403c819b02ce01747f7819d2026074c061833900de108a061c00d00ba030c9c382d2818700cc00680c100d201e409c80c311a904e67f7828f0bc6066c3cd828480f301e400687f10336059c1b28033027201e400687f10336059c1b283a080f301a4060805d001a3fbc45e828f1fb2066c0b1940f028a0a145928563022d01a603c806900190356104844e80f303540068033202601e400680c1033601741478273041208740ce40d59fd20032060c00d1fd20034019805d0b32404c03cc06f027101a63f8819d1fde0894085405d80d2168c1b3800d033a00cc7ec805d0182158c995853d0aa6035407b82870bca0e8420b85a306e60e6c0ba814f138a01e4072c9d505da280a03cc28b058e4e44489807881ab01a4060800d0336058c7f485a3051e30941d040c180d200347ec819b02c6503c02e8fef050a0a3c0ce8119061200cc08580c1008a2cb407280d50736053c16a82a7138a2284131833b058d0176006819b02c601a42d183671fde0674112805d0ac609dc14790910bc90c2e580813680bb01a4006819d0336058c7f7822502160a3c7ec940f07363fa45a98119006604dc895831506c2104402e8b5d029e0b5497389c480d300348098fe900d201bc0198138823f27b44e682ed138101a603485f7001a06740a4800d033605847f48fd90b2a163c14688bd033a00cc8098901029e053441989c5023e2d640108d270d8a03e42138355186a2c5419590d903d60fbc18544278a76060e5a98ac8823f22f40b1887116e62e3c1d04069801a01a43608fd91fd20a245a98b01052101a62ca858f051a22f42fb800d0066404c7ec8fe905122f0408f8b010e624894981853b06360c7418f838106aa1314203858700d224044e28183061727d417689ce830702ec26588c280d32d745b089f0806700cc00690131fb201a480f8297193901a6006819d029201a2037c56715f901a6006819b02c63f64a0781f91fd2005c0379013194a060c146806916d22cb406180a5193e10ac213830b064e1462215c64d083e158c57e430b841a208a034c19b02c63f64a07819d194a07e41128068830700340cd81631fb2503c0ce81f90066005c037814f10e2060c5b480d3014a0c2c147828506732c942a987c68617164c2fb858d0fb2219419586990b71060e00680170336058c0ce8871029a053c7ec940f03f200cc0379045015e060c1478acf0656457446c848715f2206c64f41838bee0a240c18c9f080e206a019c03300de00347f4819d08560c2a019c06f0b4600340ce8fe905120ce4019842b829e083443643e188ca102a169c59705a508762c8859704390b4e0cd81631fb2503c2c885991fd20674596821d051e0b4c298886485a7029425f8688843b058c0fc886510e21774039c253050901be039800d1fb201ba039c00d0336058c0fc8fd9033a0874a078ca502ea01cc1f0822505a501ce1b98073174d0e5e5808363826e0a542f24073994a03dc0858c9f044a0fbc145807300964e9a10ec00d043a3fa47ec819b02c6503c0ce828f002e07e4438836107410b5616a907a86c3159c1b88c25084202bc142421d8336058c7f482890b1e17dc0c1868880d30d840344183802e066c0fc87450e621c3c5b4411f97820962063c5e315f203cc7d04071884603c484f405d851e444444b4033973e4e82006c05d001a00cc06d80c7023e0b04340863700e20c2c16483a706c624cc4f589ef0b862b8a08fc00d0066036c02e8e7f001a00cc063863d0d862c942158182806701740068033043a212c08f8a7d04ce4e7210ec05d00e2031c3318033001a) (ReplayFast.packedGroup 6 0x1cc4342881303d60d0c3c187b113fa08d436a8a7f1c66099c68b46d59a1e383c1328dfa8da3101c3988b588d8b4ac45f483d48d5301ec0838109186d1a76234840a8673041c146842324f6158c2ed8339010601f432e85532656144434e88ad00591a7601481168d3733dc1318d088cbb041c041807d051a2f7c1848b8c8673041c211828d0672168a313c091001915ae00a801d0119157602980f48a6f080c241410580f604121fbc07b051a0fda06bc56b01ad14be7b182671b15030612780c1026d149e2ad822282c3099c717413d82c204f228cc2df0cba417a27bcb310509138e271836e89d74ee455b44cd8d5227c2043c0ad010e157225dca770d750f165ac82430d290d9661c8416840f15447fa4063840e018c01641e99caa098c77e413f84c639da043c4bb07a5020601081eb07261a5203dc4cd02120a3409f88b509ea13347df808700f6082436a407b827e052460688b509ea13dc0cc816502c213347df810700f60204314808702ea0a3418e8325050e136c8bb882103d2168c11e8be9179e1a7414a811683d34ecc198851906ca118c573863301da1aec3b181e91bd641f47a943658d020d941e28a2a899b42f409f44c3a0ae429c3078bac827f04fc1e0c10900190d965228a31144628b44e08a0d10da2afc374433da19626e2115c4dd0782102209fc511027d069e8ae863510861b3441b8128827f003404081a70456059429b86e5027e0662115c287001a021c040807b034e0a340838131056e1edc0b084eb0a4e08ac26687310daa14bc11e87d514ee108c2a98b24845704c40b087b7045649bc35d862704122c043988a7b09860cf45f4829504b2045c18d8bcd14690cf634086330c6a18e4231833d06ca0cca313c1610daa1b142978be9079a30ec31e863526ba1a6c195452f8d02407c31e863526ba2e42293c1a7001a041c09887b7050e021c040828d080e1cc4313908d10ba14bc293801715fa167c43e86b98d2a1ae46934627850e101c398800d00f602040d38107056e1edc098816109d608ac043828d24de1bac01283c30c4e08f4384863d0c721f1c342828d01ee2d6469388230da20ba45264685902639fc1bb81ea8c4f1a043198ac489d7069c0068107026205843db82b700f60a1c1158087010205d414685a309d6189c26687310daa21741e38bbf06661acc34f86b110860c9c5ce921106621a1443683c514e5189e2d1926f06621aec376869714f607a453a862689d7041c09887b7050e021c040828d080e1cc4376908d09d62172376c5a30d2a2d6473f8d270cde4d7a375c85d0a6a2f2236dc9e927be2a1235fc02103d60dec409413f827e21da0d3c511034d1ae61bf838b11cd06be11a8e26834f1ae435f9097010e07d40f9828d050e2a6436a81af034e0caa36ac01710fa487469341a783ea07cc1438a99212e1afc043808100f60a3436a85a317d245740d386cd0e8a1aec69346d589e2425c0f981f5050e2a6435f808700f60a341ab8871015a1f6c53a86948d7f425c86c832b115a06ba35cc1f322f112d625a8bb488fb13ec23e44ed83d61a54010881309da2032356d09b050a07049aa44c389862efa355c85d10e20662350d05716722992275c4eb1cfd1a0e3418e1a8cb74834946865b20350e1e34a8021070e204a34bc30d15964c0a2f9c6a1146912f654b85f3151509768af903504ba1a5c25e442d94ba10b452a46a9a79627a2350cc2d14851a565c48cb08d1b171c1344689970a3d7a342c77714623d9c6f7906b1d711a0e11a8e38835f06cc0d7406ba14a01aa1e2c3c511a6499a339c88b27c5195e1318d2e8c8f09d4567464382524c0423046418ade0dc231dd1190cad18de6c582bf1a0107a674e8e231e4607a46ef46279d6215046f4462589e611d2310c0b71369124e008801d06bd109e21384930d71187622793f6846706d4119461b94d229b21bec37d1409185e5e8887084ff09fc549461183f21b6c0cc46018db21b5c4da45bb912219fc2c888648b6b09540ee45b186f216ea241c6d70b6908768d2848281d7138410e407381d601ca141c5b1050517be10589808bd3131c0f145dfa61a214a2e4c203202d16fe36688788b77091430045b5886223e22d3c5e3090e0d7e1af80ec889f07cc0fc844e8b3702dc4cf458785ae04da29ec151028200b229cc43723710b8e12a82e28a43280c4ea82f312790a0e141930c8a3b14ac32c933289db1bdc3c144e7810a01fc01644db82460a8a266c745083e177c1b7448b891628ba078c421258603c2262c1df03b512fe46487448973232421144a997e22f92253c1cd03f5129600a92e28943156c2a190308927184424440ed81da108a245ca43087224221b2c22106c9121e01680ed15fd120e45e91df076111f6235847308c104ce389813288f70ecc88b4473a6da11d2078c41f083a03c49d8442988522f6222dcf7b1f7611b222ac8fb130610c44c54429953a2444214891681db03b444f444f8162215a117c5a7045d10ae0fc8a76884f1b1c36686b8882f44447a481c087cb07047a48af8874f28d461f8a42874b1c0c7a4839e8747073480a43658dfa13121b0c90f016e26921a5ca9709262a3a19dc5c70c490c5e56990a6862b029c28e42e784c636c216ac0cb018a2172169c3a921f10a5e08d83fe845b27d41168934834b1a8c0d2416382c6)) (q (ReplayFast.packedGroup 6 0x3b0c1e68e11015632ec1cc804b0a8a023a055c0751d863acc05583951d7902ae055803f1d4902ae05583cd1c2201d4761855b0472151475987071a863b142f585850fde1cf425a8fb281573a9407b83cd1c2201d476185451d660e2c11b8cbb024a3ebc07c85ad055a350c1f680ab1d7d08de084871e824b37341e68e1100ea3b0c2a28cbb0096023e8e18e9680eb01d407b8ea5079a3844759808f19760e342a891cc81f30fc407c87e880eb0f34708808f1976012c11b83db1d663a942a8838d07b201d48e9812501f20ab40ba81051a85023e75283cd1c22023c11a8e96811f0f6c01483d907d24a043c1873f0dba010c75983cd1c2212ec75686cb240e3abc1358731011d12ee014839d27d10fa675983891d790f6675983ed07b20fc475f8eaf07d6350a1edc4bb19763a941e68e111b9a3acc1c683e907b512ee25d8029073a4fa4020871e89773ab47528dcd00763acc1e68e110aa20dd41a4878d0e7a3a5c11a91d6896f01042db92d2896b01041568e970fe64b646e6929f09132fdc242c09f056d116602b9246879b0f34139808e87d305fc75e43cd879a1c7a047c08f1d8904ee03d813b23010f5608282ad118a3a92082c1d3020a4a7a1e6c00d21422f2c8bb851f02ca1a82047c2631c910236046807b011d0f1e08381308767010496c83208447156c3cb86dd0dce1cf43f3822304260bb419f43979ba60acc746435d851a189a154c4c523c60aa219ccdff04c638a2199c04303310b8e70d82430d050a7e18d81b88493010c1248088851707d40d584f68493064c1f44221878a3c844f941d5821213f20d9c63d0d8506a63be8198834f196c58c416b88d2143a056c065001902ae0ea8104805300a41ce87d5051a168c9828553116d00a6083807b051a02b4014851104920d740b59119015608f45e18ee70dc612ea055c0ab02d6195433e8109015a09241ae8107015600a40d38b5d0b2e1444146862b0c7a29dc2f941a780fa02b4124835d010605ac08380ab053e00b42c8865502120ab40d3811703862b242da80b105c6429413d81b324c5069e055847f02d702b4124835d01561444014807b020e042414582ad067205ac5e1808300fa0e5c5c58883267200b40d482210a12069c19943978a2201ec5e18591022e070c5ac416b85160ab4056824906ba02ac288810700f60a349fb816b0c7607cc1cb85530c5629dc1d992b10d76086c3b143b38156194c056824906ba22a40e183b2872f22dc0554339805204245ab428b815a1444014810702120a341458b5917ba107c2f98b5c851702b4124835d015600a4083810905162d6403d828d050e0e5c18d88b715650c265af8d448517235c21142498052042477d40ab8052042477d80aa8477388c4078e28815700a42bb828d0476147c3c3802902122d6414685a300fa0c24041807b015a14448dc8457005a44644f88a95050e00a40838249015604c40ac828a84770a342d18083005202b4083810904760a342ce839b061229dc1b385a300f60a1c28891b9152a27c488c86cf20921bfc0ac81f3079a02c4124828b952e285452885cf276908ee146859d0aca4cac0848287061639fa014c0ad00f60424146802906720a2c2d18367044a0dcc143823b040e144407b89f103d6349c1a187850f560f1c206843c878f01ec14683d485170ce4056802906ba01ec08385110d862c941e388b71786020c03e8597171600b422c85bb17720a2a22cc0ab05150f1e19c807b020e0a1c1e386530caa0d8c54c8b8b26710f1e33e8339850e154c056802906ba041c084807b051a0ce42d1839b06ce1674995808314ee14442b283c72372123c98c86ff03e60f3418580b087ab2a5c17d8608878f0c2c1b143b38212020c4548ac90c390ce62888029015a04241468339072e01ec14689f10c7a349c2f982f50c110e5e33b81c3072d0d8e0848e7e8673154c056802906ba041c3158a76805302b4083810903c61f6c19c8553050e42941d9867725660d8c2118c230ac6176c01483c3a65a0b84305853a8053041c2a9828d0f8e176c03d8883005216ea1b1c677051a1c1456483628767154c146839b061216749958a770aca1c1409b4339850e01ec08487db03c602b4083828d214a0ce41cd83b30a220f0c0a68327064a1f421e1c2a1183230ec92843b38a220a3419c81090fb6078c2d189df086a19b405683b30cba0f1c15d8a45064e054c27d43b3867204244ef84350cda0a3427581090fb602b47cb8d268673042403d87db03c602b40838b250de212d45c5828b964a1b0c45b82d9110505ce8958586815b042420383390dd2122403e84b7051601ec0838109051a0ecc056836715ca0f54098802302e60a341b3839b21b21c242a9907b058a415422c40ad87660ce437484b709120a2c03d81070b22121401183c3015a045c44184a9107a2bca242c3390dd2122403e84b70106041c9348805005a063c5c543b386721ba4244807d096e020c24283b2896f14d401283d4891301ec14686c4890b165c2c88ba48767446419c86e9108e0a2c083828d06ce2b9409883b308c612141468367249201ec3128287279e042425b831b029a2d621d9c28d06ce0c2414584890766154c23846e989ba211a36acb091a991aa6592932a85170424143828b0d520424205846505860b2414390a5055a1b441eb8407040e) (q (ReplayFast.packedGroup 6 0x165c340413f827e3d8a158c5450aa23c8a141ca4505e2289a0d4c2cb038e465207ccdf9050603e40d4800c81f337cc6fc82b11bee377434082430cde281c2e28df31bba19bc1218de5069e37e481e855b01f236a21a7c03f1bc90ac600682b100b20d3c6f342b185620f246f2838d035237dc1b88d0b00820f3401f81a91bee179c4d48b870aae36a415888af21410f261468de5069e379c1e493e8879b0e2c6f6434f9bca06a46fb85450bce0de41c6834f26d10f260208d0b07e237b21c6c1a91bee090c6ee40f984c603e46dd437580ae0232028c2390a8a01421b8c2671bf10dae337839885630ac46fc434f8fda088e3c5918880a3014411186ca8563099c68582631b76028c94281d90082005c06882b108050c16144825a835306a40148df90563098c1338dbb096e342a0d4c1a9005210841478b07097637e4020828384ce342a0d4cde51bda0a0c0d442a195b63e5a0d4cdf91bca37b494d8de706ea0a846d480570ad2476c6dd82651a1606a45e542a19bba00fc2a883470f061cfc11a91d30b82099c13182ad055e0b346858dbb167e012a04ec04101390a0e1f78df884db0abc025425f921210bc51c4255a13607041b586ac84a33edc006422f82da0b7a110cb1902ce12341b686cd16e506c611090df00f622f40cc819d0c661a0480f808510ba0a3c33f81b10ca201cc08b422180f622f41108199033a021442e859121be4b6c2cb828f0c5608da110c19d15be16442cb90df0e0601ec45e807f010a2dbc33e864f046e0a3a10ac0850b3d083e03d88bd00820b5494b420b940a13244f84191917a086c442411d883a0a0c20f411584ea157205fd2d7080d020e1218b98807307cc54c402b801a005e0158017021200a41b98efb007235446a58d531a22351403ec5eb170d00e6084801716b2042400b8efb022a00ac03e808300520dcc1048191023a083c01c83470f1a1cf413380390052083c03d810701ee3bfc74a8e1f047246cc4528f03055a2b0408c843b08d200b40dd8efd012a02fa0c8c01702123bec015802906e60c2401c82671dfe387c5d587ae822b005c084810700fa020c08a821516b104767658ed30bd63b4208ac07b0212045400b8efb041600ac083807d010600a42038123005a08bc08e84210c9a0f24288863323723b9c0c89303044104761058107024600b4084811d06e207cc29480b1061a0a1c12c422f8106082c03e8107022a042401592e906b60474227830d020e03bc26d82c30c29047610581310e2e0474974864105c9047607791950a56183c2468370822b005c084810700fa020c08e82151ef2047401580170212041c03e8083005203dc1b9822f022a352a117c107042a03dc1338edd1dda387c77186cb081e1e4c3d6843c842b082c0578c14822b082c6a88d471aa634442f58123022a00b40578d4883df17ac5d54191869e3bd208ec01702122d62015c01702120a1c85081b516022d6200bc02b0052005c288921b09a204743968029002e01ec90d851112b2047603d8017005213440158511082900ae01480170a2201ec90d84d1058d005e03d8109050e041c03e808300520a3408e8017064e0ca40a6843b063e0b34296802b125624fc49689211262068412581910ea209b48658215126e306412f822f126a02f415c8cf683231dd4157830480570a1c03d828d00560bdc4a2895b12a2173c36c857b049608d4136874f0fea17b41338d2d0322346a00bc11d04a2005c03d828d13220a1c4a6899303ce25c418d802a83cf1b5c158401780f6047400b8511131d005e12882f700f6047400b831b0a22256200bc251023a0a1c0148255064a0bc403d801702120a1c083807d01060a340f3894b124e25bc4b2824b22aa22c40f78779130a1d34117868d12f9079e03d857b03ce14444b641e780521f2c03d828703ce14444a4425585ee01ec146894512b625442bd87cb03cd094608e807b03db144449e41e78b861b642e7868704a2199c0f3411d83da0bec12a811d063614444f04255851a07b408e83270a220a1c12a82a105e60bec4ea425585f6281417d8a0105f6170c4dd89fb0b9e14043248250823b14440f682fb023907b61e68255071a0804143828d064e0f545038a0b03da17d450143d5864e0f542888aba87ab0a34041807d020e0424143838d04aa0c9c00b82ef07aa0bbc00b820103da0f642fa8a5e87b307b418181ef07b107b62e186d703760f6c0f690ad017a285a1edc4c70a1e448a1ecc303045e0f6445885f5143d0f662fa8aa287ab0c0c5108abd14c6455412581ef0ef21d343aa868d21962a6c1178aa684ab09541e6c01907331444501425586361444537422f84be09520f7c1ef02d2441c1174255805a121c1de825507950e361c6839900320c6c19289a08733278c18e899a871b0a1c146838d140e26f44cd832914161b5c0f684c70a1e280a1c6c019064e0a1c192838c83db173c2e181ec871b01ec14689b3133a24a430082b18d0e170c12181e684a31a1c36c91750fea207c2f6866b0d4d08de29d886900e5049680f863317e503e6139810300b6017c54c40ab83f20cca047c0230026094430f407784aa305c17240758562043c470404b8e3e01dc0ba804b1b9a01d476180ab07aa32ea03bceb300ea3b0c1e68e110472156c0558cbb073201dc37787ef23e23b12025ceb300ea) (ReplayFast.packedGroup 6 0x1f3c2b380590faa00a40458221117a21c2005c50124564622002c38f0a0246243c487c1093619bc3d24003869a001400187dd0016334c15586dd0f0600f456e880d189900f619b800b0fba00f4001834d19a60aac36e87830692150c62e8b49056a2ba2005c00b000a009c3b0803188ce019a005c7dd0006002c11d8c5c80171f7411d8377000606f42a8918902de1e0c0ba86dd06b22f2c5b5400380060f5c0de85030a021f74399876b0a920ddc005804100520d0c0b7878302ea1b741a980490111000e3b580050ec2002c01481bd004e1f74399837700061d9410e8fbf08c6121c1fc87c48017002c00287dd0e661d843e78549009a1b743c187fb00620fe403384650f89002e0058be3070a2b42005c37b06ee2b82001c5030a0215241f181cf00061e3c1a9878325bd00163ee850309fe1404399837706a21134225800500150d4628185010f661b843c8878906a20d4c28990728017002c28a91cb06a506f63b581bd00ce009c1bc84670ec10de63ee877f102a1e0c3d8802709fe1404226919d021a17441d582650f4506f601383790ec2118c3bf87dd09fe0fec3e281bd0a3e134a1bcc77f0fba50943708789102a1daa155cb2105562ba219bc467004d08ee1bc823b21010ad6280817f070a1c6c155c5030a02304201ec035007a2b1a0b7c5030a020ddc24e87bd0f821b743c48432804f1f74294875f0ed6151c27e877f09fe00fc013876102de3f1c3c1878f039e1d9420084ad0a222a420b7c0270ec20f5c1f187650726098c3d14027807e13fc8a68c790f6a0f5c0b780270eca019c15a80a50556174403d83368a531d7c3b587c50fba0fe463e851f8fa61e2431144fd84ce1daa243c4ff0a021bd454743598a0614041ac4433a0e60d4a1fdc77f0f8a0fec3ee423b9f9e2c82026c5030a0201341bd8352839f0f8c5a84101839e0404284828f0b3210cc1928b0b04760892219c509039e040414785950b320ca419284fd019e07649a041cf8202142404881cf09761f540218628839f073c0fd92470202142414785f7090e08ec048856b063a0c9421983ff0d0a415c50841cf839e13f611a84878a120a3c080831d08662124284828f04ce0c741318d0d0867095c4728bd50b320962171c30d20ad08ee11a8179835e08ea080c1010922020c24383f903b20b8a080c31d09fa04042848f210a3e0c9418e8fbf02f2096429a848d0866059451a82e905ee294a12cc259067a104c294853102ca2d520bcc1010a1205e4472453581660f12296c08500fe21cc49c451f8a122f5418e84fd9f9213f2080c509051d030e08082fb01850406080897e8a130034143810900f6005c9588029063a13f612b83c486df0dbc20c87b689ef19bc5ac44d58cd6431c26a4487890e020a275c64f0cf90cce0b3898706663fa2264c86103c1068e0d185c8898b099c34d44b79be2099c68244b5896a012e07c82b3009512d615a88b887fb125470b43ef891a20ea041c083173106be0d783f107fa38ba0d7cd1d07de3452041c083035d125611a82431c59124611a82431c75123611a82431a35121e24384ef07fa20ea243c2350486346c1fe8e3a889f09ec9e4444382ae421c00b93be887b010c5c9801720a510ee3478294885f016492341f1841207c2216c3791025107615782b91b9236fc1bc8dc087470aec07c430f93d2240421c8a00836b01ec1474079883a195418781b500f2457419541b582ca4184364842d21bd01e637982d9036a09ec85083a300f10c3e0b286f320c20c3c5788131036a016a216cb03052d10760b29178882b0e3c48243f78d8e2bb21f6c6bb051a206a1f4c85d130d0f7618a8b6e87b714c43a486c0823b4444398811c80e3175c888807080fb0fbc03e43d984e62c0401c807887ab011420543cda4120e3c63b41ef851a00342cc809081ef04240148b991c2e20ec1e6838b0a8603dc0f78442879b00a4084806887934b0c5fd41df8586077a1c9c4ad23ed08fe1c9823f0f5d0f1e03d851110350e3600b808886e30dcc9f4833085cf0b9c6f5436d8d6e27821afc94712e625e449188b112d50cf67ce830a867749742e186d72005091e1778217048d0bce295931d0461009e2a5802685830b148194237846e0f8c1ee8f22804f1ec42e38026846f1f5c7a3416f857e151c2fe8fa50f62200c19d4025804a08da01cc1f50071007e00f816e80b7016c345427f80b609fa0f3c029012101ce2ee8072839314fc0e441a590fe0b020b7c01106bd041e1fc81a481930324083801700f600a408481e725620a3435d840b02de194c34092b306da14a45e441e78212041c064828d002e1aec1e386530052005c03d92b103ce1244967836d0a522dfa0f3c40b08c61a02083c0c9002e041c02e9118820f005c146935f019201ec5fe802902120a1c083842d05e63b6c546805906da14a42ef82611501041e35d89e905f61b42064c0170192483401483308193005c03d828d17fa032408382f510460a1c1938a8706362a0c53381e71425041e00b89e88193042414680170192208c014807b16ae486c81440c9820e0a3400b86bb01920c7403d92b1050e063612b8b58820f0ab400b920d00f60a3441783f7020e14cc0c6820d092906360848287002e01ec1468bfd005201940c687150e9e374467d833d06fe376219ec20d04c20cf44f3434f8c72))))) (q (q (q (ReplayFast.packedGroup 6 0x10c00b839d019a367c45e82611d0e0c5408e811507b903360a481930086005c1d480cc80a3010c028858b0719080678182431e720dcc100890501f1080679c803f1e0610f471f81f11ed101466cf805106e6010c1c6805300aa10f471f82351e7210d48e982ad02b9076e2af86810731014601b843d1c7e010c1c680591e86079c0488f6b1ec63c0c1bf80511ea2098414387311d0d067e2a58ca282bb07341fa40b9899e02e20a8c4f309d228d2025c4b50576012a05ec8910cfd022e05e8329098e143c05e819f02ba0f5c263820b264a06b40a881490115054619289c507ae0c740ed82a90b8e0804144815084031cbc3b1415193c226ec8c7824b089a391a045c1510115067e05e8fbf1409057684a8a05212a02f41eb828d005613341468a01050e0c741b689ba817b02f484a837c817b131c2ba850d09960f5c05e80d30bd102f603d893d08fa271409680bd114624f422989fb02ba0e6422293d10f761c741bd40bd851a28042e280bd00f624f4100868f22be13044f0819f037e1c943a6826904960a1c4dd4445888a114c24089fa8aeb14344cc45718336066403f84ac8927010c24944dd89ba428a1c2c4f30709158e03d81f305a640521f3c59917510ede1f383b68ac3447485341c383860b920c1c5310305157e8a088c700f9155e09d8547001910563db9334847f090c20a4035806a08fa043cac9010d03560848fb6814f166406a4067814e019a280c16f1705007e00e801e89df0a3428043818702190a1aec35d0b45124624884ee849322f4124451982ca14621a7c34f0b75151e0848b0a8a7f04241d943118412185a183c3070b4d0a6614c82de85b720cc16d831086a70d4c1218b968a07109c12182351b4913ae13688ba863322f424c80850c8e0c6223ec68f09be48ba226c2af226d0f6e288897a879b095c209801300360e349bd42a996360aa21dfc63f0bf105f60108b5902fa112a191c40308510a7e08480d28277031449c81cb027606420f8c5430799070e82b86591635051e31581f081cf163c58e40d5805202440a388e50ad6164c2c688bd1016144406a844d2336039c1fb84070a06349a073c8bd0d86025c27580e681ab00a404880790b26202c2b581c3106614440a3858d117a0354289809715ae16dc5f587db0a06097e3b18a34838722f41ed81c283f7104416541c38052024403c81470ad618f497c4147805202440c99179038613ac01481470122010c04693e903264fdc0fd88e50ad60524288825f106e0c7c0dc425fa57611f20e1c043011a00a404881fb0b26163433b825f0a62070c5648b3502920c8a12fc58d117a17dc0024147828e00a40488043011a07ec203851100ae1bcc2c9858d117a4d2c43283bb0b6e16bc1fb8d2716b209b412f4147805215ac4728091008602340fd8407117a051c3a483bf053d00ce13680328a7700fc01b8d5a8a6b20041cf44bf8ca216342ba414b90c2052a013c193004d124e45e8493071a12b425f45298de2032228fc3b300190a6e84f829a8a3b459c4774513826e407c06a867c8a070714583881a8a0317642eb930089ff004408492d903f513f61dd8c3c891f223c45941e182ce078424744d391922b7a262c18114ad033e03d80ce871b0e3404644ad90c221c224ec1652521126e86f8adf1809126603f80850e2d0fa645e88c90df101f603e8ecc8207113c2fc407d87d23bd477380ad19863bdc03e8e1900ae098c729826f0c1a040c3cc4487917a1aaa1f4cb57015a330c77b8029117a01041318e530146073c91b83e8890b14448b9445f83ce00320e6c1cd026111361ac84988897131434d82611b71084610884288417082c4ff4311826e0c441ff426d857609b2138d1810126187a123c2710e8e091a219c2351c16388c6d1845f1c6108de33c884881c303844358669046e4502213c43319f6109c6d680a3041202b4649804102124a141f4d2d903f6141456f83e88867099c6ed407d871601f2213c2631bb51096942800c88030c3492c80a30a62019c62243fb8bfe00fc3f143f78cee2b2400243e3846a38aa1d1c28d0b2a189a026c32505120134852800c809b07bc144814d065217dc595828d117a4ba4026911f0a3a0b7c0f9800d17aa086c5e7404d863a0a3402683fe870b18d421286b486f7080417c92f686f314444d2435982ce1f0c5de879e86a738847804351808604140848bf725b212121a6c55f278d078603d88bd02ce3fa480d819900b223940f0434ba52a009c2b0912086930d2c5394343826e1bf460143378a62109a16ec8bd07ee2aa215ac2b907450aae16e813084bf097c517423b83720c82110c6070c0a0a4210ec04507fe008c0338122839f028c89841bd818e0a3a0bfc00d00520a3a0b7c2c50d660c7c9b5408b8a0a0032044c5531665019e13a8256809b0864006404985b615c4118801d0821011613b8f9c807b064c006400380061692018c0030e15009e02a9120801705944c340058aa60d5429d40038e66000c3e780050fba0e440bf800a8007009c0018059037a01043ee87cb071e002c0ba9218804f000c0de80410975000e0018752800b1f74013803100ce001401e81870f49001600287cb0f9e0014024803d02ea000c3a9839d008901263e780290f9501163e78003224201643a9403d800a06f4022800300160dcc1c887cb0ea6) (ReplayFast.packedGroup 6 0x26e03d88e50ad6154c40588bd00860234076832100a606dca0a85a1028e159421d809b16fe30220dbc07b014e121204dc407083e0f1a047c09b011e22f42a98147001a00f4357807f0ae218bc14a8311166a08120a3c553029e41ec1108644813716442cc867700f60a3c00782770a25023e0ce807f011e026c03c824a8137023c2cc859115be01ec45e8147022e0514147408f833a02141ce807f06e6023c2c785f700f622f4002835506ae2b7c0ba85530512437c42687b716de19840c1850104b22d4c05881b70f4e421423682ad254a0f5c142829d16f2026c9c88263046a390472e87411cc10a763d48551046a109c83e85411d210a1614e83390aa241f42a08e0c811f0674042807f15be01ec45e855320aa002c995819916de219c1478271050a023c94542a7924a25b44c788b112910a766d382631b4108ee22a82fb2269065603d8327044901ce14487be80e306542b4828d06e601cc02d80710efa189a039c19506e6003422c80a680e308ec86c8131032a0dcc2fb8073062601c2039c19506e617dca0a8b3100e30a7403980710842105c84d865f010d0a761b985730d09099614683b2832b065411dc28d06e6147a0cac195034f029c006419586e617dc11d83a321b20a74146800d11ca505413288bd032a20dc235847107a62bd41f48871029e069c0298bad16a50a7611d83a306e617dc14688bd032a0994006856b106e118414e86c703c10a7623081670d6a11940cc423b86e61f24358868f0d2217dc1328373051a003423a835d11ca15ac0218149047509962a98c67117a224c0c741958a5614c429181950d81097e14982d11fad09262e6833a842312bc52587d1216506ce02c84e2800300041b7415d87b239fa097d19b20262bf206fc2f900f902be08481ce80171444005804100524a5c06980d111d6478c46d89a7051e0ca45ea824902ce003c1cd8325210a2f3a044c10d025d002e014800b0fb6078c05780890046086400e8015090d02be014839d0faa2fa42d188e5012249f462a4089801600a445e87db03c602bc11e8be90b462394048925b0eba149410d8089180d02be00581e30fb600a445e815d0a620e6c327925b015e2f543ae927d07a219d488890a501be04dc20d8882815f002c3ed8347015d05761a3800b0fb6057438181790366165c2c890471a4d06ce00589df03c61f6c1a3802906ce06cc5ea927d07a219d49e882351df506ce3ed80af917a021403f802d015e349a0aec347001644640ae90a517de349a0aec00b0fb600a445e815d0b2e164437988a90caa2f542d7834282bb0d9c005817913be22f477d823507324f4433683170aa610d2005c0290422002a06fc5970caa11fc17081dd0c1610aa005c1b304be154c005838d00aa015c06f81dd117a0d9c1b440df8366002c0148bd504be154c25d88bd02ba0d9c36789f12372037a0aec1b300160e3402980550052086412f863d0c5628d4153815d0ec5002e12f800b04ca08142b2855320aa429a132c25f0016154c1cd81b3097622f414e825f001618642bb8a5113e22a5454b82f10db2192c33888170fca12f206fc26500f9002e0ba825f036612ec331863d146a002c06f89f0801718ac31a863d0cee154c45e906102ca0b945fa856900ae429413c8bf3022e002c34c86fd09f64daa06fca5105d23b2c03e8ed7007e0ddc06f84791dca119c7dd8762853b134c53b425f84be0a740a7829d04be06cc014838d087a015402982c308ba0734117837907b627c44878a5105de02dc6a5429d805206cc16c825f09760b2c091836d21be446414e84b10a090db618d82cb25f2104429186a885b307d456f850484bf28d45e6835103ae097c1888d2684bf01fc02b8055003a08f42d181dd054e00cc51a41b386f6010c0d98b4d146a0db404285a303661b0c5928043047a005416c92f883670db404285a3011206cc1b680850aa62d1c418823d00860054153825e86db0f6c020804316ba0db40c088591bd50dee0208b5c86db010441c4347805208460e2839d042109961a382650082360c11a8e2b04ce09848ed8e7484cb22f41c683e323b615a43818e6f00b6002c14f8d8304ca3d621a3c05707c509a613484488553144450040118022006c113888c84d30a8c27784da80e74b0c038402591f610e44c5400f801a0214154800d00fe021403c88bd0e06003c5928268801f16440068079117a003c3088c2b0c59003e2cc81b10b2e164400680790e0622f41a3802300e600949ae800f0c0e0c641954347801a01fc04284868553003403c807f049622f431982698c3e008c355424b8e0604920d8c1490361082e0ab8050840f09ac25583dd0509080628c917683af010c1c684a707e9055e133865681f3129489084a702ad03360298055003604240eb405181f2014402b80cc80a303e402880cd9c7e08d4781405180a208047b592470199080607c82431e0503e607c80510a7d03e679c8f6900a2367c07c80291ec610d41c489e5081613d407140f99ed610d47b48f39071e367c01f8207068e09843c28e870dbe0f6471f92091e05014678180510416080407c83731e72241411a8e3f21be1c0a100c2b501f2005c1b982071e7208047b58f69120a06043bd823503762f5471f913100ae03368ed88d080a30144066820b9ed6157c340811584860e62066c19300fe)) (q (ReplayFast.packedGroup 6 0x96c6934161836a088c5ad81f101b60a2485280a7036a084c33682bb0732058411a81ae844707c406d8289214a06d403e82130576277c0b0421383e200442974161a3a608d40b041f183e20cc41b985b283e307c41448d270e623c3a0f8c5e7036a349c617817b07b205842ad8a8901b506d60f88d8b1ab600446c381b503e2362c0c380111b0e349c1ec8d150ab613e46c485e71ab6154419a8b8703ca0f5c6ba81e30b7a1f9c81a83930e560c346c086031a6d07c630c81f10c6e097469341f183e2322c6ad82130e761e2c93f8d828427356c2a8853b0482084a0f8cd4b1b06356c15d822303e2361a111c2231a02010c6c1866d0576356c0c380a7097629146b582c306ee0fec69b42239b0619b46ad8187047e361c05383990eae0a2485241f18486435a0dac38f1b05061e0f881871a4e1cc43ed8407036a0f6a0f8cd4b044607c46808d831ab609f46b58377120a090c13b42239ab6360c13e8d6b06ee07c468091890f1a1cf46c588b30eae09cc69341f19b06356c13e8d6b06ee0a140f88d8b107e352a0f8c28504fa07c4008822283e309ac13e8d6b052207c2142c26b04fa35ac0f882850482322c148c04300ae0234145c011073d09061208d4a850b00346ad8d8304fa35ac1bb8d8b23121e343b8826b03e2061c0218057011a352c1d2866d05760b3417f41f19b0634543ab8d5b06ee07c213ec00d1a96360c6ad805904fa361c121823f0cde3404103c043011a0e641c68633024a064c0078275040d09f66a5826b0956356c2b3929b0052002c1ce84210bc60f5c1dd80051b160aec4fe87570b46024403c87028447356c1988d6b0a76061c64591c50dde1e348c441f1a40e088c3a141879b06352c0c38c8b0302340413e8d8b02ea356c29d8011087a361c0f88d1484fb05d46ad8d4b0302061c6808c8b0a760aec21e8d150eae07c43d4837303ce361a13bc0111b0d09766c5825d0bf617fc69b830d176109766c580db1b0615346a5825d0cda0aec44c425d87b21d5a128c14903ad092e86f92f8848f219c0cc4033855a2f34019811b05b508ee56f83328473151451d422d9a8e103c6a44225917a008c00e86aa8443153c247419f8a9e067a10acff30a92150c0088f5e84134b0c1fe4205a05201f20fcc5c3140907be16581c716761a5a0e8c5790afa0e620dbcb431a4d06960e98424831f492420c811c82ff3d841228ce882f70f641fe415b9ce608e470041459ce639dc3348e6e822339cc1228caa81db0b5c2fc40db81b63c8c07682431d9503b6792814516ee397c07682ad08023a741578eca81db00345bb8e5f021248dc6ef81cf0376028c02080db0562082427f80ed0059036e5bb8e5f1e4a099c6ad80db078248da06dc1111d3a036c765866300223c9c2858dde82232ddc72f801101b60f6479282671ab611fc7658e23046a3c9c15d86630a9e0c34200919505863c742478dde81b7004479381111e3e3b2c5bb8e5f057619b411a8a4501b6388a088c39900220444793414584ce356a09ccbed08b10446765866d1e3d03b60868fa281373b6c0058162811f2b0415c82af1b9501d6021808d00ae01ec472856b029222f418f807509be1a3c14786b508ce21ec12e861e80eb15ac19088e5037101ce2db8144803708ec44b40138036004c1c6406b8272029477d405588d20b9a017ceed1112099c0518d4a802300bc008808f0aa64cac2ce836720aa00340bf856700522f54005911117920944020828b0a0900be00885f700e60a34047809b001a2f540ad804d226203b41ce83550bea154c45e80e709fa01542db837307ae0a24035840b08c600bc18d8e7f119e232c16482a70302112a017c2ad08ee22ac28082c9005e39fc0f5881308960d1447080750f06044436e8fb11c19056e45e85f706aa026c073808f001a01cc0a3c0550b6e151c5ac40eda1b22caa02ac28d17aa100c203804f00aa014c0e8913080e703b40ad87db0bee0d5445e8553013600341ce8c3d011e00442bb81470a2201cc061822c80e727c41ed828d00ca2d74528890f1516091c039414781da056c3ed809b001a0e74008808f2232051c0bd807d0a2246e20bdc28d17aa08940bcc28902f5051e076815b0bee0d5414688bd0aa6026c006839d187a00440478511028d056e04d800d0b1e2d3c14688bd0bee0d5404d80e70b6e2b24076800d073a023c1b980110aa6056c5ac814d03d639fc15685010592112c0c083db03c605e4231829c82b7056c28082de82b7197c0fc85110846051e73f815b1a4d03b6006808f051a308204dc28d011e189a008c011011e07ba015c0211cfe061c5ac401182fe023c22f802b0cee0044076809b00160032076c08f009e003204dc591080e09ac25586770aa60fdc564827b078500ae2a9800d260a023c888800b013600ac10c8bd50cee151c259840b080e063c56492b304fa2dfc441409b88be023e04d808f016b14fc006409b8aa6026c04785670b4203b40ce8677117a045c3158467159231540d280b481db159c25d80a70429026e006808f00f6154c40588e50156026c053818f0966002a04dc08f0aa6202c055807b11ca026c45e94150b4611ec28880ec815701ec9f680ab084503b62a985a10aca0a44a0a84b307a21f6c1a48838813701ec2a9800d1016239404d8adf084606dc2d085a30aca144414884b307d9) (q (ReplayFast.packedGroup 6 0x156006807b002e04240eb89c1277e2f343b183ab1a4d013614682a90782349c1ec83fd0052327a01bc043021201542c5838d0292064c1694027806e00140134037804e0f5c01b83e702c100de18e804d02920c9401b828904021ff40cc403785120ca401383d7009a052419285110202437c5e24027809a0c9445e8027012a0274055828906520c7410080370202065a055c3e70001027618e8268812b43840264027804e01340a488bd048d009e0268149084e05d419281bb051a22f4055804111d6236c06891e3013a028c04f8373004e225404a86e502ee4a943c0846d03d21e0c3c68fbb16c61e3c0998ac1072e128c1db40ab851201342f3800106122d641b9807f07b20c7412c833d0cc61664272885501550136146804d05120c745ea8547031902ae0348b050b01013602680ab0a220a3401982891e4217e40a1844f020102ae2a390a8806f0524123400587ae0012013c14900fe08ea002c28d00d64a3c77d4001821a02ac13280010d2a009c01b810301da06a415c800502ea043c6194027800202ac13286951e420a340138289022d044669f82671d8102ae086811102fe0a344728135015605e20bfc28d00860c84144803882f32b7c1ab828904b2096c3db8660822304d4076800104ca044433583c5073104460888265041504d608880010d01045e18a855d1531044614680ab0ad6044408b863d26ba00042d980ed0a22090c4e2841d0a2227a208bc265000203b408b83c517020e6208bc117051a23940bc4117851a23940868289022e096412d831f1355045e05580ed04ca000428883c501c904460558265000203b41468043004e0b2419081f502220a2454c83c5026a047a088c28d08d2010c9f48265000a000428888bd022212fc08b84090b6e0f144f4813584ca05fc73f403784ca04d40d782c9006e12da0d7c1350156099414681af08960b2c0f781c70bb215ac20841af829e04320d4cd0704ce37d209ac005000204ac09a8267092206a40ed80371ec906a60028001026a099c2488261007604ac05582ad01da179c2a281af00a219ac26a82210ab638cc0d48e06835f03b43f987390ede0014000813504ce124409582ad021a05d41628037035e0bf475d41af84ce12440ba918d1c1d04d609580ab04ca001400080ed091a04d468d8237035e00dc68c41af82560ab468f81a90cd6088468b4135800209944ab80ed000a12348eb87370dbe00ec08685e7026a156c2c184d50cde06bc1628d96835f05d415691d70e721dbc39b86df0bce156c2c182fd0cde34ea09ac00104ca255c0768005091a475c39d8711007602ac156810d02ea1a5409a91c71a7d04d609582ad058a06a46c691831b2500de16282ad04ca001400080ed021a05d408785e70a0600dc4ab8cf519f2341c2ad82cf0cde0c042c1876f0fd500de2f38267006e369c0d78df4821f00ec0e482670922072c8c6810f1c76131409a82cf0a2a1c320e5c5e71c1e06bc76041c98076179c24689572316043c6878d3f035f156c337823882ff0e54019417b85120962081c30d043902ae0028001175e0432002c10300030994002840702f6175c14693ed008604341ab80ab0ace00020bdc0a7282a0a344728bc8800b144409c85d704ca029ca0a810d0156144409c85d7051a4fb402188e5021a22f42b3800509a61a9437c40ed84ca2d640bd828d11ca03b20bdc28d014e5054472830516b1058628881390bae0584020842f0da50586053811082b7010c1ee413987da00ca088c51100663c841f6410d851a0242044c1eb071e1a5201ac21109f500ce08681af02ea00cc01a828d02223d7c3448eeb246e152c6f482b9001a028c45e804109fe073c01681bb0111044614688bd0222028c91b8138822300cc444800d002204fc29f815f0b3219b41cc403380660436088800c8067056c00885f7021a00cc2b4805b02c2349c09f888901b60a340ba877d183a2094069823107ae0b345a582e71f561e343b88011027e057c33682fe821b0584693828d001a010408892d909120584444815b002204fc69380db001a057c336853f0b320dcc08885f7042a2f34173843311ba2914127810d0495058645e800d02c201040888c4f014624e20adc03502f61a2209cc00d008224e2088c54702c100d61448223006a349a067c0cf03960752083c04106e10156120834a806b041c11182130aee0a34131817f01a60f5c01a8e710222072402a4111822204e40ad41c981b62dec4444035851a084c111817f01a60f5c8c0882504c6036c45e85e7098e100c1d88cab006a16c470092c31cd105fe06d81d303b20b9c28b83f90c461e3439e87f31111051645e83be820f08fc1118213051a179c06d803f020e098c09f81c9254a0f5c5938e4e820f041c11182130aee17e4227826302b5041e11f8223028a036c10985770bce00fc12e8245022205fc67185ab020d097601f82130bce098c0e4ce771ce20fe435181c8828b08fc11182130aee0a342f3825d244e0f5c06d92810f0a1b7c1318111028a162212ec23f0446084c2bb826305ce04fc0888a3701b508fe111857706620dcc217823e8483052401383a9226108fe109857704c632ba111c5770446028c07642238426099c0da42138aee480477682430cfe0dac7ac41f187b2349a0d7c00d02c307c4053816106e6505414688e50512) (ReplayFast.packedGroup 6 0x97205fc14503b2096c48a8bff0a69020e05f800d02ee036c0088309006e01040c680af084e12ec0138083023a426419281ce817f003476880db017e03b476983090bd6041c02a414d84ea056a05fced3017e099c6a28041031a05da05fc0db1da23b4c2f5837304ce35140208177189e024c21380bf24060f6401d8e891c260acc55c41398272437c11d4139847604e432f81e08273057c28881390bae08ec0a6821a82bf14440af81758caa19fc008847e82bf057c7ec8043038e02340b88375111a08bc30781de82bf168c0e290291eae3d6453a83af1eaa061c7a2414d82ca0d040cd405d86b20172097c12f0ace15bc33f414781a606d209fc0bb040904ee0b285608253032c09d4109841e02ba024c6cd009101460288cf281cf186c084407584f60b6a038c417028900fe03a8016805f44440cb40078022001a014c63b0951001e01780db007e2f34019800b07ae27f411a810f0252039c0148071000e05d40c085fb002e07246d1839d16821c22073ce3104e604fa038c033179a036c00583d713fa00bc11a810f0252188c3c487c1007e00a4073800708ee01c2094ce2b04e6057a073c66d093d00be019800b005e2d6c6a592850187010412e40718bf600cc0058709002a08940e4402980521864592803300160dcc0e3801717d214fc56f847100ba04a47c08bc880530dcc01985a2800b00a42ca8845003e00cc00685110392004c1ce80270bee00449429119048e039c002814d25f2010c0e984650816078c0618142800b00340138013250a14440198005028e0de454580e916b202dc7cb822c8053059c2ca801f05123fa40cc802900fe0e7458c91170496072a00fc071003e0a1c56f8fc3073a3c82038c01f050e067201acb732509007e790801f050e004423a401f850e175c00f800d0392004c288839d004e013c0088b071652301c13f807100690a1e2eb849300190a16021838c84ff039c1dd840684fb101c28e8b7e822f22f427340298052045a0adc8bd02b5041e014810684ef00a4965401b8052006a138c02905b102f645e80bc812f22f404b4269917a0e1207cc02901f10096014802484c322f42b8425d917a155a12dc029064504ee45e813a829722f40a540e7917a039a12cc8bd0959095e45e8498849f00a4138424b917a1322123c8bd066d06f601481bc848b22f42964077917a01da120c0290ad508fe014855c847700a4313423980520e02118c8bd0a79088e45e834e844300a413f421d8052122a0e2c0290389086e45e84b8843300a41d3421580521152109c029061d062e45e818a842300a48c040e38052038a105c02905a508260148b4a840b00a41b04201917a0b520f8c0290f7d07be01483ac828700a40a141e9805220920edc02912350766014842883a722f445541cf80522fe20e5c8bd0b7d07260148218838f00a447241af917a2dba0d4c0291599069e0148ad4832f00a444b4195805229aa0c6c029252d062645e8450830f00a41f5417f917a0ec20bdc8bd112905e601491e282e300a4190416180524b620abc02924d5054645e887a828b00a48b94137805243e209ac8bd0435024e0148092826722f442f40d38052034a087c029051d03d601480f4821b00a4484402d917a00b2084c02912150406014891881ef00a447f40e98052243a070c0291201034601488fa815700a448f409180522472041c2bf1da9005e00b809080e301c4008920100e21abc35988bd010501c6193832901a202ac144831f0bee01c404a869f051a0034009821904ae0ffc5ac80c91cfe07ac33690870192112c025907081a302ac2fb8289063e025419380d104b22d6406480e908960af407040e9812a032414b826d01c329143368e7e81a302ac04a81a68193055c46840ab81560c7c04a868102f62d6473f80b5878a0dac34a40ab864e02ac23a831f012a0a3400686270d0208645ea8f21016a012c52288370c4a05441e780e0816b3c841ff82690baa113c974933481570c9c0eb800c812b025414692a2813b03540064095816a22f433986b500220512041c63f026d01ee0b283d905c6104a02ec65303c101562888a82809b27f406d4029801a005e02a804d002e2b5c014867e80ab013401486330a2214a4014833100ca0154084802903e20ff2026c51100f6042400b8083040a01340148287064e0ca418f81d7079a2f5c213917701ee025402e92cc8107013400b802900f60a340418109013a0aa40e88287063e0f3434a4083809a005c014809d066205c4041409d80f60c9c6054083821200a424a83ef01060fc486c8194809b00a403d804d019203a40848013050e0f24875809d25d202ac1e2807b0a4102ae055804d021200a402e40ab809a01ec00b809d01920a1c1e492e9021200a414680ab0db601a2055c189065e11ba04ec04d002e01ec81480c900f6004c074828721d60d8a02ec06907160c22026c05d013a0a1c02680170052019403d820907324f049c28054813b00a40328331222201541e483fc812b0a340848187009a00a403283fd073201542bc82611ce5017602e8109009a00a41439177012a07446174095805201941fe805480bb005c026802900ca01ec02e833100aa2a142bd8eeb0a120bec605828706360d7a02ac055012a005c026828706360c9c4dc89dd0d6e27ba04ac0db00aa013422085c519cd)))) (q (q (ReplayFast.packedGroup 6 0x23d43148009145e010c046807d0012016406293e0810701dc03e800d0012020c517838f015613c43b48efe8157003403b8051000d026e0538a2f00ba01f409793e10136058c008804306a22c940b8813f038e086c5bf40a780120032028c0a70a2204cc0558051148a057c0ad826909ba291c2018a4109ea06144cf40ab80a22914288813302b60eec111815e814f144408640518a220434288815b02661374288813302be056c053835b24f64f3422b83a1022e01444ac40a78a22057c0ad80a7015613d485481d1080502ae2888a4102b6267c0c28a4709b2436427980a5026e08445b140a78a2228f44ac84471389028e13d80aa80d707040544061a0ae429c0b7904e803b15fc00e40518012144402887591389014600482eb0012258c17a89d4809f100c0bf840a807700241b9803b0abe0ad4027866d0cde3cdc3d4826306a60f64742404f856a013c121866b0f523cc2027c2b5009e3cb201dc009056a1a041b9803b022a3cb47b2804f8f52098c9ee83d91cf900ee01d8009056a1a041b981151bc637d43d482630a060f646db403b80120dcc0c082b50d022914165804f022a00ea027c181056a29148c4878d0ee20bfc1668154807700ec0cf8aeb1e6e3cd402084ff0d26098c7948e65024e028c016400986e6019404191890f0a1b7c2a880a7084e01f4027806b00c23bfc06182ad011e0afc02881d71c3e12440f2833f0cc6033497490df0a2206a4776853907ae013c05380c300d60ab404784011cb20194041837300c2075c24891890f061cfc77f8e1f0ab6109c15f805102de1e1436f833f0cc60334166821f049a149c00492e9137e1e3c1cf91eb081a13741da92111dc6073c81f846c819b182c200861308b60a944e181f681870184035804f01060dcc3d481d709210186035804f06e6020c8c487890fc21e0c3d8873f0aa2029c213807d073a001c0088edd1e060afc0a681d701523bc470f851104d64444099834d059a0182035c04f06e6020c8c487890fc21e0c3d88551014e109c03e806b073a002c00884071e060afc5ac814d023a0a84778406b80d6020c3d48b5907b21242035c2ad011e040c5ac404f80d6013c05380a901860e7400580112222101c61d924916b1030e1338d50809f0104027818d0186024a027c04102c213fc02080a7009e09c405490df001e1edc019810f00160044618406b81060dcc05381a500d62e1c1318ac3019a01040eb8dfd031a1f7c40e8093034e100c0e780eb031e04820ebc0a703a70e9486f8bca819b2b0c1b98083034a01ac5c380cd04de2d62035c06b07e607dc77d41a58bd615dc0d283fd073e09bc44441a581060dcc053842704ce1ea413182ad056606d474784011c9d053683e8fd1092e46da053c1a504ce00dc1b9814d03a6020c8c487830dba010c1c68059087a01f41f78d1100160f8405341d381061ea415681d6834b0dcc04191890f061b740a6804300fa10f41c68e1f00b23b740eb8b09055a3bc43d48491001605340098465034a102a0a6c07f03260824054814d16b100ce1cf83a5184d007e00f80b70065074605282452179073e27a846c838b07142e180548397166c08641c58a222a1a0dec31d06c9040621c8100803b07440dc400180020072073c00101cd00be000802e80e3000403840558002015201fc001007d026e000809a8037000400d400b8002002a0dcc0010551009600080248363000412d419b800206f20cbc0010db5061e00081b0830700048c84177800228220afc0010439035e00080d682b7000410c4157800208520a2c0010425050e00081da8283000411e413f80022fa209ac00103b104ce00081ce821f00041cd41078002065a07ac001050103a60008156819700040a240c58002168a055c0010bc902a6000810e812b0004550409180022ac203dc001131501de0008a42806700040484027800229b2011c001156d007e00089b2800b18840554001801a009c00080050bf2174c00f8023006607cc13e4033800a009c00080230bf2174c00f8033004e00040118407000a17e42ea8289003e01fc05484148067004c5e44005804e000401184070066007c5e38005051200442fb800d04c208e40c984708067009c0118289080e2f1c00680270002008c00285990b1e00cc00f8013039242840088bc9047e2cf40c18471008604d42998133053206e2019c027004642a2013c095004600cc1ef8001003e00cc28881430512025401380cb03de0bec17883db14a201ec00681650046021403f83cb053617e42ca8076804f0034000801f0066144404a8023004e031494d80e9027e08b454540c581ea000400f80c50bf103d601985110002007c14481f10286008c422800503de00342fc8b9525d2294417882171c3e03361338d1081970f9c00040a78daa351a000c0010019025600680330046000400f8f97012a029c0088e7f01922d64288866d03dd0256000801f1f2e000400f8033004614441e281428113022473f4023801a09941f3800d004e03540658095001a00142c78595004e01042fb8011250a024c01180a1006e437c16e81fb0655032e006802701aa007c94280a1013e17e43db80c58baa4cd2054c0a901e902fe11085a9055608ca00ec14503b2031406584f5003a00b400680cd00b20a2c23a401d83b213d400e814108e6004405f40ed8196) (ReplayFast.packedGroup 6 0x2c015802d00520092016c02d00fe09641a88406805b110c07690a88057004459280510016165c015840701da010404985b9012d00ae008800b0056009411484a8805700ac03f814a8057165c008843d050a014c04b80730151008e0e1911a8043032422582bd16b1007e2e180a901c202dc03b8185090627c44ff882d13f1001600280a8803b00549ff401789ee1a52002c005003a005c33180c5001a14fc6198c29001a14fc002801d002e198c0628c2e803b007c00a801d03820084193832500710086011801d1112007c0028663018a302c08f8139005607140108f5e805700542798060803b008c00f80050cc6031400a82750a22007401581971dd5007619381c5003900ae60584c3023d008e00f8511028900862888196803f0154002857b0cc6031400a801f0a7e124403481c505ee0c9c00c401f800a198c0628015193900760028663018a005424889e8802f198c00e4005802e00f4002803f003e07ac0158023116e39fc34283910faa0082011c03f002e00f400f802b03d6001433d80810d2a2b5c216401f802e00f4002803f003e004416480190206014433f800d0046194c0d940239db61af4157826702223aec1c18eaa803f001400f867b0c9e19442aa9047007e4bf4a0293eb0661007e00b803d001a002c0218beb168605c200bc0230032003400f8011000a00fc0548017038e090429f807900ba4d74016817304aa1ae2016cad7083a3b6a011c0050c7a007e0028023064a0c6c19382ad003e00fc00a80250096016437992e903ba19540b481e700de05b402680470d7e00b4022813904560302026c511007e005406983d700b603a464f804c80b700540cd405982aa008a025c025000a008c18d801f002a07cc0fa81dd028203ba011c0190096040c00a803f0a2201ac0748bcc803f001401f843f280a19ec28d864f004a18c45ce8330800b00fc00a80c50732001401183fc800b3efc00f850d000a003200fc03f003e008e0808022803f01641cc40058732031400a81c709224a141f7801f0b86001202cc0c5002a0ff201fc511150a00fc19481c5064a006418e800d002e090412880790546023a01fca8500b20c9c18f800d0c6a005c120803f00f20a8c0124059802a071402c89e900b6005c0e38241250a1244003813f036e010c0c8405b93d2071402d4059838a02a406581452222016402dc0151949016600a801700b201748c384908073038c041402b8022022200ac511005600e400a8406807300e4137801500b500e600a803900b7016c078813480b700ac693403984e60474580803901ea02fc185405784c60abc15c8daa805700ac01e81d3001900ae22c800c804b0b2c0258018802b005401280a5001a015c9428041179602a4100817b04f204c2012c00d0c1a2d64015844b002a0f5c05482791a4e39fc288818100b6005c0ab807b004a07ac5ed9111073a24f4089857b0d29016e28880570332437c0b3940f006601c2015c0150c1a00ac1de803d00be00442b480a9082e016c13d82270232062c036405f805600541de809d00c6073402f823080c7005401583bd013a046404383b900c60c6c085818a810f015c0218285022e0232031c09d0c1a00ac01e806304f6021a031c60d005600541de803d0232108c036806308d20f52043c40d01ae13b2024d111015100ae0248087002a183401e8d27014217d401540a1807a2d6400c806d023609b2043c5af0ada028a015c60d007a053c21e802b02ad012600a803d0d390056024801500221834006809902ba02d45ac4049802a004400680570249005600a8099001900563068049002a03245ac86950cd602a413d8279023201b415681150a3641a434a8f492076204c1c380210ab207f2036cb5900320b6c13640498016003200ac60d16b2032422582bd00320b2c00a85690152016c18d827b02461044024808703fd005630680c908962d6415e801900da00ec1ba801700ae0054179813925f101b6306869516b200840be8e7f0d0206740368f74813b09e4054409b80da0f6a01ec09b020a052401e820a8137054c0a7809c8107265c0dc89e713de14dc07b407d80fa06ac050842480fb003403e831d0636035413b853f09fe02bc04f8131056e1b943db80a90106004401940838032012c01d810f093901f618e800d03d202740579247001e02a2036c06d00f7144403d4077886e1b5c26780b90ffe20a4845406d80ee10dc03e8511064a01b203ec3d70176051a03bc51101a1004e0d684e1001a07540e4801303110066288801880a3407c00886c2803301f404d8051138a0a0c00c90e112b1014604d80770106291c2e186d700fa0144086899f0396080c0c290c5090629045078a39257603cc4e28131050600640b28958813701dc0418a4700fa014408680ab14520c740e589c5015a026a055c07700a2020c52386b7141e2714181832b0d0e01f405581750eb102ae086807700a201f40418a47138a02b404d80b300f222d40de84c7049228e204dc0fd0e021ffc1218c56810701dc028810d0652267c0e582030a0e06840418635001a1b0c35a8065098e4062041c507138a043403e8329133e080c0e5807700a20a0c00c8959010603fc07e80d900ca1b942b181b48107068437d8721037e04ac86f407d801a002403e8083013603e2041c08300fb0024522807d0f2a)) (q (ReplayFast.packedGroup 5 0x1c0a78002800f001405380070002002c001808500fe02a456f8373055a0c9c0d7817700120e643d48f2f0cde3cd2005c00500060004054808506e60ab41eb91d30a2204f4183810701b500260078a1904a602f2001c0010005001e000800b0012001c1ce80a90bea00ba004c511028a001a000c20d002a00040048019063600040058407206a2d6411a82368013124413383ee800300040538004800314fc2a380090082004414f80cf031a3efc18e803b21be02a40bc809905820f9419280010ec60062008c0a9008204a4049807f001200dc0ca827121be1edc0194009800a00a40878041002200f403e803f0a22001c13880250036437c07740038a2200244cc80050372005c0fc801d0dae000c00f8325002600a400c89ff09a2449c4ea881f0ee63f5c010401f800614440048999003e008618e89e0803f0e6428880a9000a00540dc801703f200244cc80e1003a1b5c0f6830309ae00ac41393d10fca17c44fc835b018d000e28880a9000a06e400b81f900122664070801d0dae07b418e89e1165e0cb400f839900564f449fd810713f217342f880030fee1994921401f8a2200244cc808b063a278400280a90372005c0fc837303da198c1928013005200644ff84d10bc2275416384490526097c76084a11d450076288801714090026288800901c1005e194850d01c2005c4cc4009801a007400480b7036a007c0048065002e02dc10181bb00fa01049428195013e00845388aa5065a068406e803102b204c2010c0b701fa1c043ff80150376497405485cb049d007e03280b7001203f437d8721002e005410181bb012a037401681b501a601f40209285004e414405484c7049e1b248874009803a007c0738021003a007c073807d002e050c00280b7002a170c68e8009046a041a00fc017003a050c09a80b7002a080c083801f0862170c36b8185153e42b424884c7002206c4205803d1875007e0d08017003a04d403280b7040606ec04a80dd01f61bec3909051037e131c0c1812b17fe102c0f4804e803b007c181801d0151007e002803f002e02dc00a8203037600e405485e3006a0fbc00f8a04807f0e740244039804e008618d8019041a06e200bc017016e06ec006831f064e0084012883508e100861938019007a010c27581032236008463d4017800a0054008800d001202dc01c83ef02de1acc31a831f064e005c81a8067080a00fc03080e4807f00640dd8533013604b41578cf8802f004473f8017073100e600681bb002a01040548151049d00b605b81bb0306068c04840218032005482b81650276070c0b78211004100ae19280df003100a60068011073a) (q (ReplayFast.packedGroup 2 0xc054800f04da05ac00a801907320bb482b89d4801f064c03f83510086046c03a80230bde040c130872904ae02c2005c0070032001405382b9055e0ad4001849b0332023c466810900ad002600280010cc600a4004800300fe081c0544009800a00a434084f100a2001c001818701520cac24d8318800f) (ReplayFast.packedGroup 0 0x340038019000a029c00080090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32566 : (runProg 6 (evenMask 217) (s32566,get4 s32566 0) p32566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h82 h84 h86 h88 h94 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R Z5307 u48 48) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1959,(R Z6583 u108 108),Z1959,Z1959⟩,⟨(R u49 Z2930 49),(R Z7300 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z178,(R Z4220 u84 84),Z178,Z178⟩,⟨Z1168,(R Z5779 u48 48),Z1168,Z1168⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z7482 u108 108),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4780 u48 48) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1418,(R Z6063 u98 98),Z1418,Z1418⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6894 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7686 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z581,Z5030,Z581,Z581⟩,⟨Z1825,Z6319,Z1825,Z1825⟩,⟨Z2668,(R Z7016 u104 104),Z2668,Z2668⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u17 17),Z5506,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2027 u104 104),Z6616,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2988 u42 42),(R Z7342 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4406 u48 48),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1274,(R Z5832 u48 48),Z1274,Z1274⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6774 u108 108),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3188,(R (R Z7592 u98 98) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R Z4904 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1533 94),Z6099,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2526 113),(R Z6934 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z7750 u98 98) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z621 15),Z5136,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6416,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2697 u84 84),Z7053,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z984 18),(R Z5577 u48 48),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2055 u48 48),(R (R Z6648 u104 104) u118 118),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u106 Z3010 106),(R Z7413 u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z275,(R Z4576 u48 48),Z275,Z275⟩,⟨(R Z1311 u30 30),Z5918,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2344,(R (R Z6822 u92 92) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z7630 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4935 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6151 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6969 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z7788 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z693,(R Z5225 u84 84),Z693,Z693⟩,⟨Z1906,(R (R Z6468 u92 92) u104 104),Z1906,Z1906⟩,⟨Z2767,Z7098,Z2767,Z2767⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4124 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5649 u48 48),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2135,(R (R Z6683 u108 108) u118 118),Z2135,Z2135⟩,⟨Z3068,(R Z7447 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),Z4692,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z6011 u108 108),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u106 Z2381 106),(R (R Z6864 u104 104) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3324,(R (R Z7662 u92 92) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z539 79),Z4982,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1799,Z6264,Z1799,Z1799⟩,⟨Z2619,(R Z6997 u98 98),Z2619,Z2619⟩,⟨Z3566,(R Z7831 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5254 u48 48) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,(R Z6548 u98 98),Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R (R Z7132 u98 98) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6591,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7320 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4240 u48 48) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5787,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2236 u108 108),(R Z6721 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7568 u92 92) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4822 u48 48),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1470 u30 30),(R Z6075 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6899 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3408,(R (R Z7736 u98 98) u108 108),Z3408,Z3408⟩⟩,⟨⟨Z586,(R Z5047 u48 48),Z586,Z586⟩,⟨Z1829,Z6327,Z1829,Z1829⟩,⟨Z2672,(R (R Z7020 u104 104) u118 118),Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z5528 u48 48),Z961,Z961⟩,⟨Z2033,(R Z6624 u118 118),Z2033,Z2033⟩,⟨Z2992,(R (R Z7360 u98 98) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,(R Z5853 u48 48),Z1286,Z1286⟩,⟨Z2318,(R Z6783 u98 98),Z2318,Z2318⟩,⟨(R Z3200 u30 30),Z7599,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z455,Z4920,Z455,Z455⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6120,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2530 113),Z6940,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7756 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),(R Z5179 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z7067,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3689⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,⟨Z1023,Z5593,Z1023,Z1023⟩,⟨Z2096,(R Z6656 u108 108),Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z7422,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z288,(R Z4608 u48 48),Z288,Z288⟩,⟨(R u94 Z1333 94),Z5960,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2356,(R (R Z6827 u92 92) u118 118),Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R (R Z7644 u92 92) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4962 u48 48),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1736 u42 42),Z6159,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R Z6974 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3510,(R (R Z7801 u104 104) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z697 u30 30),(R Z5234 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1913,(R Z6480 u92 92),Z1913,Z1913⟩,⟨Z2774,Z7104,Z2774,Z2774⟩,Z3737⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5683 u48 48),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u106 Z2181 106),Z6691,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3085,(R Z7454 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z335 79),(R Z4710 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1396,Z6019,Z1396,Z1396⟩,⟨(R u106 Z2386 106),(R Z6868 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3351,(R (R Z7669 u92 92) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z550 79),Z4990,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1812,Z6280,Z1812,Z1812⟩,⟨(R u113 Z2624 113),Z7001,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3577,(R (R Z7848 u108 108) u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5273 u48 48) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1933,(R Z6556 u98 98),Z1933,Z1933⟩,⟨Z2860,(R Z7155 u104 104),Z2860,Z2860⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u18 Z877 18) 22),Z5464,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1989,Z6599,Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z7331,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4356 u48 48),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1235,(R Z5807 u48 48),Z1235,Z1235⟩,⟨Z2241,Z6732,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7572 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4879 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),(R Z6083 u108 108),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R Z6920 u92 92),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3418,(R Z7742 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z591,Z5054,Z591,Z591⟩,⟨Z1833,Z6336,Z1833,Z1833⟩,⟨Z2681,Z7026,Z2681,Z2681⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z5548,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2040,(R Z6632 u104 104),Z2040,Z2040⟩,⟨(R u106 Z3001 106),(R Z7382 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z244,(R Z4500 u48 48),Z244,Z244⟩,⟨Z1291,(R Z5863 u48 48),Z1291,Z1291⟩,⟨Z2328,(R Z6791 u118 118),Z2328,Z2328⟩,⟨(R u94 Z3213 94),(R Z7615 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4925 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6132 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6959 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R (R Z7762 u98 98) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z657 79),(R Z5189 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1892,(R Z6443 u118 118),Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R Z7075 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R Z5621 u48 48),Z1063,Z1063⟩,⟨(R Z2108 u42 42),(R Z6667 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R Z7428 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4636 u48 48),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1362,(R Z5991 u98 98),Z1362,Z1362⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z6843 u98 98) u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3260 127),(R (R Z7649 u92 92) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4967,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1786,Z6167,Z1786,Z1786⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6979 u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3538,(R Z7817 u118 118),Z3538,Z3538⟩⟩,⟨⟨Z706,(R Z5239 u84 84),Z706,Z706⟩,⟨Z1920,(R Z6492 u92 92),Z1920,Z1920⟩,⟨(R u63 Z2826 63),(R Z7109 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3745⟩⟩,⟨⟨⟨Z161,Z4168,Z161,Z161⟩,⟨(R Z1154 u24 24),(R Z5704 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6699,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3093,(R Z7470 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z344 79),(R Z4718 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,Z6028,Z1403,Z1403⟩,⟨Z2390,(R Z6881 u118 118),Z2390,Z2390⟩,⟨Z3363,(R (R Z7676 u92 92) u118 118),Z3363,Z3363⟩⟩,⟨⟨(R u79 Z557 79),Z5000,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,(R Z6288 u118 118),Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z7007 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3587⟩,⟨⟨(R u15 Z741 15),(R (R Z5281 u48 48) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1937,(R (R Z6564 u98 98) u118 118),Z1937,Z1937⟩,⟨(R Z2883 u24 24),(R (R Z7165 u108 108) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,(R Z5484 u48 48),Z925,Z925⟩,⟨Z2016,Z6608,Z2016,Z2016⟩,⟨Z2965,(R (R Z7338 u92 92) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),Z4388,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1262,(R Z5813 u48 48),Z1262,Z1262⟩,⟨Z2262,(R Z6746 u118 118),Z2262,Z2262⟩,⟨(R u127 Z3165 127),(R Z7588 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4899 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u95 95),Z6091,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2515 49),(R Z6927 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R (R Z7746 u98 98) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5069 u48 48) u84 84),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1837,Z6348,Z1837,Z1837⟩,⟨Z2690,(R Z7032 u118 118),Z2690,Z2690⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3994,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z974 18),(R Z5562 u48 48),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2049,(R Z6640 u104 104),Z2049,Z2049⟩,⟨(R u106 Z3005 106),Z7392,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z262,Z4510,Z262,Z262⟩,⟨(R u18 Z1302 18),(R Z5870 u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2339,(R Z6816 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z7624 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4931 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6143 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),Z6965,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3493,(R (R Z7768 u98 98) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z669,(R Z5212 u84 84),Z669,Z669⟩,⟨Z1899,(R (R Z6456 u92 92) u98 98),Z1899,Z1899⟩,⟨(R Z2750 u118 118),(R Z7080 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),Z5640,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2115 106),(R Z6675 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R (R Z7432 u92 92) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4678 u48 48),Z300,Z300⟩,⟨Z1381,(R Z6003 u104 104),Z1381,Z1381⟩,⟨Z2377,(R Z6849 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3269 63),(R (R Z7655 u92 92) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,(R Z4975 u48 48),Z512,Z512⟩,⟨Z1791,(R Z6248 u92 92),Z1791,Z1791⟩,⟨(R u49 Z2597 49),(R Z6993 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u94 Z717 94),(R Z5245 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1925,(R Z6540 u98 98),Z1925,Z1925⟩,⟨(R u127 Z2841 127),(R Z7115 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨Z167,Z4188,Z167,Z167⟩,⟨(R u88 Z1161 88),Z5760,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,Z6707,Z2191,Z2191⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7477 u118 118),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z366,Z4737,Z366,Z366⟩,⟨Z1410,Z6043,Z1410,Z1410⟩,⟨Z2394,Z6888,Z2394,Z2394⟩,⟨Z3392,(R (R Z7681 u92 92) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z574,Z5020,Z574,Z574⟩,⟨Z1821,(R Z6304 u92 92),Z1821,Z1821⟩,⟨Z2664,(R Z7011 u108 108),Z2664,Z2664⟩,Z3594⟩,⟨⟨(R u79 Z751 79),(R (R Z5288 u48 48) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,(R Z6575 u104 104),Z1941,Z1941⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R Z7172 u118 118),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z5308 u48 48) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z6584 u108 108),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7302 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z180,(R Z4224 u84 84),Z180,Z180⟩,⟨Z1171,(R Z5783 u48 48),Z1171,Z1171⟩,⟨Z2229,Z6715,Z2229,Z2229⟩,⟨Z3124,(R Z7486 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z379 u24 24),(R Z4782 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1447,(R Z6064 u98 98),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6895,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R (R Z7687 u92 92) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z583,(R Z5032 u48 48),Z583,Z583⟩,⟨Z1826,Z6320,Z1826,Z1826⟩,⟨Z2669,(R (R Z7017 u104 104) u108 108),Z2669,Z2669⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u17 17),Z5511,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2028 u104 104),Z6619,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z7355 u98 98) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4408 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,(R Z5833 u48 48),Z1282,Z1282⟩,⟨Z2295,Z6776,Z2295,Z2295⟩,⟨Z3194,(R (R Z7595 u98 98) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4911,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1536 94),Z6100,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2527 113),(R Z6936 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z7751 u98 98) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z622 15),(R Z5153 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6420,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2698 u84 84),(R Z7061 u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z985 18),(R Z5581 u48 48),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2056 u48 48),(R Z6651 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u106 Z3011 106),(R Z7416 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z277,Z4592,Z277,Z277⟩,⟨(R u94 Z1320 94),Z5942,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2345,(R (R Z6824 u92 92) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3244 63),Z7631,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4936 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1733 u42 42),(R Z6152 u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2544 49),Z6970,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z7796 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z694 u30 30),(R Z5226 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1907,(R Z6472 u92 92),Z1907,Z1907⟩,⟨(R u22 Z2768 22),(R Z7100 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z5650,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u106 Z2168 106),(R (R Z6684 u108 108) u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3071,(R (R Z7448 u98 98) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4694 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z6012 u108 108),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2382,(R Z6865 u104 104),Z2382,Z2382⟩,⟨Z3326,(R (R Z7665 u92 92) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z543 79),(R Z4987 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1800,(R Z6268 u104 104),Z1800,Z1800⟩,⟨(R u113 Z2621 113),(R Z6998 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R (R Z7832 u104 104) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z730 15),(R Z5256 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,(R (R Z6551 u98 98) u108 108),Z1930,Z1930⟩,⟨(R u127 Z2852 127),(R Z7134 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z6592,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z7325 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z189,(R Z4252 u84 84),Z189,Z189⟩,⟨(R u88 Z1218 88),(R Z5792 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2237 u108 108),(R Z6724 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7569 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4845 u48 48),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1471 u30 30),(R Z6076 u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6900,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3410,(R Z7738 u98 98),Z3410,Z3410⟩⟩,⟨⟨Z588,(R Z5051 u48 48),Z588,Z588⟩,⟨Z1830,Z6328,Z1830,Z1830⟩,⟨Z2673,(R Z7021 u104 104),Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5542,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2034,Z6627,Z2034,Z2034⟩,⟨(R u106 Z2994 106),(R (R Z7378 u104 104) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4448,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R Z5857 u48 48),Z1287,Z1287⟩,⟨Z2319,(R Z6786 u104 104),Z2319,Z2319⟩,⟨(R Z3201 u30 30),(R Z7603 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,(R Z4922 u84 84),Z459,Z459⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z6123 u92 92),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6941 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7757 u98 98) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z5183 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,(R Z6432 u108 108),Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z7069,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1025 22),Z5608,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2104 u42 42),Z6660,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z7424 u92 92) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z291,Z4612,Z291,Z291⟩,⟨(R (R Z1338 u82 82) u92 92),Z5968,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2357,(R Z6828 u92 92),Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z499,Z4963,Z499,Z499⟩,⟨(R Z1737 u42 42),Z6160,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6975 u92 92) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3517,(R Z7806 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z702,(R Z5235 u84 84),Z702,Z702⟩,⟨Z1917,(R Z6484 u92 92),Z1917,Z1917⟩,⟨Z2806,(R Z7105 u118 118),Z2806,Z2806⟩,Z3738⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,⟨Z1129,(R Z5694 u48 48),Z1129,Z1129⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6692,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3086,(R Z7459 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),(R Z4712 u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,Z6020,Z1397,Z1397⟩,⟨(R u106 Z2387 106),(R Z6875 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3352,(R (R Z7670 u92 92) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z551 79),Z4992,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1813,Z6283,Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z7002 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,(R Z7852 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z737 15),(R Z5274 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1934,(R Z6559 u98 98),Z1934,Z1934⟩,⟨Z2871,(R (R Z7156 u104 104) u118 118),Z2871,Z2871⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5469 u48 48),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1990,Z6600,Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R (R Z7333 u92 92) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4370,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1236,Z5809,Z1236,Z1236⟩,⟨Z2250,(R Z6736 u92 92),Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z7573 u92 92) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4890 u48 48),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1481 94),(R Z6084 u108 108),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2509 49),(R Z6922 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R Z7743 u98 98) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z593,Z5056,Z593,Z593⟩,⟨Z1834,Z6340,Z1834,Z1834⟩,⟨Z2684,(R Z7028 u108 108),Z2684,Z2684⟩,Z3645⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3885,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z969,Z5550,Z969,Z969⟩,⟨Z2042,(R (R Z6635 u104 104) u108 108),Z2042,Z2042⟩,⟨Z3002,(R Z7386 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z247,Z4502,Z247,Z247⟩,⟨(R u18 Z1296 18),(R Z5864 u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2329,(R Z6806 u92 92),Z2329,Z2329⟩,⟨(R u94 Z3222 94),(R Z7617 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4927 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1659,Z6136,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z6961 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R (R Z7764 u98 98) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z658 79),Z5190,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1893,(R Z6444 u118 118),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z7076,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4086,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,Z5623,Z1065,Z1065⟩,⟨(R u106 Z2110 106),(R Z6668 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R (R Z7429 u92 92) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4640,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1363,(R Z5992 u98 98),Z1363,Z1363⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6845 u98 98),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R (R Z7650 u92 92) u98 98) u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u106 Z504 106),Z4969,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1787,Z6168,Z1787,Z1787⟩,⟨(R u113 Z2569 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3539,(R (R Z7821 u104 104) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u94 Z714 94),(R Z5241 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1922,(R Z6535 u98 98),Z1922,Z1922⟩,⟨(R u127 Z2834 127),(R Z7110 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩⟩,⟨⟨⟨Z163,(R Z4176 u48 48),Z163,Z163⟩,⟨(R u88 Z1156 88),(R Z5757 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6700,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3094,(R Z7471 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z346 79),(R Z4720 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,Z6031,Z1404,Z1404⟩,⟨(R u106 Z2391 106),(R Z6883 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3365,(R (R Z7678 u92 92) u108 108),Z3365,Z3365⟩⟩,⟨⟨Z562,Z5013,Z562,Z562⟩,⟨Z1818,Z6291,Z1818,Z1818⟩,⟨(R u113 Z2636 113),Z7008,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R Z5282 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1938,(R Z6567 u98 98),Z1938,Z1938⟩,⟨(R Z2884 u24 24),(R Z7166 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z5499 u48 48),Z926,Z926⟩,⟨Z2019,(R Z6611 u108 108),Z2019,Z2019⟩,⟨Z2969,(R Z7339 u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z213 1),Z4392,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1264,Z5814,Z1264,Z1264⟩,⟨(R (R Z2263 u42 42) u48 48),Z6764,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u127 Z3166 127),(R Z7589 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4900 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z6092,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u49 Z2518 49),Z6929,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R Z7747 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5071 u84 84),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1838,(R Z6404 u92 92),Z1838,Z1838⟩,⟨Z2694,Z7033,Z2694,Z2694⟩,Z3663⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3996,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z978,Z5564,Z978,Z978⟩,⟨(R Z2051 u48 48),(R Z6643 u104 104),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3006,(R Z7395 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u22 Z263 22),Z4512,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u18 Z1303 18),(R Z5871 u48 48),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2341,Z6817,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R (R Z7625 u108 108) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z486,(R Z4932 u84 84),Z486,Z486⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6966 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z7774 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z671,(R (R Z5218 u48 48) u84 84),Z671,Z671⟩,⟨Z1900,(R Z6460 u92 92),Z1900,Z1900⟩,⟨(R u22 Z2757 22),Z7081,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4106 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R Z5643 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2116 106),(R Z6676 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z7433 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4680 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z6004 u104 104),Z1382,Z1382⟩,⟨Z2378,(R Z6851 u108 108),Z2378,Z2378⟩,⟨Z3317,(R Z7657 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),Z4976,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1796,(R Z6255 u98 98),Z1796,Z1796⟩,⟨(R u49 Z2598 49),(R (R Z6994 u98 98) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R (R Z7826 u104 104) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R Z719 u80 80),(R Z5246 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1926,(R (R Z6543 u98 98) u104 104),Z1926,Z1926⟩,⟨(R u127 Z2846 127),(R (R Z7116 u92 92) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩,⟨⟨⟨Z172,(R Z4202 u84 84),Z172,Z172⟩,⟨(R u88 Z1162 88),(R Z5764 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2192,Z6708,Z2192,Z2192⟩,⟨(R (R Z3119 u92 92) u128 128),Z7478,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4747 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1414,Z6044,Z1414,Z1414⟩,⟨Z2398,(R Z6889 u92 92),Z2398,Z2398⟩,⟨Z3393,(R Z7682 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z575,(R Z5025 u48 48),Z575,Z575⟩,⟨Z1822,(R Z6311 u98 98),Z1822,Z1822⟩,⟨Z2665,Z7012,Z2665,Z2665⟩,Z3595⟩,⟨⟨(R u79 Z753 79),(R (R Z5299 u48 48) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,(R Z6576 u104 104),Z1942,Z1942⟩,⟨Z2912,Z7294,Z2912,Z2912⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z5309 u48 48) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6587,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2940 113),Z7304,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z182,(R Z4232 u84 84),Z182,Z182⟩,⟨(R Z1181 u95 95),(R Z5784 u48 48),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2231,Z6716,Z2231,Z2231⟩,⟨(R u63 Z3127 63),Z7487,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4809 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1468 u30 30),Z6068,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6896 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3401,(R Z7733 u98 98),Z3401,Z3401⟩⟩,⟨⟨Z584,Z5033,Z584,Z584⟩,⟨Z1827,(R Z6323 u104 104),Z1827,Z1827⟩,⟨Z2670,(R Z7018 u104 104),Z2670,Z2670⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u17 17),Z5515,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2029,Z6620,Z2029,Z2029⟩,⟨(R Z2990 u42 42),(R (R Z7357 u98 98) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4412,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R Z5834 u48 48),Z1283,Z1283⟩,⟨Z2300,(R Z6777 u118 118),Z2300,Z2300⟩,⟨Z3198,(R Z7596 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R Z4917 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z6108,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2528 113),Z6937,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z634 15),(R Z5161 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6423 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2699 u84 84),Z7065,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4034 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z986 18),(R Z5582 u48 48),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2083,(R Z6652 u104 104),Z2083,Z2083⟩,⟨Z3013,(R Z7418 u108 108),Z3013,Z3013⟩⟩,⟨⟨Z282,Z4600,Z282,Z282⟩,⟨(R u94 Z1321 94),Z5955,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2347,(R Z6825 u92 92),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7632 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z496,Z4952,Z496,Z496⟩,⟨(R Z1734 u42 42),Z6155,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6972 u92 92) u98 98),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3506,(R (R Z7798 u104 104) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5231 u48 48) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1911,(R (R Z6476 u92 92) u108 108),Z1911,Z1911⟩,⟨(R u22 Z2769 22),Z7101,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3733⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨(R u22 Z1086 22),Z5663,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2169 106),(R Z6687 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3074,(R Z7450 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z328 79),(R Z4696 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6015,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2383,(R Z6866 u104 104),Z2383,Z2383⟩,⟨Z3327,(R (R Z7667 u92 92) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z544 79),Z4988,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1808,Z6272,Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R (R Z6999 u98 98) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,(R (R Z7846 u108 108) u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z731 15),(R Z5268 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,(R (R Z6552 u98 98) u108 108),Z1931,Z1931⟩,⟨Z2855,(R Z7136 u98 98),Z2855,Z2855⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u18 Z875 18) 22),Z5421,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1977,(R Z6595 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7326,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4316,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5793,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2238 u108 108),(R Z6726 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7570 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4864 u48 48),Z406,Z406⟩,⟨(R u94 Z1478 94),Z6079,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6917,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3412,(R (R Z7739 u98 98) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z589,(R Z5052 u48 48),Z589,Z589⟩,⟨Z1831,(R Z6332 u108 108),Z1831,Z1831⟩,⟨Z2678,Z7024,Z2678,Z2678⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z5545,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2036,Z6628,Z2036,Z2036⟩,⟨Z2995,(R Z7380 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z238 65),(R Z4456 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,(R Z5858 u48 48),Z1288,Z1288⟩,⟨Z2326,(R Z6788 u108 108),Z2326,Z2326⟩,⟨Z3209,Z7604,Z3209,Z3209⟩⟩,⟨⟨Z471,(R Z4923 u84 84),Z471,Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6124 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6943,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R (R Z7760 u98 98) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z648 79),(R Z5187 u48 48),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,Z6436,Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z7070 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1027 22),(R Z5613 u48 48),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2105 u42 42),Z6663,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R Z7425 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4620,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨Z2358,(R Z6839 u98 98),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R (R (R Z7647 u92 92) u98 98) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4964,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1765,(R Z6163 u118 118),Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z6976 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,(R (R Z7810 u108 108) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u94 Z703 94),(R Z5237 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1918,(R (R Z6487 u92 92) u118 118),Z1918,Z1918⟩,⟨(R u63 Z2814 63),Z7106,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,⟨(R Z1151 u24 24),(R Z5702 u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6695 u118 118),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3087,Z7460,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z341 79),(R Z4714 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R Z6023 u118 118),Z1398,Z1398⟩,⟨Z2388,(R (R Z6876 u108 108) u118 118),Z2388,Z2388⟩,⟨Z3355,(R (R (R Z7671 u92 92) u104 104) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z555 79),(R Z4998 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1814,Z6284,Z1814,Z1814⟩,⟨(R u113 Z2633 113),Z7003,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩,⟨⟨(R u15 Z738 15),(R Z5275 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1935,(R Z6560 u98 98),Z1935,Z1935⟩,⟨(R Z2881 u24 24),(R Z7157 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5477 u48 48),Z917,Z917⟩,⟨Z2001,(R Z6603 u104 104),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7334 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R Z1259 u17 17),(R Z5811 u48 48),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2251,(R Z6738 u98 98),Z2251,Z2251⟩,⟨(R u127 Z3163 127),(R (R Z7576 u92 92) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z429,(R Z4894 u48 48),Z429,Z429⟩,⟨(R u94 Z1482 94),Z6087,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2511 49),(R Z6925 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R Z7744 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5060 u84 84),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1835,(R Z6343 u118 118),Z1835,Z1835⟩,⟨Z2685,(R (R Z7029 u108 108) u118 118),Z2685,Z2685⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z972 18),(R Z5555 u48 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2043,(R (R Z6636 u104 104) u108 108),Z2043,Z2043⟩,⟨(R u106 Z3003 106),(R Z7389 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u22 Z250 22),Z4504,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u18 Z1297 18),(R Z5865 u48 48),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2330,Z6809,Z2330,Z2330⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7621 u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4928 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6962,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R (R Z7766 u98 98) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z659 79),Z5192,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,⟨(R u113 Z2744 113),(R Z7077 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1069,(R Z5628 u48 48),Z1069,Z1069⟩,⟨(R u106 Z2112 106),Z6671,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R Z7430 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4648,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1364,Z5996,Z1364,Z1364⟩,⟨(R Z2372 u48 48),(R (R Z6846 u98 98) u118 118),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3265 63),(R (R Z7651 u92 92) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4970,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1788,Z6236,Z1788,Z1788⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6981 u92 92),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3540,(R (R Z7823 u104 104) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z715,(R (R Z5243 u48 48) u84 84),Z715,Z715⟩,⟨Z1923,(R Z6536 u98 98),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R (R Z7111 u92 92) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3747⟩⟩,⟨⟨⟨Z164,Z4180,Z164,Z164⟩,⟨(R u88 Z1158 88),Z5758,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6703 u118 118),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3096,(R (R Z7472 u104 104) u118 118),Z3096,Z3096⟩⟩,⟨⟨Z349,Z4732,Z349,Z349⟩,⟨Z1408,Z6032,Z1408,Z1408⟩,⟨(R u106 Z2392 106),Z6885,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3368,(R (R Z7679 u92 92) u108 108),Z3368,Z3368⟩⟩,⟨⟨Z565,(R Z5017 u48 48),Z565,Z565⟩,⟨Z1819,Z6292,Z1819,Z1819⟩,⟨Z2645,(R Z7009 u104 104),Z2645,Z2645⟩,Z3591⟩,⟨⟨(R u79 Z748 79),(R Z5283 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1939,(R Z6568 u98 98),Z1939,Z1939⟩,⟨(R Z2885 u24 24),(R Z7170 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u17 17),(R Z5503 u48 48),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2024 u104 104),(R Z6612 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R Z7340 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z218,Z4400,Z218,Z218⟩,⟨Z1265,(R Z5824 u48 48),Z1265,Z1265⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6767 u92 92),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3175,(R (R Z7590 u98 98) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z4901,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z6095 u118 118),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6930 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3439,(R (R Z7748 u98 98) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5100,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1854,(R Z6411 u98 98),Z1854,Z1854⟩,⟨(R Z2695 u84 84),(R Z7034 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R Z5573 u48 48),Z979,Z979⟩,⟨(R Z2052 u48 48),(R Z6644 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u106 Z3007 106),Z7396,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u22 Z267 22),Z4560,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1304,Z5872,Z1304,Z1304⟩,⟨Z2342,(R (R Z6819 u92 92) u98 98),Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z7626 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z488,(R (R Z4933 u48 48) u84 84),Z488,Z488⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6967,Z2541,Z2541⟩,⟨Z3496,(R (R Z7777 u104 104) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z5220 u84 84),Z689,Z689⟩,⟨Z1901,(R Z6464 u92 92),Z1901,Z1901⟩,⟨(R u22 Z2763 22),(R Z7095 u92 92),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R Z5647 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,(R Z6679 u108 108),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7444 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4684,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,Z6007,Z1387,Z1387⟩,⟨(R u106 Z2379 106),Z6853,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3318,(R (R Z7658 u92 92) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),Z4978,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1797,(R Z6256 u98 98),Z1797,Z1797⟩,⟨(R u49 Z2607 49),(R Z6995 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3561,(R (R Z7828 u104 104) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z726 15),(R Z5248 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1927,(R (R Z6544 u98 98) u104 104),Z1927,Z1927⟩,⟨(R u127 Z2847 127),(R Z7117 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨Z174,(R Z4214 u84 84),Z174,Z174⟩,⟨(R u88 Z1165 88),(R Z5775 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2193,(R Z6711 u118 118),Z2193,Z2193⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),(R Z7480 u108 108),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4770 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1415 u32 32),Z6052,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,(R Z6891 u98 98),Z2401,Z2401⟩,⟨Z3394,(R (R Z7683 u92 92) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z579,Z5026,Z579,Z579⟩,⟨Z1823,(R Z6312 u98 98),Z1823,Z1823⟩,⟨Z2666,(R Z7014 u118 118),Z2666,Z2666⟩,Z3596⟩,⟨⟨(R u79 Z755 79),(R Z5301 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1943,Z6579,Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R Z7295 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3847,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6588,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z7305 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z185,(R (R Z4238 u48 48) u84 84),Z185,Z185⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5785 u48 48),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2235,(R Z6719 u92 92),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z7488 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4816,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1469 u30 30),Z6071,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6898,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3405,(R (R Z7734 u98 98) u104 104),Z3405,Z3405⟩⟩,⟨⟨Z585,(R Z5043 u48 48),Z585,Z585⟩,⟨Z1828,(R Z6324 u104 104),Z1828,Z1828⟩,⟨Z2671,(R Z7019 u104 104),Z2671,Z2671⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R Z5517 u48 48),Z960,Z960⟩,⟨Z2031,(R Z6623 u118 118),Z2031,Z2031⟩,⟨(R Z2991 u42 42),(R Z7359 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z4420,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,Z5835,Z1285,Z1285⟩,⟨Z2317,(R Z6781 u92 92),Z2317,Z2317⟩,⟨(R Z3199 u30 30),Z7597,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4918,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6112,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2529 113),(R Z6939 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7753 u98 98) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),(R Z5168 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6424 u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2700,(R Z7066 u118 118),Z2700,Z2700⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4036 u48 48),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z995 u24 24),(R Z5583 u48 48),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2095,(R Z6655 u108 108),Z2095,Z2095⟩,⟨Z3018,(R Z7421 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z286,(R Z4606 u48 48),Z286,Z286⟩,⟨Z1324,Z5959,Z1324,Z1324⟩,⟨Z2348,(R Z6826 u92 92),Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R (R Z7643 u92 92) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z497,Z4956,Z497,Z497⟩,⟨Z1735,Z6156,Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R Z6973 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3508,(R Z7800 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R Z696 u30 30),(R Z5232 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1912,(R Z6479 u92 92),Z1912,Z1912⟩,⟨(R u22 Z2773 22),(R Z7102 u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3735⟩⟩,⟨⟨⟨Z147,Z4138,Z147,Z147⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5668 u48 48),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u106 Z2172 106),(R Z6688 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3080,(R (R Z7451 u98 98) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z331 79),Z4700,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1393 u95 95),Z6016,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2385 106),(R (R Z6867 u104 104) u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3328,(R (R (R Z7668 u92 92) u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z545 79),Z4989,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1809,(R Z6276 u108 108),Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R Z7000 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7847 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),(R Z5269 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,(R Z6555 u98 98),Z1932,Z1932⟩,⟨Z2859,Z7144,Z2859,Z2859⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3858,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z876 18) 22),(R Z5427 u48 48),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1978,(R Z6596 u118 118),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R Z7330 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4354 u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5803 u48 48),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2240 u108 108),(R Z6729 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7571 u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4872 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),Z6080,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6919,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3417,(R (R Z7741 u98 98) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z590,(R Z5053 u48 48),Z590,Z590⟩,⟨Z1832,Z6335,Z1832,Z1832⟩,⟨Z2679,(R Z7025 u118 118),Z2679,Z2679⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5547 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2037,(R Z6631 u104 104),Z2037,Z2037⟩,⟨(R u106 Z2997 106),(R (R Z7381 u104 104) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4484,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1290 18),(R Z5859 u48 48),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2327,Z6790,Z2327,Z2327⟩,⟨(R u94 Z3210 94),Z7611,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z480,(R Z4924 u84 84),Z480,Z480⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6131 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6945,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R (R (R Z7761 u98 98) u108 108) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),(R Z5188 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,Z6440,Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z7073,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4054 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1049 u17 17),Z5615,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2107 u42 42),Z6664,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R (R Z7427 u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z295,(R Z4634 u48 48),Z295,Z295⟩,⟨Z1343,(R Z5984 u92 92),Z1343,Z1343⟩,⟨Z2368,(R (R Z6841 u98 98) u104 104),Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R (R Z7648 u92 92) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4966,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1770,(R Z6164 u118 118),Z1770,Z1770⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6977 u92 92) u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3536,(R Z7813 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u94 Z705 94),(R Z5238 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1919,(R (R Z6488 u92 92) u118 118),Z1919,Z1919⟩,⟨(R u63 Z2815 63),(R (R Z7108 u92 92) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,⟨(R Z1153 u24 24),(R Z5703 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6696 u118 118),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3091,(R (R Z7469 u104 104) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z343 79),(R Z4716 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1402,Z6027,Z1402,Z1402⟩,⟨Z2389,(R Z6877 u108 108),Z2389,Z2389⟩,⟨Z3359,(R (R Z7672 u92 92) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z556 79),Z4999,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1815,(R Z6287 u118 118),Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R Z7004 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3585⟩,⟨⟨(R u15 Z739 15),(R Z5276 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1936,(R (R Z6563 u98 98) u118 118),Z1936,Z1936⟩,⟨(R Z2882 u24 24),(R Z7164 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5479,Z922,Z922⟩,⟨Z2015,(R Z6604 u104 104),Z2015,Z2015⟩,⟨Z2961,(R (R Z7336 u92 92) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),Z4384,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u17 17),(R Z5812 u48 48),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2252,(R Z6743 u108 108),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z7577 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4898 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z6088,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6926,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,(R Z7745 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5063 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1836,(R Z6344 u118 118),Z1836,Z1836⟩,⟨Z2687,(R Z7030 u108 108),Z2687,Z2687⟩,Z3651⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3980,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z973 18),Z5560,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2046,(R Z6639 u104 104),Z2046,Z2046⟩,⟨Z3004,(R (R Z7390 u108 108) u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u22 Z261 22),Z4508,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1298,(R Z5869 u48 48),Z1298,Z1298⟩,⟨Z2338,(R Z6813 u108 108),Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z7622,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4929 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6964 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7767 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z660 79),(R Z5209 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1896,(R (R Z6455 u92 92) u98 98),Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z7079,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R Z5639 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2113 106),Z6672,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R Z7431 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4676,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1366,Z5999,Z1366,Z1366⟩,⟨(R u106 Z2375 106),(R Z6847 u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3266 63),(R (R Z7653 u92 92) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z506,Z4973,Z506,Z506⟩,⟨Z1789,Z6244,Z1789,Z1789⟩,⟨Z2594,(R Z6992 u98 98),Z2594,Z2594⟩,⟨Z3553,(R (R Z7824 u104 104) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u94 Z716 94),(R Z5244 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1924,(R Z6539 u98 98),Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R (R Z7113 u92 92) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3749⟩⟩,⟨⟨⟨Z165,Z4184,Z165,Z165⟩,⟨(R u88 Z1159 88),Z5759,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R Z6704 u118 118),Z2189,Z2189⟩,⟨Z3099,(R Z7473 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z353,(R Z4734 u84 84),Z353,Z353⟩,⟨Z1409,Z6040,Z1409,Z1409⟩,⟨(R u106 Z2393 106),Z6886,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3380,(R (R (R Z7680 u92 92) u108 108) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z569,Z5019,Z569,Z569⟩,⟨Z1820,Z6300,Z1820,Z1820⟩,⟨Z2647,Z7010,Z2647,Z2647⟩,Z3593⟩,⟨⟨(R u79 Z750 79),(R Z5284 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1940,Z6572,Z1940,Z1940⟩,⟨(R u88 Z2892 88),Z7171,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z939 u17 17),(R Z5504 u48 48),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2025 u104 104),Z6615,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R (R Z7341 u92 92) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4404,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R Z5828 u48 48),Z1268,Z1268⟩,⟨(R Z2266 u42 42),(R Z6772 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3177,(R Z7591 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4903,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z6096 u118 118),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2525 113),Z6931,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R (R Z7749 u98 98) u104 104) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z5111 u48 48),Z618,Z618⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6412 u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2696 u84 84),(R Z7036 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3666⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4016,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z980,Z5576,Z980,Z980⟩,⟨Z2053,(R (R Z6647 u104 104) u118 118),Z2053,Z2053⟩,⟨(R u106 Z3008 106),(R Z7397 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z269,(R Z4574 u48 48),Z269,Z269⟩,⟨(R u18 Z1308 18),Z5874,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2343,(R Z6820 u92 92),Z2343,Z2343⟩,⟨(R u63 Z3240 63),Z7629,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4934 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6968,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z7779 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z692 u30 30),(R Z5222 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1905,(R (R Z6467 u92 92) u104 104),Z1905,Z1905⟩,⟨(R u22 Z2766 22),(R Z7097 u98 98),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R Z5648 u48 48),Z1075,Z1075⟩,⟨Z2122,(R Z6680 u108 108),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4688,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6008,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u106 Z2380 106),(R Z6858 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,(R (R Z7660 u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),Z4981,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1798,Z6260,Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R (R Z6996 u98 98) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R (R Z7830 u104 104) u118 118),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z727 15),(R Z5249 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,(R Z6547 u98 98),Z1928,Z1928⟩,⟨(R u127 Z2849 127),(R (R Z7130 u98 98) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩⟩,⟨⟨⟨Z176,(R Z4216 u84 84),Z176,Z176⟩,⟨Z1167,Z5776,Z1167,Z1167⟩,⟨Z2198,(R Z6712 u118 118),Z2198,Z2198⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z7481 u108 108) u118 118),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4774 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1417 u32 32),(R Z6056 u92 92),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6892,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z7685 u92 92) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z580,Z5027,Z580,Z580⟩,⟨Z1824,Z6316,Z1824,Z1824⟩,⟨Z2667,Z7015,Z2667,Z2667⟩,Z3613⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5303 u48 48) u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1944,Z6580,Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z7297 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32566 ok32566)
