import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 127552744914956) (lf 57349)) (node (lf 1564815) (lf 16913031292) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 8855337961075482624028) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 9298140907827865796680) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490135177) (lf 3375433) (lf 111061815083046) (lf 13490135177)) (node (lf 61026049777679) (lf 1135017070347386952) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468997) (lf 138550948364346) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 12818939916) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 134155988795496) (lf 1224996691971768328)) (node (lf 93696104730988573316399126) (lf 7379535378184181071888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248573974) (lf 8265060175009817395246) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122665) (lf 945847187588923430) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393353) (lf 900809545872900120) (lf 9003056051943247773766) (lf 12416393353)) (node (lf 68723570860061) (lf 927825091357048856) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 8855401025763917086774) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 91268592222216) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3211559) (lf 7305793435686459179020) (lf 1597575)) (node (lf 15100813469) (lf 900827139937992756) (lf 15100813469) (lf 15100813469)) (node (lf 13490512069) (lf 8855419025868775440412) (lf 13490512069) (lf 13490512069)) (node (lf 16712081641) (lf 8855446073854818779212) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624270987) (lf 3539279) (lf 103366038880306) (lf 13624270987)) (node (lf 16174669969) (lf 1080981569252753494) (lf 16174669969) (lf 16174669969)) (node (lf 13893165199) (lf 136352864600136) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 97862910623764) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3375485) (lf 7305793459875714990136) (lf 5570207763)) (node (lf 35737953558581) (lf 9298077826646756917264) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 837768491032854580) (lf 1843401) (lf 1843401)) (node (lf 9445854497302812360888) (lf 1099000916973879352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 10940022812) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 9150512885654113337368) (lf 532543) (lf 532543)) (node (lf 942187) (lf 9298167921729048674362) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 8560054936911655288840) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 107761535877253) (lf 3309875) (lf 11140382740) (lf 107761535877253)) (node (lf 11745419399) (lf 927848737836482614) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 9150666042126304673878) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 3244381) (lf 12348915768) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 5756068777307456864272) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101173905) (lf 131955757547606) (lf 15101173905) (lf 15101173905)) (node (lf 136905641320629) (lf 12819251250) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836929063844724740) (lf 878285499884830736) (lf 882808888305942588) (lf 10182836929063844724740)) (node (lf 16711622837) (lf 9297861658262689251352) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 7896125296833490157620) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 108858899685446) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 13087653934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 113260167282716) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 963883575726948416) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 882780301003620360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3440961) (lf 891820483057057812) (lf 1122313)) (node (lf 127555698213000) (lf 109962102112320) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410282221707) (lf 12214337590) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 12818907144) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3309923) (lf 127556637229126) (lf 9731956875)) (node (lf 103916265447603) (lf 112159850332176) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512453668972421186) (lf 8264952088618760306734) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 14093639762) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 963877532305375248) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 138001394393243) (lf 6715425574329711493144) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 927841584031465526) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946164) (lf 127550597431391) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 188431) (lf 13691543628) (lf 188431) (lf 188431)) (node (lf 13758931077) (lf 819740898383806492) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 1135030259721961536) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 9003056017858387312648) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3473689) (lf 7231952416195958210572) (lf 155655)) (node (lf 2214830105) (lf 900827139535339566) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 7896125283639350624284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 9150666034429723279432) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1812045835) (lf 3539273) (lf 11140956198) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 1008918479804039244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980293) (lf 14362001472) (lf 13758980293) (lf 13758980293)) (node (lf 17248952553) (lf 1004410478438940684) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187983) (lf 3178869) (lf 7305793449980110340134) (lf 1187983)) (node (lf 101717107859607) (lf 981863889644290064) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 8855446057362144362542) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 1004403883919212594) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378251) (lf 927831143637172248) (lf 1044946171472969802) (lf 1946378251)) (node (lf 68723570810909) (lf 1116976278525181976) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337444088922204) (lf 9150666024534118629430) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 103363220307976) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3326247) (lf 882782500026875916) (lf 1597587)) (node (lf 319523) (lf 981891933230809140) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 9150593952646429409308) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 9298239989218691383372) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 115460666966066) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 1008926176385433690) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174932173) (lf 119860458373196) (lf 16174932173) (lf 16174932173)) (node (lf 16846315699) (lf 108858027065364) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 3539325) (lf 882806689282687032) (lf 14161207443)) (node (lf 66524816023607) (lf 8265123208911926280208) (lf 66524816023607) (lf 66524816023607)) (node (lf 1646745) (lf 918833285130879028) (lf 1646745) (lf 1646745)) (node (lf 8389615707) (lf 909834883244310596) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 878300893853155356) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 9298140881439586730008) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 981894675969933376) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 828737104401334280) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 12616957972) (lf 4764803079)) (node (lf 100617059360903) (lf 1080963977066709046) (lf 100617059360903) (lf 100617059360903)) (node (lf 50032947060747) (lf 100067638165556) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788193594314408036) (lf 9298167939321234718810) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3318163) (lf 111063291478076) (lf 702640716170477700)) (node (lf 1482805) (lf 7526956208386795044880) (lf 1482805) (lf 1482805)) (node (lf 16174882961) (lf 131956025983066) (lf 16174882961) (lf 16174882961)) (node (lf 16980582645) (lf 12819333180) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910035) (lf 878297594512916496) (lf 909830484996472892) (lf 1677910035)) (node (lf 1531963) (lf 102264782405656) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 9298077846437966217268) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 111063493083210) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87971467575436) (lf 13087703092) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663171) (lf 131951865233436) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1135020364117164096) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 891787499184635912) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 107759387836436) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 123151745310784) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058124478226456770) (lf 117659958689846) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 1004400582565707784) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3260777) (lf 13556744266) (lf 13892706443)) (node (lf 103366442524850) (lf 123154966773776) (lf 103366442524850) (lf 103366442524850)) (node (lf 14698602707) (lf 900815587818078254) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 778332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1080971122617221136) (lf 9002920942854914785348) (lf 1253401)) (node (lf 138001260044443) (lf 8264952076524132401176) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718491165) (lf 1080963973643763766) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105000128700) (lf 6936606350433440595976) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1319067) (lf 14362894422) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 9150422815860589019164) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 7600977402648716738632) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 882782497342128140) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 8560117989505461846028) (lf 1106053)) (node (lf 2214797329) (lf 1008913530592428078) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 9150503880653881835548) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860028488) (lf 8265069198701746569292) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885902347) (lf 3260747) (lf 107763548586026) (lf 2885902347)) (node (lf 11745419407) (lf 981897981551394894) (lf 11745419407) (lf 11745419407)) (node (lf 112713499443340) (lf 16643981376) (lf 112713499443340) (lf 112713499443340)) (node (lf 7852679251) (lf 1004418175020449804) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 3375481) (lf 8560172049193664806954) (lf 10805715085)) (node (lf 135801968418967) (lf 1134986279256588304) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761481) (lf 819754092523339828) (lf 1761481) (lf 1761481)) (node (lf 16712130793) (lf 891817741928415288) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127827) (lf 981891931351760920) (lf 127550597431388) (lf 6107127827)) (node (lf 139100906021021) (lf 9150485864056349065240) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088922144) (lf 1008908577555349562) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 115457848393736) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 909804096717406220) (lf 1409359877)) (node (lf 1400995) (lf 1080971125033140276) (lf 1400995) (lf 1400995)) (node (lf 1646789) (lf 98967723868206) (lf 1646789) (lf 1646789)) (node (lf 8255266891) (lf 9298140911126400680014) (lf 8255266891) (lf 8255266891))) (node (node (lf 42333143932933) (lf 3424599) (lf 134152364916786) (lf 42333143932933)) (node (lf 100617462112403) (lf 1080987066810892384) (lf 100617462112403) (lf 100617462112403)) (node (lf 13893181585) (lf 138552156323916) (lf 13893181585) (lf 13893181585)) (node (lf 68727597867123) (lf 6376095764) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 945853788618670227) (lf 3441023) (lf 909828287046959160) (lf 945853788618670227)) (node (lf 66524279119897) (lf 85772107743256) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711753881) (lf 1008905279020466228) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 107759388057668) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 927848736091652124) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806208975238779568160) (lf 9150666008041444212760) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 1135017065582231616) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 7305757404690416893960) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 14093533204) (lf 11208302727)) (node (lf 1515687) (lf 102265520652346) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385855918146) (lf 112162266251316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 9298240000213807661152) (lf 7584211051) (lf 7584211051))) (node (node (lf 918820095354028164) (lf 3473761) (lf 134153036005436) (lf 918820095354028164)) (node (lf 33538661834773) (lf 8264843985735028801552) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080977173958426768) (lf 136354475212896) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712114357) (lf 14966882372) (lf 16712114357) (lf 16712114357))) (node (node (lf 3691175955) (lf 878304191582781456) (lf 103361341521980) (lf 3691175955)) (node (lf 67623924949035) (lf 113259898847256) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331868826) (lf 8855401024664405458996) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 1044950569250971730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103364831715468) (lf 13087752250) (lf 103364831715468) (lf 103364831715468)) (node (lf 11953940561512800755778) (lf 7527055294175667142684) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564549) (lf 1117010363385823296) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8560199052099731406856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277830) (lf 3260741) (lf 127550328897556) (lf 9740205143287027277830)) (node (lf 837765199679471754) (lf 927851485340483656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 1004413776705437704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 14093615186) (lf 7600842263877932630150)) (node (lf 134153036562613) (lf 6715425569931664982032) (lf 134153036562613) (lf 134153036562613)) (node (lf 1728709) (lf 1008901980485582894) (lf 1728709) (lf 1728709)) (node (lf 16577880279) (lf 15571083368) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 878287699444989976) (lf 9003056050843736145988) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 7379517368183718068248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788972978204) (lf 8265042165009354391606) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056863) (lf 8559919828922833928200) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 15033720928) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 963856087936139292) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 8855355999663247949896) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 97865930522636) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 846753701934104588) (lf 1597573)) (node (lf 6509830161) (lf 878301994975412276) (lf 6509830161) (lf 6509830161)) (node (lf 1477220814650114056) (lf 8855401011470265925660) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638257865) (lf 9298122895628379537484) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403029131) (lf 3408207) (lf 127554758180906) (lf 10403029131)) (node (lf 131403384971407) (lf 1117005970372755534) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893198023) (lf 117661166649416) (lf 13893198023) (lf 13893198023)) (node (lf 8255332403) (lf 1564692) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 3506553) (lf 7231970454783723536440) (lf 1204243)) (node (lf 9076653869361651925142) (lf 7896125277042280857616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255833) (lf 8264961099116549947444) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 1004418177973239864) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361555) (lf 1080971123154092056) (lf 10537361555) (lf 10537361555)) (node (lf 1135011022429913244) (lf 8265060162915189489688) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 827427) (lf 8265042167208377647162) (lf 827427) (lf 827427)) (node (lf 1958079) (lf 134149546344456) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 1044912086343974924) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 900819991971561526) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490495625) (lf 109962840309806) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 8265123247394833252438) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797112474035109892) (lf 3359067) (lf 111063023042616) (lf 9887797112474035109892)) (node (lf 102816619585683) (lf 1117024659922944112) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101173961) (lf 136353267253326) (lf 15101173961) (lf 15101173961)) (node (lf 13724936101522781798452) (lf 134155384815636) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 109964249595939) (lf 7305793462074738245692) (lf 29139004497941)) (node (lf 136901614297269) (lf 7526974227183351070744) (lf 136901614297269) (lf 136901614297269)) (node (lf 67626206978131) (lf 7527172400960118521908) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 1080971123422527516) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 102265050841116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 1008918473160097856) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 7305793433487435923464) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 16375513108) (lf 11208417415)) (node (lf 15637733513) (lf 981891933633462330) (lf 15637733513) (lf 15637733513)) (node (lf 99740291233317385788735498) (lf 123157382692916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 1564767) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3162467) (lf 127556503011396) (lf 5301739535)) (node (lf 64325524332597) (lf 100065222246416) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 138555109113976) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 13557555274) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282175639) (lf 918841536031588368) (lf 7453376426261984362564) (lf 12282175639)) (node (lf 103916399648923) (lf 131951596797976) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 8855446060660679245876) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1099000918718709842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 516129) (lf 1597504) (lf 516129) (lf 516129)) (node (lf 11953940561512599404548) (lf 7379508363183486566428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 134155989721284) (lf 1117012562409111616) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211529) (lf 945830695786921992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10268778629) (lf 3211591) (lf 101166210285606) (lf 10268778629)) (node (lf 8633913991695749628042) (lf 1008916280780783688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 113262180548666) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 1044909887320743944) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 15570108508) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 8264952072126085890064) (lf 30239992635415) (lf 30239992635415)) (node (lf 16376283332) (lf 7527172397661583638574) (lf 16376283332) (lf 16376283332)) (node (lf 16577650871) (lf 1826924) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 878301993096364056) (lf 8560235114981610897478) (lf 10268893321)) (node (lf 35738222026781) (lf 8855256894083166552088) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 9150503894947532996662) (lf 778331) (lf 778331)) (node (lf 974943) (lf 882780298318872584) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 16107724912) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 1134992876326354972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 8265069196502723313736) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 108861046964236) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 9396125708) (lf 90117)) (node (lf 1826959) (lf 878300895061114926) (lf 1826959) (lf 1826959)) (node (lf 8486466157489772093634) (lf 9150485866255372320796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738633) (lf 8855446071655795523656) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 115459861659686) (lf 7379382255801213173892)) (node (lf 11142112669538808283150) (lf 927853686511222860) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458639373) (lf 13422362688) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 9396019212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956877) (lf 3482023) (lf 16375513196) (lf 9731956877)) (node (lf 101717107957927) (lf 8264979093723850162192) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 9150503890549486485550) (lf 14430134471) (lf 14430134471)) (node (lf 66528306077753) (lf 91265841201190) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828750302635278472) (lf 900827138058944536) (lf 1098987168515063878) (lf 828750302635278472)) (node (lf 35738221977629) (lf 963853888912883736) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 8265123229802647207990) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 93467615510536) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3227943) (lf 7453367388276404027404) (lf 1204363)) (node (lf 10805780625) (lf 918841538447507508) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147973) (lf 9150566931048665137180) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 9150593979034708475980) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476885643) (lf 3162451) (lf 107764085456946) (lf 11476885643)) (node (lf 1974417) (lf 1080981571400237142) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 138551887888456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 105015708942356) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 3391869) (lf 7453367412465659838520) (lf 5570224147)) (node (lf 31339772813337) (lf 8265105194513416765456) (lf 31339772813337) (lf 31339772813337)) (node (lf 2040033) (lf 7379535397975390371892) (lf 2040033) (lf 2040033)) (node (lf 2056315) (lf 1044940129527726140) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 10469531676) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 9298086838244058185752) (lf 516155) (lf 516155)) (node (lf 942115) (lf 9298276008120105762874) (lf 942115) (lf 942115)) (node (lf 8658067553) (lf 6936804508817045258248) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3326259) (lf 11408850964) (lf 1105927)) (node (lf 15503581351) (lf 963877534855512118) (lf 15503581351) (lf 15503581351)) (node (lf 50033081294923) (lf 131953073193006) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930661) (lf 9298239994716249522262) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720901) (lf 3277149) (lf 134152767569976) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 83572547584016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174915729) (lf 136353804124246) (lf 16174915729) (lf 16174915729)) (node (lf 16980549875) (lf 14966734898) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931262867980292) (lf 878287698908119056) (lf 9002893916859104002108) (lf 10182836931262867980292)) (node (lf 136901614280857) (lf 95667712540696) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357895706) (lf 8043699249423435006004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1099000917913403462) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 12080021539) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 117658213859356) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1008919572671742016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 9002893888271801679880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 909834881834975252) (lf 13745036271623)) (node (lf 1400875) (lf 113260637044800) (lf 1400875) (lf 1400875)) (node (lf 129206375243915) (lf 109963377180726) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194319) (lf 9127583752) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3342691) (lf 13288439878) (lf 9731956871)) (node (lf 134702591025331) (lf 113259361976336) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470404365078690807826) (lf 8855247898978539700270) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 14966997074) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 981891930814890000) (lf 909834883042984004) (lf 14429642887)) (node (lf 102816351084699) (lf 810731500105793560) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057741) (lf 963870381587300406) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975676) (lf 630578715964833800) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 778263) (lf 13825761358) (lf 778263) (lf 778263)) (node (lf 125907840311429) (lf 7379517370382741323804) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 1117024657037197376) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 1098953083654602760) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 7305739392490930634764) (lf 155659)) (node (lf 2214830097) (lf 918841538044854318) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 8043699236229295472668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040712) (lf 9298276015816687157320) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885787659) (lf 3162443) (lf 134151559610406) (lf 2885787659)) (node (lf 11745452199) (lf 1117004870861127756) (lf 11745452199) (lf 11745452199)) (node (lf 13758980237) (lf 14630469696) (lf 13758980237) (lf 13758980237)) (node (lf 1974505) (lf 891817738975625228) (lf 1974505) (lf 1974505))) (node (node (lf 88520417976457) (lf 3277173) (lf 891803991859052582) (lf 88520417976457)) (node (lf 135802102669463) (lf 1008885487811166224) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9150593962542034059310) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417144) (lf 1004410480989077554) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 927848735823216664) (lf 1098989367538319434) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 1134990677303099416) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1585320401457348640) (lf 900822184887844922) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 107761266884616) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 9002893890470824935436) (lf 7158066364012550996100)) (node (lf 352291) (lf 1008905283517022260) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 9298167905236374257692) (lf 13490512009) (lf 13490512009)) (node (lf 7315742795) (lf 9298276018015710412876) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3293523) (lf 11946131506) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1080983770423492698) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893214353) (lf 123158993305676) (lf 13893214353) (lf 13893214353)) (node (lf 16309182643) (lf 122608834625556) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 3359103) (lf 891813887463702584) (lf 12013756563)) (node (lf 66524279136281) (lf 9298140877041540218896) (lf 66524279136281) (lf 66524279136281)) (node (lf 2039961) (lf 927840484519837748) (lf 2039961) (lf 2039961)) (node (lf 8389615675) (lf 1004413780731969604) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 878301993364799516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 8855446045267516456984) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1008916274136809536) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 13153894420) (lf 4765048839)) (node (lf 127005875364007) (lf 1080971125167358006) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 102266661453876) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144652) (lf 9298239996915272777818) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 12617220156) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 8264825971336519286800) (lf 33538930286643) (lf 33538930286643)) (node (lf 16175079569) (lf 136354072559706) (lf 16175079569) (lf 16175079569)) (node (lf 139104933028021) (lf 14966816828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1677910023) (lf 878300893047848976) (lf 909830486070214716) (lf 1677910023)) (node (lf 33539064487979) (lf 10201071640) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 8265069185507607035956) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558109) (lf 122609103372362) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103364831715482) (lf 12215148598) (lf 103364831715482) (lf 103364831715482)) (node (lf 1728707) (lf 136349911810076) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 981902372551442496) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 891787500258377736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 1044943972181000212) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 131952334995520) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 123157516910646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 882810539452432392) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3309929) (lf 127556905664586) (lf 11745222791)) (node (lf 1098981675520925874) (lf 131951059927056) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134419) (lf 918829986595995694) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 1826908) (lf 16712130803) (lf 16712130803))) (node (node (lf 13745439023113) (lf 1116982327450206224) (lf 1044942872669552708) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 8855247886883911794712) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861196) (lf 1116992771199598646) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 140754468896956) (lf 7231754255613330292744) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1319063) (lf 14631067738) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 900805692213428252) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 7896125307828606435400) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 909804095509004300) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 828739304498331660) (lf 1138821)) (node (lf 4362346521) (lf 1080971124630487086) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 9298077833243826683932) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 8043744298613848326220) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033385995) (lf 3293515) (lf 111062083518506) (lf 5033385995)) (node (lf 16040452263) (lf 1008919579315667022) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 16912449600) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 76972190040076) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187981) (lf 3424633) (lf 8560181056392919564330) (lf 1187981)) (node (lf 135801968320663) (lf 7527172381168909221904) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040023) (lf 7379517383576880857140) (lf 2040023) (lf 2040023)) (node (lf 16712130745) (lf 1004411580903374904) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107127819) (lf 1008895936929988632) (lf 134148204101724) (lf 6107127819)) (node (lf 139100905971869) (lf 9298059816646293913624) (lf 139100905971869) (lf 139100905971869)) (node (lf 2105569) (lf 1116994970222854202) (lf 2105569) (lf 2105569)) (node (lf 2023647) (lf 9127559176) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 8560199054298754662412) (lf 4630585349)) (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 15638012101) (lf 100067235512366) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 8855446074954330406990) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 103366441533496) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 1080987068958376032) (lf 133602945179827) (lf 133602945179827)) (node (lf 16175079631) (lf 117661569302606) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867061) (lf 127550328922132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496403) (lf 3506559) (lf 945857084065988664) (lf 15944596496403)) (node (lf 66524816023577) (lf 6641530511643681980440) (lf 66524816023577) (lf 66524816023577)) (node (lf 1117015867253129368) (lf 1080962874132135988) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599003) (lf 122608700719172) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 963877533110681628) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601592) (lf 95667980976156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 927853678659469376) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 846751502910849032) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 753684) (lf 13355786375)) (node (lf 1368201) (lf 900827140340645946) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 113261777895476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 9298276029010826690656) (lf 7584211047) (lf 7584211047))) (node (node (lf 918820095555379332) (lf 3490145) (lf 108864805060676) (lf 918820095555379332)) (node (lf 64325524299827) (lf 9297861653864642740240) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080987069697327248) (lf 138553498501216) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16980549861) (lf 13289119814) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 89619861864464) (lf 1098981670956793916) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 117657945423896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 9298122882434240004148) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 115455969452114) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270363) (lf 524323) (lf 270363) (lf 270363)) (node (lf 11953832472922519257092) (lf 8264925057125391384604) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443580645) (lf 1135024762163740736) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 909801898767892488) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143287027277828) (lf 3293509) (lf 7248510996) (lf 9740205143287027277828)) (node (lf 1053944579064422562) (lf 927851487487967304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679437) (lf 12482773050) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 945830694914506760) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3260781) (lf 127557442535506) (lf 1187857)) (node (lf 1499191) (lf 810727102059282448) (lf 1499191) (lf 1499191)) (node (lf 2007251) (lf 1080959575597252654) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 884799) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330320810210796666888) (lf 10939990040) (lf 1098986069003436100) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 7527091320773662916632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441746460) (lf 9150485880549023481910) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1007735) (lf 630578721870413832) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 15033172035) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 981870486714056732) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 9150503904843137646664) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 101164465455116) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560136003903971360780) (lf 1138823)) (node (lf 6510092321) (lf 878304193998700596) (lf 6510092321) (lf 6510092321)) (node (lf 1477237857281687560) (lf 9150548916650155622428) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175145189) (lf 8265123241897275113548) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476770955) (lf 3440975) (lf 11409391658) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135020368882270286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714443) (lf 119860189937736) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 778260) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 3539321) (lf 7305757431078695960632) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8043699229632225706000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711868617) (lf 8855256909476329340980) (lf 16711868617) (lf 16711868617)) (node (lf 17249018089) (lf 1044940129259290680) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361547) (lf 1116999920173121560) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198940) (lf 9150503878454858579992) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 9298059835337991585850) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 6789167505832317108232) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 76973062455308) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 900827140072210486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 112161863598126) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 9298140915524447191126) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797112474236461060) (lf 3391835) (lf 115461069619256) (lf 9887797112474236461060)) (node (lf 133603213631667) (lf 1117024662070427760) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174915785) (lf 138552290541646) (lf 16174915785) (lf 16174915785)) (node (lf 13724936103172250566708) (lf 12819152934) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29138736029701) (lf 113262784528419) (lf 7453367414664683094076) (lf 29138736029701)) (node (lf 12416639129) (lf 8043483061248158040088) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 8265042163909842763828) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 108864469696582) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 10469507100) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1080976068271767616) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 7453367386077380771848) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 828753594659684372) (lf 13355901063)) (node (lf 1515657) (lf 1008913531397734458) (lf 1515657) (lf 1515657)) (node (lf 120410416455883) (lf 131953475846196) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 630578720997998600) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3195235) (lf 13154222148) (lf 5301723147)) (node (lf 64325255864341) (lf 102264245534736) (lf 64325255864341) (lf 64325255864341)) (node (lf 63228026216531) (lf 6862999539014284247086) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513076) (lf 13556768842) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429659287) (lf 927831143100301328) (lf 7748524331441874059332) (lf 14429659287)) (node (lf 138001394393267) (lf 136349643374616) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 9298167918430513791028) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 127556167467100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 13422362659) (lf 778273) (lf 778273)) (node (lf 13758963909) (lf 7527082315773431414812) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 1135026961187029056) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 1044909887320719368) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13490004101) (lf 3260743) (lf 103365233573926) (lf 13490004101)) (node (lf 1433647) (lf 1080973872671359048) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 123157785346106) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 122604674187272) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 884828) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 819734301314039824) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 7600959373956556062766) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 16376127604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 878304192119652376) (lf 1044943972181180486) (lf 12416393367)) (node (lf 68723839311931) (lf 9150404799263056248856) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 9298077847537477845046) (lf 778327) (lf 778327)) (node (lf 909407) (lf 891787497707831304) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 16644333688) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 7527172387765978988572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 8265123239698251857992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195157) (lf 111060070252556) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 134149814779916) (lf 155653)) (node (lf 8191210140627507527822) (lf 878301994572759086) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 9298059818845317169180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 9150593976835685220424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3457353) (lf 11140825126) (lf 1138699)) (node (lf 11142328850567594852390) (lf 963882483530252364) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 13690830912) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 14966423564) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3506545) (lf 6789203551122010554406) (lf 9731956877)) (node (lf 101717107957911) (lf 918813493921579024) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 8265069182209072152622) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 1044926379995160614) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 918823944382414872) (lf 1044946171204436042) (lf 1269787)) (node (lf 68723839311925) (lf 1008889885857677336) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 8855446061760190873654) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 97865662087176) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3260711) (lf 882782498953134092) (lf 1335435)) (node (lf 15100813457) (lf 927848737702264884) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 9298140883638609985564) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 9298167931624653324364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624369291) (lf 3195219) (lf 108863597101106) (lf 13624369291)) (node (lf 16107552912) (lf 1117010368419266646) (lf 16107552912) (lf 16107552912)) (node (lf 13893214409) (lf 113263388508236) (lf 13893214409) (lf 13893214409)) (node (lf 16577880243) (lf 105015977410580) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3416479) (lf 882806688208945208) (lf 5570453523)) (node (lf 66524279136309) (lf 8855401004873196158992) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843353) (lf 8264979113515059462196) (lf 1843353) (lf 1843353)) (node (lf 8389615731) (lf 1098983325056270396) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 13087506460) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 9298122867041077215256) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 918844280247222336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 7231952413996934955016) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 11945787412) (lf 1006706695)) (node (lf 12282290311) (lf 981891933365026870) (lf 12282290311) (lf 12282290311)) (node (lf 58829174317131) (lf 136351119769646) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 8855446081551400173658) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479126669) (lf 3293533) (lf 107764756545596) (lf 112710479126669)) (node (lf 8929061900174174208146) (lf 6641512492847125954576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16175079625) (lf 138552827412566) (lf 16175079625) (lf 16175079625)) (node (lf 16443662517) (lf 12819300408) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931263069331460) (lf 10939924496) (lf 891816086486958140) (lf 10182836931263069331460)) (node (lf 16711622809) (lf 98966247473176) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 8265060178308352278580) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 945866978798223434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638221) (lf 12080930868) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 119857237147676) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1080977167783411776) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7453376393276635529224) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 107758314094612) (lf 13745036271621)) (node (lf 10994736881380318601250) (lf 123151745286179) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 129207314800843) (lf 112162400469046) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 14966390792) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3178857) (lf 134153707094086) (lf 13892722831)) (node (lf 134702859460787) (lf 117657408552976) (lf 134702859460787) (lf 134702859460787)) (node (lf 12470512451469747699730) (lf 7600878309163263246382) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896983) (lf 753727) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429905047) (lf 1008913528579162128) (lf 8560199085085080240196) (lf 14429905047)) (node (lf 138001260109995) (lf 7379508360984463310872) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555702301) (lf 981884780365217846) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975676) (lf 76974940848136) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 778255) (lf 13826023502) (lf 778255) (lf 778255)) (node (lf 15369543813) (lf 7527091322972686172188) (lf 15369543813) (lf 15369543813)) (node (lf 7986798631) (lf 1135039055815114816) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 9395404812) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 7453313345080875483148) (lf 286739)) (node (lf 4362346525) (lf 927848737299611694) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 8265060165114212745244) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 7896134317226884448332) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033271307) (lf 3195211) (lf 97867943788586) (lf 5033271307)) (node (lf 11745452175) (lf 1135019269370642508) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 15033172032) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105585) (lf 1004413776973873164) (lf 2105585) (lf 2105585))) (node (node (lf 9731940489) (lf 3309941) (lf 891803992932794406) (lf 9731940489)) (node (lf 100617327796375) (lf 1080943082922835984) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9298167915131978907694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 945860937054306354) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 963859940656201752) (lf 1044950569250947154) (lf 6107144219)) (node (lf 103916399665309) (lf 7527172385566955733016) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450695200) (lf 918836583665762362) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 108860778528776) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3195179) (lf 891789698207891468) (lf 1089541)) (node (lf 417827) (lf 1008913530995081268) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 9298239962830412316700) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 8265105228598277226574) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3342675) (lf 127555295051826) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 1117012567442522202) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101190345) (lf 131955086458956) (lf 15101190345) (lf 15101190345)) (node (lf 9224480056519836713138) (lf 122609103093780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 3383707) (lf 8560181064089500958776) (lf 14161240211)) (node (lf 35737953542169) (lf 9150593946049359642640) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711950537) (lf 963869282075672628) (lf 16711950537) (lf 16711950537)) (node (lf 8255135803) (lf 1004418178778546244) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 9150593950447406153752) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1080973869248479296) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 828737105475076104) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 13288128532) (lf 9597689991)) (node (lf 127005338427527) (lf 1116999922186387510) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033081278475) (lf 12080119860) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590604) (lf 9298276025712291807322) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918813498284261508) (lf 3408225) (lf 127555966140476) (lf 918813498284261508)) (node (lf 31339638579221) (lf 85771570872336) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069697327304) (lf 138553095848026) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16712114405) (lf 13154902084) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 819744752043212816) (lf 9002920938456868274236) (lf 3691192343)) (node (lf 33539064422427) (lf 109961363914776) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967331868874) (lf 8855364995867386429492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 115455097012306) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228684) (lf 13087719478) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 138548935098396) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1008923970718318656) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 9002902895471056437256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 111057922768916) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 136352529055808) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 131953610063926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 882780300131205128) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3178861) (lf 13556875338) (lf 13892706439)) (node (lf 134152768102578) (lf 136349106503696) (lf 134152768102578) (lf 134152768102578)) (node (lf 16309248211) (lf 927837185984954414) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 15570821224) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301653) (lf 1116999919636250640) (lf 107759388033092) (lf 31337759301653)) (node (lf 9224227824150620029098) (lf 9150395792063801491480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406604316) (lf 1135007169977516086) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056887) (lf 7305541231908302716936) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 14631329882) (lf 1319055) (lf 1319055)) (node (lf 56630687899719) (lf 918820090991345692) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257863) (lf 8043699260418551283784) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 76973061865484) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 7231970430594467725324) (lf 1204357)) (node (lf 6509830169) (lf 1116999921649516590) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 8043744272225569259548) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 8265105227498765598796) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033517067) (lf 3342667) (lf 115460130095146) (lf 5033517067)) (node (lf 16040452239) (lf 1080977171206242382) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339945998) (lf 112163608428616) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 76973062479884) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187977) (lf 3449251) (lf 6936804531906789441586) (lf 1187977)) (node (lf 7010591510958326464662) (lf 7896107262643771342864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761433) (lf 7527091336166825705524) (lf 1761433) (lf 1761433)) (node (lf 17249018101) (lf 1004413779926663224) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 1008913529116033048) (lf 1099005860212736104) (lf 6107389979)) (node (lf 103916332548252) (lf 7896125281440327368728) (lf 103916332548252) (lf 103916332548252)) (node (lf 1843361) (lf 1135009369000771642) (lf 1843361) (lf 1843361)) (node (lf 2023615) (lf 127552476479496) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 909804097791148044) (lf 1409392645)) (node (lf 1368103) (lf 878304194132918326) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 102266258800686) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 9150593980134220103758) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 107764488110136) (lf 9887797105876965343236)) (node (lf 102816485367955) (lf 1117015865977405536) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101190289) (lf 123159127523406) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250681444) (lf 7248535572) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29138736029715) (lf 3539327) (lf 1044936275599786040) (lf 29138736029715)) (node (lf 12416639157) (lf 6715317487938654404632) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1116991671687970868) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 945864786217418822) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 981891931620196380) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 98966515908636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 963882476215304256) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 8560136001704948105224) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 15570108436) (lf 11208351879)) (node (lf 1908903) (lf 927848738104918074) (lf 1908903) (lf 1908903)) (node (lf 99740291179273090748661770) (lf 117659824472116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 122604942254092) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3514795) (lf 111063828348996) (lf 1171471)) (node (lf 64324987412501) (lf 95667175669776) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069697294480) (lf 136355548954736) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104664461493) (lf 13288333382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893331) (lf 900809545336029200) (lf 1044938474891575356) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 119856968712216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 8265123228703135580212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 122609640243282) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270359) (lf 1335360) (lf 270359) (lf 270359)) (node (lf 97926681079912863791333380) (lf 9297942725255005323292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1008926169741606976) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 945830694713180168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778631) (lf 3342661) (lf 93469628776486) (lf 10268778631)) (node (lf 1053937981793255562) (lf 963880284506996808) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 109963645616186) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 1004418174752014344) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3342701) (lf 14093746258) (lf 9346855575561)) (node (lf 31339772796967) (lf 7379508356586416799760) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443400389) (lf 1116988373153087534) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 1564780) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345598996) (lf 13087473688) (lf 909835982554611782) (lf 10330428900450345598996)) (node (lf 1548349) (lf 7600878297068635340824) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7896125297933001785398) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 9126969352) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 1008892084880932892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 9298077857433082495048) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 103363488743436) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 846753703007846412) (lf 1204359)) (node (lf 10805813401) (lf 98966985769012) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857281671176) (lf 9298122869240100470812) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16712016101) (lf 9150566957436944203852) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 3457359) (lf 134151828045866) (lf 13624254603)) (node (lf 1433745) (lf 981902379597906006) (lf 1433745) (lf 1433745)) (node (lf 13893197967) (lf 123158724870216) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 1826836) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 3187075) (lf 846777891189915704) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 8265060158517142978576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430052505) (lf 9150404814656219037748) (lf 14430052505) (lf 14430052505)) (node (lf 17249018041) (lf 122607895412792) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 1135014318682636312) (lf 12550643867) (lf 12550643867)) (node (lf 138551150149788) (lf 9298077831044803428376) (lf 138551150149788) (lf 138551150149788)) (node (lf 942183) (lf 9150503897146556252218) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 7231889363602151653384) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1044912086612508684) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 918841538581725238) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1908937) (lf 113261375242286) (lf 1908937) (lf 1908937)) (node (lf 15772246187) (lf 8855446079352376918102) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3490139) (lf 12348784696) (lf 86321394720907)) (node (lf 133602945163411) (lf 1135039060579942512) (lf 133602945163411) (lf 133602945163411)) (node (lf 13758963857) (lf 119861129461846) (lf 13758963857) (lf 13758963857)) (node (lf 139104933028083) (lf 14966636582) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 123158389325859) (lf 882808887232200764) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 8264843990133075312664) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 9298059832039456702516) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 108858027245638) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 1135014318951071772) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 109961632350236) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1117004865827602496) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 882780299929878536) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 846777889042399252) (lf 13356032135)) (node (lf 1908921) (lf 1080971125435793466) (lf 1908921) (lf 1908921)) (node (lf 129206509478091) (lf 136351522422836) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 1004379691844468744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301723143) (lf 3228003) (lf 134153572876356) (lf 5301723143)) (node (lf 64325524299797) (lf 9664200720) (lf 64325524299797) (lf 64325524299797)) (node (lf 50033618214931) (lf 810743594733699118) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 14966931530) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 927848735286345744) (lf 891820484533469252) (lf 12282159251)) (node (lf 103916399583387) (lf 138548666662936) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 900819985864589366) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 127550328922204) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 13423108168) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 8264952078723155656732) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 1080987063388209216) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 74774039199752) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268844169) (lf 3293511) (lf 107763280150566) (lf 10268844169)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 131953878499386) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 1099000913752653832) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784716) (lf 3408241) (lf 16375513180) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 7379517363785671557136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 8265042160611307880494) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 16375513183) (lf 2039929) (lf 2039929))) (node (node (lf 10805780617) (lf 89620398735384) (lf 108858899660870) (lf 10805780617)) (node (lf 33539064504349) (lf 900803493190172696) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 8265069186607118663734) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 74772964868104) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 16644595832) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 8043681221830785957916) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 8855419050058031251528) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 115458116829196) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 6936804511016068513804) (lf 90119)) (node (lf 1318945) (lf 878304193596047406) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 7600977378459460927516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 9298167929425630068808) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1006739467) (lf 3490121) (lf 127554489745446) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 981896882039767116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468941) (lf 13825065024) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974511) (lf 882782499154460684) (lf 1974511) (lf 1974511))) (node (node (lf 9731956873) (lf 3539313) (lf 9002839861568947552294) (lf 9731956873)) (node (lf 135802102669491) (lf 963849490866372624) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430036119) (lf 8265105211006091182126) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 91266713640998) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378259) (lf 918841536568459288) (lf 111057922916426) (lf 1946378259)) (node (lf 68723839311901) (lf 1080947480969347096) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 9150593966940080570422) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 101164197019656) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3309863) (lf 8560172032700990390284) (lf 1597579)) (node (lf 1008894837687255184) (lf 963877534721294388) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1646791) (lf 8855446047466539712540) (lf 1646791) (lf 1646791)) (node (lf 1925227) (lf 9150666036628746534988) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3227987) (lf 111062620389426) (lf 13624500363)) (node (lf 1466419) (lf 1135024766928781398) (lf 1466419) (lf 1466419)) (node (lf 15101190349) (lf 117661435084876) (lf 15101190349) (lf 15101190349)) (node (lf 16846315731) (lf 108864469516308) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 3506557) (lf 8560172056890246201400) (lf 12013723795)) (node (lf 35737953558553) (lf 9298122862643030704144) (lf 35737953558553) (lf 35737953558553)) (node (lf 2040009) (lf 900818886352961588) (lf 2040009) (lf 2040009)) (node (lf 8389615723) (lf 891820491177246788) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111115) (lf 878297595318222876) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 8265123213309972791320) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 927851479636181056) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 7305739390291907379208) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 12348489748) (lf 2617319431)) (node (lf 15503646887) (lf 1008913531129298998) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 138550143057966) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824881924623630630988) (lf 9150593986731289870426) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112710479093893) (lf 3342685) (lf 108864268189756) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 684626312492679184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101141137) (lf 123159932829786) (lf 15101141137) (lf 15101141137)) (node (lf 139104933028069) (lf 14966784056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 13087408144) (lf 8560181066288524214332) (lf 1237015)) (node (lf 1116994424628740248) (lf 100065759117336) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 120410684874907) (lf 8855355988668131672116) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084829) (lf 111057050501194) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 846764701413228684) (lf 12080144436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630403) (lf 123155772080156) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1117005965339246656) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 7748524298456525225992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852209157) (lf 3522881) (lf 1044942872669356052) (lf 40133852209157)) (node (lf 10994736874783047434250) (lf 123156241842240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410416439435) (lf 113261912113206) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 1004396184519131144) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3211625) (lf 115462277578826) (lf 11745222795)) (node (lf 134702859493557) (lf 119856431841296) (lf 134702859493557) (lf 134702859493557)) (node (lf 12470512453668770955282) (lf 8264961095818015064110) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896951) (lf 1564764) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026202252887867526) (lf 1080953530431176720) (lf 909834884116725828) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 7527082313574408159256) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 1008906378532094006) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946108) (lf 6789032397843495747592) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 86441664369572614215221262) (lf 14362632278) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8412634141899923931268) (lf 9150404801462079504412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1135043453861691456) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 828739301008375820) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 828739303424589836) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 963877534318641198) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 8855355975473992138780) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 8043708269816829296716) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 2885804043) (lf 3244363) (lf 101166478721066) (lf 2885804043)) (node (lf 16040452267) (lf 963883583041880142) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 16107044928) (lf 13758931085) (lf 13758931085)) (node (lf 1990771) (lf 945832893937762316) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 3252619) (lf 7305793452179133595690) (lf 9731940489)) (node (lf 135801968418983) (lf 1116971880478670864) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843415) (lf 6863008549512073887796) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 860290895269298232) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959644179) (lf 963877532842246168) (lf 115455969427538) (lf 3959644179)) (node (lf 139100906021045) (lf 8265042148516679974936) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695200) (lf 963872580610555962) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 111059801817096) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3244331) (lf 8560181039900245147660) (lf 872488965)) (node (lf 1368227) (lf 1080962877555081268) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 9298275991627431346204) (lf 13490512009) (lf 13490512009)) (node (lf 7449960491) (lf 8265123242996786741326) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143965709) (lf 3359063) (lf 11946262578) (lf 42333143965709)) (node (lf 102816619602099) (lf 1135026965952036954) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174932169) (lf 136353133035596) (lf 16174932169) (lf 16174932169)) (node (lf 2007157) (lf 122609640030228) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 3408255) (lf 909828285973217336) (lf 14161436819)) (node (lf 66524816023605) (lf 9298167898639304491024) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101141145) (lf 981883680853590068) (lf 15101141145) (lf 15101141145)) (node (lf 16980599027) (lf 107758515617860) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 918841536836894748) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222010401) (lf 9298167903037351002136) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876131) (lf 1117002666804314176) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 7231970428395444469768) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 13556596756) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1135014320695902262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 109963242962996) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 9150666047623862812768) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379338) (lf 3440993) (lf 12617351228) (lf 918820095555379338)) (node (lf 64325255864371) (lf 702640711002193936) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008919579920498832) (lf 131956428636256) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 136905641205941) (lf 13154115652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838675991) (lf 878301992559493136) (lf 1044938474623041596) (lf 5838675991)) (node (lf 67624059232299) (lf 112160387203096) (lf 67624059232299) (lf 67624059232299)) (node (lf 999919527894007962) (lf 8265105214304626065460) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 1044950575089516626) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103364630364300) (lf 12483584058) (lf 103364630364300) (lf 103364630364300)) (node (lf 55530505183301) (lf 783712101364776988) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693637) (lf 1080981565829988416) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 909801897694150664) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143286557491204) (lf 3227973) (lf 115455969345556) (lf 9740205143286557491204)) (node (lf 129205167022219) (lf 918844288233209928) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058123378647646346) (lf 136351656640566) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 891817738707189768) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3195245) (lf 134153975529546) (lf 13892968591)) (node (lf 134153036538034) (lf 138548129792016) (lf 134153036538034) (lf 134153036538034)) (node (lf 8929206034056095482002) (lf 963865983540789294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 15570108511) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 1135014318145765392) (lf 1044942872938086468) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 819738699360550936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861148) (lf 7527172402059630149686) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 630578720796672008) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 15033172003) (lf 1564833) (lf 1564833)) (node (lf 47833655336967) (lf 927827290380304412) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257831) (lf 8265060189303468556360) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 91268860657676) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 7453331359479384997900) (lf 1335429)) (node (lf 4362346513) (lf 1135014320159031342) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857281687620) (lf 8265105201110486532124) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712016103) (lf 9150548943038434689100) (lf 16712016103) (lf 16712016103))) (node (node (lf 9597722763) (lf 3359055) (lf 11409260586) (lf 9597722763)) (node (lf 131403384971431) (lf 1080977173353726030) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339913230) (lf 113263120072776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 122604942622732) (lf 8255332435) (lf 8255332435))) (node (node (lf 1319057) (lf 3473785) (lf 97863783383090) (lf 1319057)) (node (lf 9076653869361651925158) (lf 8265042144118633463824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950551) (lf 7896026217641687826484) (lf 16711950551) (lf 16711950551)) (node (lf 16712114409) (lf 945860937456959544) (lf 16712114409) (lf 16712114409))) (node (node (lf 85232590957988797898440714) (lf 1080953530968047640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138551150198964) (lf 8043699234030272217112) (lf 138551150198964) (lf 138551150198964)) (node (lf 843877) (lf 7527172404258653405242) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 9127690248) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 9002920912068589207564) (lf 4630618117)) (node (lf 56628540203047) (lf 107214598045750) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 11677466670) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 9298167932724164952142) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797112474236461066) (lf 3539287) (lf 108863999754296) (lf 9887797112474236461066)) (node (lf 133603213615283) (lf 1135030264486920288) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174932113) (lf 131955220676686) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316468) (lf 14966161428) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944596496389) (lf 107214463729699) (lf 101162318266424) (lf 15944596496389)) (node (lf 101717107974297) (lf 702645109048705048) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398278219) (lf 1135006070465888308) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 1008913529384468508) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 100066027552796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 981896874993221696) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 9002857859474782650376) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 884756) (lf 13355835527)) (node (lf 12416508041) (lf 963877535123947578) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233316286277107722) (lf 119858847760436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 1826879) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3539297) (lf 13154091076) (lf 3154255887)) (node (lf 33538930286613) (lf 98965710602256) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069563076752) (lf 138554572243056) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16980549813) (lf 14966898758) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 900827137522073616) (lf 9003056046445689634876) (lf 10268893319)) (node (lf 103916399648939) (lf 123155503644696) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817037) (lf 9298140896832749518900) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419772) (lf 1098993770618060882) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270351) (lf 548928) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 810733699129049116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1080983764853276736) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 8560235080896750436360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490004103) (lf 3162439) (lf 97867675353126) (lf 13490004103)) (node (lf 1053944578863022218) (lf 981894683016511560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 112162668904506) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 74773166784520) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18143082815497) (lf 3211631) (lf 134154512400466) (lf 18143082815497)) (node (lf 31339772796951) (lf 7896017190651223769104) (lf 31339772796951) (lf 31339772796951)) (node (lf 2007237) (lf 1135002771931004974) (lf 2007237) (lf 2007237)) (node (lf 16577781943) (lf 884831) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598984) (lf 878300893584719896) (lf 8560199086184591867974) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 8264961083723387158552) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 8265060179407863906358) (lf 794719) (lf 794719)) (node (lf 974959) (lf 846751500763037704) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 16107462768) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 1116978477548437532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 7896134315027861192776) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 107761535320076) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 9002857861673805905932) (lf 1335431)) (node (lf 10805813393) (lf 107214463828020) (lf 10805813393) (lf 10805813393)) (node (lf 13490512069) (lf 8265123215508996046876) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 9298140910026889052236) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 3490127) (lf 101167015591986) (lf 11476787339)) (node (lf 1974447) (lf 1008923977362178134) (lf 1974447) (lf 1974447)) (node (lf 16040714439) (lf 131954818023496) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 91265840758804) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3219847) (lf 846777892263657528) (lf 3422724115)) (node (lf 1515577) (lf 9150503874056812068880) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 9297978767246163886132) (lf 16711868569) (lf 16711868569)) (node (lf 16712016057) (lf 1098983324787834936) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 10469269532) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 8265069170114444247064) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 9150593969139103825978) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 7305676339897124077576) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 1098955282677858316) (lf 13221601413)) (node (lf 12282355879) (lf 927841589735833654) (lf 12282355879) (lf 12282355879)) (node (lf 1646729) (lf 117659421818926) (lf 1646729) (lf 1646729)) (node (lf 1126030764498567338) (lf 9150593984532266614870) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112709673787531) (lf 3178845) (lf 127555697705016) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 1135043458626453624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16175079629) (lf 123159664394326) (lf 16175079629) (lf 16175079629)) (node (lf 16712114419) (lf 12819185706) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931263069331474) (lf 734170311808974864) (lf 8560172059089269456956) (lf 10182836931263069331474)) (node (lf 12416622745) (lf 9150287705672744402968) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 7600977391653600460852) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 1044943972181205062) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 112160655638556) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1135019264605519936) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281824) (lf 8560172030501967134728) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 101161244229652) (lf 7305658333200028598407)) (node (lf 1908873) (lf 1116999922454822970) (lf 1908873) (lf 1908873)) (node (lf 113813212455051) (lf 138550545711156) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 74773166194696) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3260771) (lf 13288308806) (lf 5301985295)) (node (lf 11363716799950966136882) (lf 109960827043856) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 63227757748243) (lf 7527082325669036064814) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147507) (lf 14094426194) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 963859940119330832) (lf 891820485607211076) (lf 14429642899)) (node (lf 138001394393259) (lf 783709902341521432) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 918834384642506806) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719037) (lf 7248535644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221199) (lf 13423370312) (lf 221199) (lf 221199)) (node (lf 15369609413) (lf 9297969746852769595420) (lf 15369609413) (lf 15369609413)) (node (lf 7986815079) (lf 1117015860944044096) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 1044909887589253128) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13490069641) (lf 3342663) (lf 108862791794726) (lf 13490069641)) (node (lf 61026049810471) (lf 1117002671837872200) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 136351925076026) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 76972189450252) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 15570141288) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 9150404794865009737744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 7896125293534955274286) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440295481) (lf 16376389748) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416458905) (lf 107212584779800) (lf 1044943972449714246) (lf 12416458905)) (node (lf 68723570860085) (lf 918817891968090136) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 9150512902146787754038) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 1044909887320129544) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 16912769148) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 8265042150715703230492) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 9150566955237920948296) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 9395994636) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p35329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0611982c0858b08cc1624279846209e2205c3c70815101e1e3840688070f1c2014405878e1012236c3c908d911be1e4846e8aab16042aa45518b0215422a7c5810a9d154e2c08552a3670f248d95295878e4a52934c23124d1074611981d0a3fb0eac8fe4893807e224a958c5d30db54abe0ba92ad919e201e48a8806a55700e41eb52a9828620bc1eb52a78b661b6a952c84b116b235445a4849922a2122951c6b725430f5c94fc87312194a7608f9282a5370a3404f8274a533200448652978bee17bc390529580ba17e4205529381d6039c01543d7877a0f5a948c5770f621632947c7330ec9204e4348812a51b086c940528b8446060a944c73506d916462bb85908cbf198432f85c2a50f0eac0ac83149eef233c489c91512253d8e7bb9287037606f47b152879efa06dc7b74f779eee3da40dc8fb2a06f11dc2429036a50b1e043c48760a5070ef401c8141105e0f5a93fd27f17954a062bb87b10b1a48ac1db527f99220de463f436f87520dba93ec1e903e6060a93dc62d0116169413388e31067216c419527983e207fc0c15277a4ea08740f981ca8be717dc2f9879a855708b41555275843a060a939c73506dd488e3da9222911b23ac3efc8c90fbd20d64468834a4e3035c14445e58bca1a5417d85a5047a1f54471526f843e0e44935437187520dc2936c3a90e6a0dc2935c19d039949a631e80a704ed499e3cf86b30eb147265b68d34a06b172c30650298cda19a42e14d358456022c1344b7b96f634d48128477207534d65bd8d3508ea40a2818c4150b960f5a811c08b08fe472269ac47b16f5347624d847096f740d4818848120452db68ea87e296c32dec5b08b6d1a220ccc68e4b6d864e0cac69a4b6196f62db45b0832916c547261e0863323924982932c47d08f245b2931c03707b14986115809504d10f662e783d88f8712142e7862d077a08ac04580370f8521ce464887290032324400525f877a120c0dc91f9243a20be43a880390b6200a411c5b10b661d02126c78f0f16093414d47f384321eb42bb8657074e035c1a488cb11a224b44818815106a24ac3f9890124ba0a2407e80ff0cfe1a0413185e3008e022c017862d0b8e09a4418882f1192243c3e788dd1046003c2d2823d02a21b9c0f3877d030a1c8c1b8525d8cae0e9c06b828691fb1e8439486450aba1d6c33f8923124a23f292dc7a50769163e2bb87ad0b1d49662e6874f0c99495e41e87f8a4ab48dc3d9879aa4a70a6c05080ef08d920f648e883ca4a332ac3228cd2a49f436c2e690dca49b04bc27742fd874a0bf2925c7d910d948a61d09228a49300cc1ea42bd805646ec15e8318a48f02742355245833e066c23552438b0646f401581990409490642e923f925a20d291ec8cd101f2494407523b8d0248e64468896a46f1cc439785c281a7156c65440cf819e004c0695235813a11b2919c7330ecd48c60c68542a45f195c340522d813a11ba915c86511a72354469522984360ee2913c72d032a0d4a912c3a90e7a488e32f879aa44316041d4873f0f35487e364876483a31aac09782c2839f073c0f481d0a41f1694907864ca43b0b5408f8142a437179c02583f88fb3247c3ec48e7822603323e3c86b07ad167643687c711ce167290cc7350f35485e3da8760a42b22bc4968804a4271d34243864ca42321dc43543d1877a0f42907c8ed123a2362906c74d0d71481601d9204a4170ef41ec52098c5a192a903c04f009a0044085835d0409481608780cca4070f54900c64d23ff21bc478c90f11e1042e0e2810b019120ae3a786b88f9b1f3448586b88f8709a441587c310d60f628fec6f902ca0c62445c88b123a21aa8fdc11309a147e62e8803907b147de0908142a3eb083c0f3858d102a24b446547ff91f21ffa8f9c88b123a1f8a8f8c03f07cd47be0a786e102ee47b638591eb9016235448c51e9874a053437182ff0e16211c4968910a3cf1ccc2a851e5813603228f1c7110e361e6a8efc3c923bd4786315847b0c99477e31e80a708d916762ce860ca3bb0f14247843107cd1dae2c2866f09451da63b4877f0ed520a60ac833703051f563ea8828a3b7209c43ec8c910f947663a68ffe911b24b447d48219042247c44651d7923a222a43bc7c310ed424e316862b2125475648e882aa3a71d4c32651d182b60812454c7cd1151473e2f083f6a39b1f1c47348938baa224a41fc7cd107d21e63e38878a397223c48788a6a39311543e88830a38f222c48e88eca38b247c4104893878a10cc24783e68fa31f44449482d9042247c41651c38f4e1c1a40fc91d103d470646891bf92061fca8dec15f02c600aa8ddc16102ba00aa8dcc15702aa00aa8dbc733033e15425c4c0d701fd2486427892d12410ede1d083b696f72dec5c48331064a2dba5c4cb7b1ad60c8c5c44b7b865e0c841968b7aa36b07ac0f981cca367066c0cf846ea3631e143c183c70792128a8d7d1af2262121489151af88fe11e489451ad890a44ea8d5c5c90e061ad28d4d1a9203a120c8a851a9890a120480c51a786060d1a8d1c22f0b660aec127519fa33e46868d091a321a1467e8cf82d9059642c28d2c7870efe06741b751a3859e42828d0d0b3233f430c169909ea33b0cb4197899aa337015402c820487a70ef41e95199a332466c0178fe4a3373dd48ccc031006a3d928cbc21b0769) (ReplayFast.packedGroup 6 0x18349bbd1cd10d94dd6932858ca6e7201c9b8c86107714dbe2fa8408a5ff09d4138863d25fd4db645888ce917722ec466536ba5b248a29b4c3b703824d9e4088864a6cb036407e5363915e4d864658590a487030c921533983164ce29afc199033600aa99cc38126714d760a68176839b067c0e6430d861a0b0a40bd1bf102d48e691c8494913322ec44c535b833a49b29acc2190b214d5e3c087890ecd4d5632688f58fda23d29a9c7b726851bc6378879aa6a3110c9a7c65b09294d36352879aa697196c14353498d2620729a3d1b309454d1601b80b8a6871cd43b3523181ae195c91852f3870e4bca9a0c0d701f94cfe2b3933d8f46163299dc38726294ce63958354a3a3160c8e853378f4a4cd61db875b266723e442f53318e664bc2997c8b10a014cb603480fe8fcb47343f252bba57619fa995c21900d24ca62c892ad02ed4c0e32b930291df473447753038f5e4c0a993c8070fe14c960348101264747042c85321a47e1fba98fc1fb03054c7639684430a854c6e1da92b902ed4c668dd831aa62f037c24b5315841a159c94053138e7e1552988c3eb261f1ba4986c1530a014c2e0ac8318a613036424b84130d014c1e06b9305876e4b6407e5303a5be4c0695e867ea5cf19143d08569031a1ca4221875b25ce150a97fc1a90aa54bf63ad8813902624a296dd23f109e4b6c14352fb8d861d8297cc15906354bde13a8372a5eb053c0bb52f38f4a0eda978c19f0aa54bbe32a8494a5db17e420452eb831a1584974c7290a854b9e4438926a5cb08740e452e3a47e0a1a341c1a90e7e154a33ec6830ede19f2970c20f0b194b7e10692dd8f5e0eda96dc77506a94b663fa8864a5af086c96ac7b1076e4b4e43292d191a61642967c7b1076d4b363698760a597234c41c52c9803609da963d1bf01fd4b163d6865525761a02961c9010d0148f60e0923d0b194b063998552a57f19541f58496a57b219c48352bba56a164295cc80b10c9106e1f5841aa56f163495ac8d31209488e91180fea567225c3f752a38cb60a2293dc8a910e149c62c6875b24cb23e44665263a38203fa92fc8731031496e026804f0409494e3e78818a493079c470523181fa19fc911c7f7120d487e2e892a2921f1ca4487521d81b203fa909c1890f8148361318354a40f04bc35582c4a4071d642e6875a8fe70ea43f947c78ba21f1a8fac22b24f534761e48d1c857b0eac15e51e98aee47d28e7c01b240d465e1de92028bcb08a42f250318792494a49ac32b23d124ce2e6920c92631734909492f88fe4992496c48524c524ae0199030924b1cc49114923874e49c248fc3a124b50f661de83d8923b0ef492449158072497a487c5792461242e1df91ce821700ec08549038072487246ac7b3243d0ee61d083b8850f0e9c143426584560992134c22b04d1099e115826688b30f0422c48c9842e2e221f9c3bf07e50fe61df83f885ff0e9417f423d845208f211cc229047108ee114823a85130e9c1444283874e0a0a22ac3c108a90c061d28300850b0e9c14242ad845a0ab245ec3a1232d0ed61d083b487670e841d943b187420ec21eac3bd07a921a601c83d289cb0f0c27243f5877e0fd21fbc3bf07ed0fee1df83fa89c30f0c27044e38786138a2a1c5790a8512562be8494902b21a440a486790d2219a42bc86910ad2136434884c907721a441d47f790d21fda0f3c8d503cd204646a8810913f235444f488791aa22f23fac8d50fe9216e46a888690172354405400f90b6003a42cc85b10b11fb642d87ec8fc3216c3f0484390b6210a3e7c8c90f9d231646488c48fd723243f548ab919222aa480c90312012276481889c910b240c4424837920620da422c915108922c648a88b09107245444148f9924a248a45dc92511752146492885091bb24b446e47d3925a1f4a45cc92d117122be49688ae912f24b444b484f925a213a423c92d108d23de47c890a918723e44614197921e065a460c90f1181223e487888e8fcf243c3f3465d923e197240ec91d10391f0648e87c091472474451477d926a1df2471c92f0ef92386499877c91bf24c43be48dd92561df232ec8f70cb9169646f85a491b723742d248d991b6169240ec8d90b49206e47185a4903323842d241e79036079a40bc81903cd205640e81e6901b205c0f347d3902a079a0cbc80d032d003e3e9800e8f9f1f3c00747cb8f96003a3e4c7c9001d1f163e2800e8f831f04007435387460d4a1aac3a306a913fe2bd84fe8a0315ec28044978afa125a229c3c108a5115e1e0845688a30f0422844e78786139a2c6c5770b1916262bb85888b1715dc2c5529b84624a6a948c21b25214a261d49288a3cf16048f35273875249ca937c0c524dd163e10c858ea4531ec491452618c664982126c0eb049949161e49244a48f0f24923524d8d564932916c3c9245947e61de91f8a44f0e8c9135235879248d290dc3bf243547c61e291f0a3bb00fc8ee429b875a0a6a251c585094509c6118827084eb08c413a4273846209ca1f3c3c507cd15362c0854c88e30f24238446b879211aa234c3c908d10c5e1d5831686370eac18d431d87560c721b9c3a906e50db61d4836c86d70ea41b5424f845e093a13bc23104ed0afe11982be858708cc16144ef879613ba204c3c7081114362c1850c862b0eac18a431987560c62163c233058d)) (q (ReplayFast.packedGroup 6 0x39668e69420873f3bb434982531cc239642f0822d077a0e7c7888ed91e2e3afc3168f1f1031014634a8eed28aa3b4c7608ef5288e103c2f083bd07520eac1d68edf0d22014412785b10b660b1c01182791d323afc01c822b0c5a497c1eb4051881e0ef41d483ab075a010c00d801d00a20b1c73085b9125609e44358ebf04563a9a34ac3a907561a547768e6b1d823c9c00e82c70d423bea793cf271d823cec7664f49809205c40374f3b87520eac1d6824f0b660b1c08c82c91df63a6417192831d8a05c479d4f279d820ea41d583ad05820afc2d9801d049d39aea2a8f491e4e104c7354f49a8aa103c20a8f488d2b1a547764f4f811602d2735c2531cd53d261298e6e8d2b1a5479dc2531cc11a56a2a8ed3073e3b3472c8ef51e221a5476c4f11806617842098049077e08b423b862b07aa21ac43a886d10ee20743f08f108d2b00cc72c85e1082601241df822d073e3c5c75f862d1e3e23ac40c860b0c1a1a6c34c86950f4e19d447088b51e6a0f54435887510ee1f841fc93f300dd3cd62408ee69e3f00cc209887307ad3c6e269852109a13c5e1d483ad0c7a029c13c4f11a39a242c1fc869b0d321a54037860b0c1a19549f987a71e1b22d44704ea78bc20efc78642019d76515410085c50baa175c1d683ab0b4e093c1d485a9003616ac00e82c71dda3b4c1d483ad04f23afc2f083bf04563bec77a8ec11d4e18b440e8e991dce242416a89329e1b21dc40e890b0c6618b4249846d1e913a9e349869109e23c32751c62d10393a2e12a8eba9bdb00441f34201840210c41f3803d1cc137a631984549b2f2e6c6b7cea31af108062188200972b16c4236484ba5a2212a100cb9528ba3aeca2a83a90f3208041cf81ef03ee0eac1d691f107ce004400984f128b2093c0e485b10bde11bc2518ed91d163a9c6d28d9719f235bc6f68bfb1bd2054c0ca820d0cb6037ca30883905113a2e0f781f703923cec79a8e8b0a6e302a753c3eb0826383c7a785371eb52e56a2e8ebb28aa07bc0fb8b950a5247c4a2c85150a4a07247098deb1c2a09546048e8b0ab6516a751c327065636f25cad45d1d7651540fe83ab0f2a13c427b850d1b6a35d45ca832704aa09447514e8b9d16517c7534ea39e363c5c7518f111e3e104c2f0812100921a44a33545d9d76517421883e6a8cf0fe4a32c4e528c722a443d54618afa037c0f3545d87560eb40088013007e093c2d8945d1d01517e0dc8f3aa8bb51642378ed908fa3b9aa2dc4131eb551663c781f728af13c42a8545587560eb4a29c5f900ba093aa28c5b10036093a1f9c5e107e5513e0298408a89b023405c544b870231caa24c1150105511e1d483ab288b04bc35582c6887710eca21c03d07cd51063a1839a886f175421b91f0a87f378c1958d68a87b0eb4a1dc68b054950e61d483ad285950de648832718dd50d60a092990d6d50ce35082c0a863022c05c4d358c5a34d2a17c719068d50b604d8270a8571bf41a3542988261784a13c04907f150963c38795284713dc3905421881e178481a541f8bda1022a0ec69b024a1392a0dcd1316ca0c9c693541991ee1adaa0bd1c126b150561c2891ea8270e8c39588dc9a47504c693837b1a45504e1bf83851b15211e423885ca8231ebc982c21726094d36354934c8eb71cac3ad540f8bae47c2a06c6c30da640a29bac6e10e094d3e06f934e8eab4dd43aa539d843203649ce8590a817011c019806f24960f4aa04c215280f05d440388cf0b2150160d4873f0aa149963d19264a8070384071802aa8034b641dc53ff83161cac1a953fd8dee0c729fdc7a30ab216329b0c7b1112e4d829fcc7b126b14fde10c9364a7eb0f6c27c42ff8dd2054c17f53f3829e1b8427f53f19092214a9f7c85111c54fb615386af05dd4bf61c092fca7d7156470e53e9a37600ac1588318a7cf195433f53e5a4a2333a91ec20f031a156c91e53d586564f529f1c32b029a1b8c17f53e18dc24f5c48c88d3116a16440ea84fe978b2f14666855b17992f162ac856717894f7e0b2850ca7bb15645a053db8e5249c29ecc21502ed4f5e370870698d305340a78c68a7ab05349e353d396f624bc8b18485230d4f46096812904094f3e3228cd8a79b158c2b2855718494f2e5ae864516b14f268d4913ca78f1ea4994c21526514f1610983850f4a0cb41da53358f4a1ca42ae9334a7870ea40ce8204a78306741b851a380d24d72186d1a306194efe11f829aa71b054c9c653bd8c4a09829bcd37907a94d6e1c8935aa59f086c96753bb8ede0eda9dcc19d24e52bfe1908afea76f0884935532fa65e06a497f8370a76b470407e53b3902e03f29d8c219264603fa9d7c03b01914e869d081a3057d4eb6023823ca75701a40bb53a183a24e8416053a98c7609da9d3c139041206fa99fc20f267d4e96394875aa74705dc405884aa70b4e140df53a18d5215429cfc15d06294e7624a939b913a23429ccc19903914e5e1549226a72b054c9ca52658b1a49943ac53958af60e8c37482a905fa21343be539389de13e2938c7a324e14e461e583c90a9d4e3e0ce81caa71b1ba417e532f88c2069c2a9489ba65e226a9c5c81511414e260d18204a70f4acc07f4813902607029c2c81110a94bf60c5872b25fa07029c1c0470bc6494a9c0c7ed10e94dfe13480470f9e20c29bec32326554dee44787c8a6f3) (q (ReplayFast.packedGroup 6 0x47fc496553990ea1fb47a74e4b9c96156c7285537854a094414d5535882a2472a10c415284154ce2f185e1252b3af494a8ed6aa63086c3d883b924564a4240bc81701fd54be2bf8583087e54b60c08532aa57300c2ad8e04aa530f6c6fd538ba7161252a93c89f092953b62c1858529d9549606c93b08fa314dc1e08e8b11221f444548819001a139a79ac3c11e6a0494a895523887e14caa90c7ad2575547e95a867eaa3b149c26a4f358a6e3cd29c0d43127020f62a8dc70511bf244c46f55198096179c1fb55178d224a648fb5515891e15fc2c284310226133aa89c8a90f9554463e4888f2955543e7bb870aaa1b18ac23d853708a11f363e68870aa1735145ed855b1a85542621a9442aa0f16e427754a9a95221d2a82c5810b0a540e053863d08e1540635082c4a9cf00d409083c329ce24b206ec01b0191036e06d80dd0f8153fe1ab8396a9fb160c2c0924ca9f70d5c1ca54f98ab62e5aa7bc48324154a6694c86b8a9eb0e4c0e54baf86320c6c1598ba9848e170a59dcb3b175e2e9c2b38ba8975f156c2b08baea9e701f4267534b81be4d2aa78c78d0f0a1d82a77c78d0f0a1b5c3b054ed885e536aa75c20f29d353842c654e7905e04f2a72c7af0caa085ca71d2c30771538695a8680a7df1cb49f79396a9bf1ebc1d952c3a586218aa6ed3330eb123a647b88e8a93b1a4c08f83d710d621d4438883d10065272926c3cb2499536e0298404a9b31b840a787ab06660ee443088071162244c0bb94d78a02104c38554d58e7e06a41b854778b9e51daa69c5630e0e3ddc2c652ed80ba4bb29eec38f24e52cee59d93dd167948663da9218a9a30cec18d5257823e1a4c16a814124ae0ab2a67c5cb099e1354239867307a253369bb860aa997012c11d4e8b811a11f474554c99f0a0b547ba54c7869234d2a62c5a109cd530e2f684068fd31ffc3f454c18b7209daa5fc35724d121064558840a8c7518c27054bd8e661532a5dc63d08dd52e6046847f016952de0bf817b040952d62f18047047552ce1ab82c4a957023431594aaa9631784209804907ed52be16e882b036e243440091f6a95b178c9d651c58bc2104c30647c5a38a1f12a55c47f08a952a64018140a94f12141ea54a58f121e0436a8762a9471be49ef54a18b52169c24c8407293f006c23653b787224edaa4ec8f7055a240c1c086b8a9371eac1da949986961c1aa4bc9110e15523e97987d310b95226173942ea6d308349b44f5b8226033a79ac1250d36139a75dc4770c561932687cc4b189a0de45da4cdb86f631321a5c867123508de75d8ec11d9a3a0479a8ec52912523c74c8ec905a2047c76683bd00a20ea41d583ad28723afc1a58cdb1a1e08dc12e825b1eb63bb4730841512564a0c4368169239a0d1c37e860c91e723dc479548f9d8207bc0fb82ef0396523a421c2ad1086206aa4ac7ab0e0e246ca49c867077152463d583b8a91f3b24a1c8ebf06960ea45dc8c730dae522e1c38c80a9133aec7608ecd1e6a3b1474c948b29222434a478efb0d260b54a44548f8072047c1d483ab072a523c0d68875100604f40b4942ea92300e4439948f9dce3bd4a46c48107b1522e1d482c905ce3a6477d811f00721a4ca44890d1002050c0d694830735522677389331de9520e3c787870ec13cd6a418f34a90b14dc2734f359e6a3a62a39c21727653cd67608e81023e00e4166811328e605043ff887124163cd477a54738072014417a8e8102e2398401d947300a2010c0298ed30bce097c776840f07ae08f4a40c7d510e951ce21f94889eaf1b5c1cd4ebb87520eaca428ecd1d023aec16494731df61a841728e99058e3d5c00a80231d323b24a40847311cd52260b4817101063982a40c039241621d44019480a90f1f043fc4ebba88e0ea41d58ebaa90b3b34a41c5cf1de952060a181bb1dcd51fe00a8023019951f601d808328f7006c066547988e6033aa3bd20b23fe192aa3ac6a105ca0b027abc1191ead51ce357944709f151c62bd84e4a8d317b4a2a482b8d2220aaa2ac68b0c4947ae38186b69e2f005400e94489d770b0435084f8926318b44984e8b8a6e115a737c3ad0549137e046845480a33aec129805109be39840178e8080a33c5c26f805128d23a2a26fc4df1cde0144745c48f1d991a3e2f0860a89bf3a0477a80511cde3b342398e8b1dda3aeca2a8ed323d63afc31684891db207dc3c785531dce022c11585c70bc20eac12982511cc23b14024841309be1f5c3f188e511da3a9ca18860d23c20ccc19585611ac9137e1df8877103a1f041fc868f09be046427d84ef1dbd47ae8f58ebaa8df20c43f594309cdf3a2c77685cb00a211cc75d945504a639bc1ea88750fc209447698e611d8a3a9c0b88e98a8db04840a0546b864e2b62028cebb04aa0142a34c0331cc109e62dc8278a8cf1c5c3124f5782420ea41d59447058e1a847ab545f823e048476094471dbd517601983d7249601b2a2dc87d1031514643b942b90d60f5aa10c03310ea21b43f091cd00de0cac81a52d186560ccc6304e6f881e105473751eb87520eac1d6820184e651441384051840201447adceed0b963b32028c20100a23aea79dc84910193c9e44e88b29e3f103c1eb4f1784a63aea788d1eb02e93a9e024806e9cd71c0c62e46958b721b6a1cfc16928550146766869528aa0144769839f1de9) (ReplayFast.packedGroup 6 0x589620a841321a5588e371832b0e1558861ef85d8a35f0cb41938c48a01b46bc809900908ee4032b0fc74511b955962d785ad2ac9587661b83331685586e2f383faac3311dc1ec561782421392ad0c48b2b4158560b2831aac270074041485b90b624128bfcfdf22de10448bf561187221d9ab07c2190b2258368e080f8a997179ca6555f5825657d2b05c20d070e247aaf4c71f2bd158261ab82ec837f07740df56079092563a81ad03526ee0f42b02cb8d1b4a0ccc6f9560386ae0e6a57dcafb064a2bcab00c2ed16c157fe3d5931aa9670b94a5955fda1fe3e5c20a90daa637084c98d55fb85aa410aafcd0e5209a0b54852521b8132486aaebc03d010553263d4950ea3db06a41b940b7816e43b486d847521f53f862408ff69f9b1b8c8f691a29f8753247cc49118f56084caeb47c9876a0d2c38541979a6656fc6ac413b9f9a3f842078fc281271acc3cf80d90afa084438389191222202c44f81e7282623740ba8177092a04740498729027204ec03181970f9157de02d8507081157d61ac82c4abe70854af9537d829a4df2af9c6e3029a1ea42c888cf2be3201c42489132be15536018954cabe3563c0ba82d50e0d57be3eb806cabdb1e7c3598706abd71b8c0a69248abd31c642ec55e78f52579610a859081bb004406e55c7ab8e31bc1908c90abab42d4aea8f86abc75204709521b8386032243ec82710fa486aaf0c47f0929577e04c81c301a10bfe42482feab9343fcae48f96a317004c8c555dd9f32104487255db8092517220dc3eb083614044578880abb332841998c82abaf4f8c42383b4abab104485b55d386522d1aae8c4f12945573e3c187910d9e187439046798f4e19e2ae6c0311f15572e1ae8276ab93104c87155bb842656eaae3c325065e3182ae2cc5f0c8a3142ae1c139280d57061f58500ab7f086cadd515f882610548af55bda52248ac45e55bb8f624b4c45e55b9911a01b2a8ec5232a3956de9b18c54ab6b4f44277550faa1e1642ad9c23f063556c611f94d081771b8c38540b7816e435c23d90d4816f11dc24090e8800702ec00180b6ab5f00cc036924ba4962472ad6cf770b2119e637186790e16320648988fe86ff0dfc1c2837719010dfe639837f1925405e80b8477202956ae1c18c8eab5311e480e55a781360332ad2d4870285462e00d8082a07f45cc8c58479207d568e09382c2aa9b011ca5a954d00d9568624d9234ab3f053c994559d80a6101aacdc693023e0ab2a66d4cd07a95666a4083d4aabb047caae559792221c1a3e3c3bd0f8d3cd61168f34a64b08449924d1d8c6a347215ec5bf0579465e2e79196a3d717248f55241842e490235ac5cd0d6920ae16e882aa95f1734a5753db8ab24f6a9b0c21326c10c3602c830ca34708448d1532f8e7e4cba983c217260d40c61d69030aaef04acabb498f841e263a9dac2192769565608693ae9c27172c709521987524862a7bc03729ed3aee2e78ebaa8c30e9ca30535181be4d4298ec19526394d0610b9340a5030864940557b82c255ea8a4c6f9229153460ac94d0a7ff0e049ff52f3841a4bca0e6c221039924b61de892c92570ef449548bd8f6222f28dbc581236d54d62e59534ab27022c3168266ab2317a42f5879a8877175421d558f8dc60bf2ac6c4e92b17067c2a8558985b63e62ac3c5b50b5a1892ac2c05b0809560e0f981eb0391560631a8470aaff17c4203557d80ae0812abdc245063549061d89241124555e610f80e3040955de0fc81f72aeb4d3416255738b0a03941025571842605d2ab7c1530dd20c8415484ff254a4e329efc22f078e17e491b514989e64f7a4c7c55b0b1926364c6898f0b852b06106821704262b0289dd13b090211dc8a4513ba27a11ec89d53098caa036443288630fea227c480930901fd55b633385c2a76b035c9da858eaad7036432a8496aad3026c13b55678f061e2c3b053898b024e22ab2d1b90305558e10781bea7f708649fd556186520c9c5d6555f8f524f5aaaec69305554d8e3d4821526c64fcaaadc2d51d85384e20792aa982b160c2c085650ab6384a604c57f0b0616046048c150aae305aa97c5591739521609094849e930b8c1614ea786ea071a72bc6a10db51a5e2bf8585087e043c26745418a8213dc76845419d3a1504aad8f49252a103c2e59533007204841eb887510da200c8e6860d0d2e04f419881428d2f3a140dc8eea8a833d247428ec7252a103ca9985cb1d3a00d41eb886d239a183430587a70dfa21d43f0886b114621dcaad81210d5e15d472b952f1cca0124a588ea707f2517432a816b02de13f49eb80d91222246c40a88dd0a821a5c273555b89e63b8aaacd3d7299f22bc488523d8f5248f27a4cf4904a23af2765ceeb03763b2a7a4d295081e172ca99857f0b0a3a7401c83d710ea1f847638113299e10fc7a48e64a98b14dca628e8aaaaf008c00a80c8aaab00c47a4555185ba554294ac5830b0a4a52aa9c3910ec955460dd87512a2d4a0e01c83d710d620f408f82ab27c64a0aaa7c6c907391f663ec87faaa9b207c3eb55338b061614a99554b813609d2aa4c5830b0a536aaa3c7e110fd55162c08585091a491a474c11309a5182635b88e90c113a8e11585c71d45550e1618372aa830cb4a9fc17525720ed2725c11323c930b67258c2caa7b4ddc81a46b58e9a1ad2a9dc3bd1262)))) (q (q (ReplayFast.packedGroup 6 0x31da1a5c7ab06960ee2b83d70717912cd61998b34abb358b430294e0aac3181434049938436084c4c94da3aac2368c1998b76949b57645a6497992f2293242bc35510ae22dab89c7af077128de194833316e525e64bc8333146d019e0338176ae2358ac95a867cae1f36141938baaa5a74b4c914502f882240bab86c22f04c12ebe5d78bc6ae171b2c390467b8f5e19ecb84d2bd25b95c1e1bc8c7c975f0de463d4ba9866a5a2c5d742b3866a5a2c0b2961505662ea260dc7af0cfd2f9e5f3938d18352cf6b6c8213041a2cf2b82c4eb0a655c0e5f38327167d56b643388bc9b4755846c34a4d949a266a5f4cda306f60e1c5f44da3985e0de46d1558f8f5256b4aaf53d383e607ec05491b8a2cf18d424d846883bb0e8c371832505521df442688572b1e07741a94b7b833e4b92497cb7b27a624bc243848322cd0d2e1a58708abdb0d2caf6409386621b840a78092847b012c11e441b80d21814370814f08354ce62bd86e124912486490933894db1eac5364d0581b2035c68257018076032a581c72b16055bfeb2892fb0cbd5bf67e196432bf25534b2256fb86964f5a567c21304122b3ab7cc55917e55bce10d859091df23bc324560dac1a1632a87c7a90dc2543ab07d6f316f92bfe198960e95f72bfc57d8b0e95ff2bfc197832915e12bfe57f8c5cad670abcb59836e8f931b8c19487c8ac37012cb0d56f78076020a586c7ab0f4e2c32b07c7a900d24cac0f0960eadeb18ac90756f38662349ab78c62d232d4bee3c5878325f53786207868e966b2cdc1948b3492f328dc194897894db1e7c6f04a4d94da0c9c5265033890640cab77d46110c95bb63d583b4add7156c6db56e988f241a2b73c81f295949c63229270adcb415c16a90aeadc71a8416156e18f521eac6ee56df8ab637623e4c7ab0f91038e071805eadbb1b84a4c564196f20ca45c3543fac8250fab6dc6e10dc63602b6cc21b041e085459b56d7aaf64fa2b6ac5d52d0d5b4e2f88402ad97169cb6556d1803e006c00882452376017a8ced18908ea45ba50fcbf90ab6376a15ed57b057925fe4bf919d18ba0ccc4bb497f943e29b4198897ead9f2e141048bf496cb0ccc1978b649ae70cbc6b956cd8f321e2c3cb87832b225a1cb65c5a90ce15b262b485611c35345e3708d16ad8f173cad756c58c6a11b2b61c6051fb645ee8bd841122d55b0604c809704095afe0958359057d58a637083eb2c521402b5ec63704e95aee154938cad73028c10256b7843a0cfc93b81cb00f201d40cc819b00565ad611982e8a7bb0abc9ee96b383e60c62b58c01100360342b13c6d72c4d5abe2b1858c923f0ccc48f492192421d6ab56c01b080d5aae0a3831cad5306340f34d438ac615646a156898d661ea4b4451e98ab606348f456a799021c22b52c63704e5501e45a886490970854b2688cf12261ea40a6884b280e4f52af8c14d0dc657c251bc97f065628dab51c32318c15a864ef89dd0b855a7e1f5859127364c5ab4ec20d07060ed2786c72b1e19535e06b8c3ca63716cc2dc8670837f04e41c181be923f053c37082130f560e1c48f931b10c222c448994d6837f08240df83b4ad37321c6428443191506fe4308865100e20440df4f11829a1b8c7885699865a31724f4c3cb078e528c4f45697ad2e2ed41bc8c4aad2f0e0c1bb8bb8ac0f1b6c8cf480f8f4604e42b3880e901b581c40656958f161e4415d9693ad260c72a4cc333278a1acca4c569383e60dcab48c4d927e55a3e0ce838d055e0dbab46c6d72acd5a2e1178233062d1d963c587830ec9203e104858d119e2334403880f037f06fc0ba5689acc216329c2d3ff0702062c9c256878bd21892ab6c66b2ad95a165e4838719ad4ab695681728d57059435594a2ab53452cad49140ad07006401380d0ad030c9c638553f865a54fab3fc389177559f61ba8766acf75034ab35497a92e58eaa9fc2132a7d1aae355831cab87053410a83232b8559e6302966eacef08fc19e9614aa7f04e41c1953eaceb1e0c3c883410d821c82a1bcc83064e318a968d2d1286d501ea0380baace725cc4ba85c2ace327ec4fe85c293eb27c44fa85c285670acc18c566f865202eab36d0e108224362a4bc6e1115e525a386c0d911351c26386876d0e1145de7e29177082a4562b32c7a32cc959ae0cf81c8acd303c410256638d661ea4b315667841e2b3ab32c5630b11598e2c49661919e233448988f90e0e1dcc933565f813e09d244cd31d11324d42957c215029a4abab2ec0df1137054c44d55bb866656ea44dc3eb0dd2226ab29d6530a65596e3d19328acb35964199832f168959665a583311899595e278850cacab0e1c5e3565389d2528ab28c6d32acd573e1a095ceac930cd4b244f119e221c1ab27c35704e54fbe2bc93eeac9b1ea42c8564b815e2ef2957d2af0b15592615791fcac8f059418e556382720e2499f8567119e2334403880f02e60774ab1554dac8657e42098fc2a80f5534a0353ef874a4fbab21d0552c864402b22c0492852551eaa3806c8cf3181433c564385aa42b244dc89b092d590619983271b1158fe10f9572a42b48540bb563d8ace0e1cade563b829e58cab1cc2af27b958de0a6958eac5f1ea4b17563587d657e2b19c3eb2c631b84280562f842a212ab16c7ad0b2158ae3d68588ac53078424b484b90964f8ab13c3930ec9) (ReplayFast.packedGroup 6 0x2194b5488631202219444f87f50f5e085c9f3865501b2171c24a80fd0c5602b432691c708ad5f3696c80faae7f1b84b9f4f3b829a3cecad052df86f24b7a9aec32726b95f2e3648760a22b0aa488a46f18b061bc2be4d34d058d5f1e0b286f9047e0c72a1ac691024250d25d8c359058d075ea1f8bb081f703ec0eb8100aec31e9c430886312262404bb0870aaf8b0e940a68814af8707cc1b757c181b25042b08c7350f6e58429c3c21701b24e1cab548bb8b1a22ec2a157bf8ee60d4a9bbd37712555ae62e5841528b94b8e0eb92e311f55386138809f2d71261e32b87ad29c25d9a4c2c987130a00aabdec2532afd5eeebdd969917355eee197833316cd4dce1099372af73288462e8a252c76289a155c12505555ede5bf8d5f064634a2bdac6170c3a170ab8ec5b70b5e1892ae9d5d32e3946562e785cb0ba24652bd9d3cf19a95ec62d38408af5f0dd447e57ad990a32bc1998b4eaf5716c42d48624aea708c4ba957a98dde0c62bd3d35f038d1f163e2823aaf4b31946428329195d182e2f1860aaf47084c10b8acaaeeb1ea4bba565d8cb65972bd0c62d0c995e7e47a9430af3b08ac04587c0809708a4025540f891e503abcdc69109cd5e66246803f01955e5e2b3820f24c948aebb3922b2e255e560cf822103955e4e06b93b28d7f1b3435f85c2af230eb4336879aaf1f17b420141a3834e068a409c8130eb15bb63ac93332dd924a64948867076d5c3eb878ddc8347068c0154fcd86563f322aac1f50aa95e363998554a62706a498947378e6e1cec2e148ab915624328f5c2db23d509a622882692f111f1e1f988770f8d37de2be857b0aee37dc2908e2caf171a442bc857b09c15e262bc85770e9a15aa228c57d0af218ac22843f38afa15ec1f9527ba4f65e12bc3c1b90ad95e162bc857b0242138abc1c45304d3475c45f418fa3aa0244134818f0f810aae34d82aa88af18ac22b54218bc6011c4359421103e4eb2406d62d26da140230dc0df0c35046e08e811b023e2032bc0c6bd0d8e55b2bbfc3ab0dde1e6aa5dc0a7297517e602e85f8a3370e4c3b45111802e0094066510fa336093a7ced10f2222104c7ce577ba07240b4209840f1ede575c812566d8372545ab12d77b2c4a59b2bbec1812a9917e62fc8406aef73e547c5840f1f195de66518c4f0d6632829d4c35f275141a682582d521451a9e9a682c08d4741cc834847520d91a7e35386a30f351a7634f869d0f355bee10b87ab2df60ee2bbbc73506e54a8e06f92a2a5a71ec4969577590ca234c9ac57738c0a55843bb870aaee31ebc969576f8dda1bac2e1576d87720784430880727555dae10b832726e6468aa00c21728015da6370870aa3e752e48f994aaa803500407f5631829e58c29d5c21127554ae695c9712aecf1eb49ac57658f661d82bb1c7a726b2233c468891312021c14bb0c7770d015d7e1999228abf73f9416a8ff0a11b57ec846575d843e0722039c1c9015608da038c073000201c29c0c48527015d6e20196d32eb317d43cd5757ab2218926cdcd231b355d5634887d0aea708bc14d5751a4d20a6ab98c2512e615a9e30296a72ac15d3e02b8404ae9b085c1db4d9b9b620ddc6cd574b842e1ebc98483b6906b195c14488352ac31e9cab0461b8cb64d3c30d8288ac5319543d386050d0223fc48288b12c515d2648987f0ae8f500407e56778c0a59daba2c15903055d0e12f825d03055d0611785b70b5e4ef2b14c89f2c515cfe302870aae7b313cb9dcc83070a328a4efc655028927764ee89df005559deb3b8680ae7319543864cdb9896336c62f54dd870a1e94a6e93c4ae6f18e423457358d921c82b99c6c90ed157663d395d8ae63094c0c1572f8dae1da2b96c7ab25a7086c9695301a6964d3c30dc89f1071185630a861b246d15062a08ef0828b1ebc98083b2827f0514002813ea9d71eb4a75571b8bd2519ab70c7ad0f463792613ce451ca21584613567799021c12415c5cd105552be01a94ae861b049c1864a6d8f5229b2567c211159d58de3d396e0ac2b1bbcb3b55a1865658da355c6f90d554c5e32d9316aaff1be4b0a54d38c6a56829dcc39127714e2e2be938a908708b442150118f3e534a805d0112016103c8044e038dae0bc26fed71b2c59127e24f957e9803380c6fe855b180154e6a9c83d4a55b08549564c77990a31dc5df41ab81460d8c09581aaac57014cabf551f8ab636a2a49c17725720ec2950c8c110dd1aee2e8803925421aea95bc7ad2a3e58aa33fc7ad256e19fa60dcc1b2e25241e3d782132926241ab95c2af251119c62f8849f0ce12ebe5d78c8c9ee3306c96e4f6d9eda103c7b854d9ae563e4a8c0c41508224602a4bc21329b14af630287a7292d306e95e8c1a9bd302546f45707ae0e323ab95cf991f163d947ba89151f09012e0259252ae5346e49455727808e012483f57258b9e172c87f57238d221ae2a74c7ad29d12dd61948b74852f0a5cb5e4f35812a3cd2886c049008e44329aac039243d02d6316808b26aa02d2b90c5cf249d5c569468b4aad9f5c546414b3d967a5b3ab8fc33317315c769688b4aae371eb4a7052c38f5e4b0c96f5719887a0982b8bd39b269d5c565de837918e95c0e10687c89ac30cac6b055d3a5a2574c5ad5657acae14ca788c32b1e212cd659a9702adb3084c1999712ad9f5b64b674c7786f2)) (q (ReplayFast.packedGroup 6 0x106c4c18a7f14fa29d44ab8a77029e1e7c370865501b20844394984711c2492445a889f27e614fc24a441b878a0f1c1e584490e0a0fac20d8811122e01a44b4890f12d9245e1e283c70796266c4cc890f8c0a5b0c29b917890230f1c1e58fc90a6e3f1a20dc9631556264420d8aac8e0b16fc2d685bb078a16d41e383cb131a2a944b08aa3153a01a43028fd72d8511262df85ad0b7616d41e483ed07d62634552896115460fbe03486051fa10fb61e283c7079245da1e7c3c7079212cc26283cf0996250c4ab895d2fee12fc287896312b20fb44b043cf898a12cc2df8029004216b401385bb0b6a00641e383c9079e25c44c1898b0a1e5fdc25f898d132226141f6c3eb088615748ba43cf81e612cc01083bb078a00641e383c90796020c287870513622a3c49d8a73097e5fdc0348a83152215747e78fd51f923df47de8449088e137426d83ed07de00e41e792528e0b0f2438289ad2fee12fc53b8a6f088615748744705878a0f1c1e480690e0a0fac1508fb91f8a12fc7e4847515151c1628783c913665fdc25f8a9d150a110c2ae8fce854301a406c8211029e58cc96388b2838304dc01083c500320f1c1e483cb133a2afc4de97f7155e13e435785210a1e2a0455381c1157a12cc26584bf153625bc0418a8d07d601a42218fc483831b843d386050e0a246448b88b5120258ec54d97fd245e285a09bc9fd035a04dc55b81c12d062a320e0c4c112de12fc25c84a70a1e603a09bc9fd30a6247c4ca8ab5151229e44b28137142212ac54980df0cb64ce209bca7912ca1e7c1049817127a0eec1e383c907965ff44ec8a93070e0cccc0a857d10c2219442e885f100e204444388f92ae204cc09b82a11566610499c81df01b61f8c0e08aa92626153452d93910f12504c0f9850d0dc22a7a0e0c561121e4e94a5c81c094f3605c9d3933930822acc4ec8387066657fc03484bb14f16056199960aa6731e7c1049817308e0f1c1e483cb302a2aa49c8854d030a07cc3c487230a1a4ce454f58158f3e0824c0b9847078e0f2c2bc8729031a079caf588e1148e1b84c0a53a781b2035c9d3491f835a009c00c891f01a21304064491fb0a6143c29083c5079212440148021004e0064545898514de2a1448f89d892f70f241e5897ab0a706b4b41c473078a0f24b41892eb0470f1c1e58a4129462a3ac09c3c70796604a4fec9fd2abf0f141e584f893fb1abc4fe899d157e579c467891330aa1ea41e383cb0e0e557c371982293fb1abc4fe89d930b226941e483cb070e58f42b3985306661c8c394854d132161661e483cb13760e1c2b398530e461ca42a68aac93fb615c3d185bf0b5a16ec2da967313fa08542c688d710ce5d7c4ec5857afee15644f6585586662762543c5590ac62a1ac29d79724ca08544b858518bfa53aac27c7b10f4a2ada9dad3b512c161361c3928cb097133426b80e581ca128ac24c7a528012966395872914b1611e1d089d8b08b0fac98b58438f5e1a02c20c6550cae4e9e54997fd14214d9e1c393a726ce4f12c1fc27506d560f61c2928c8eb31ca43d28758b07707e43cd58398a4628b2c1bc6ef062d60d640f823cb06706741b558318b7e16b429186dab05f1e8c8f4582d8c5611dc32557c3855e0c5c18a87892f855086a109534b0570f141e48490b05300a4010802700322772505c6570caa282cbfe8a82942b5ff450a58278b9e192c8ff891ca497492c0375825822624ba11ec5e70479608610b982101fe0354bfc582191926082c11ca4f29462a9ac10d21d1419607e90e8a9ab023159c2ac9810b03b155c44c581b804e16ec13a935aaf1b0f241e5978cb033086407e580db00e60344de497b93224c4c4bd5817878e0f2c0a6814f148e6056a518a9eb027253ca518960b023250cbfb8962b01f2af454d8abf133a2a9c20d8a80b01b2adc2ad8aaeb01743f485582cf2179602632a9520b00f601c2b085671551601e4db8559136960160558490b007086407f9801a37e2344bb357ff87021d6a7ebc5371fad52f61e483cb29795ff633783c7079203bc25157fb83e607ac0e557f9878e0f2433184a2afef067c9c857f5a2d63ef48aec41322b95fce3c584a28ed703bc3b557f1855e5ea2bf7c29f04e95826a8092070256479aa67c6e106664fcca678706a22f41cc88b82d52325495e322867ea20f58241785105843a4f0a169d10520b20b4c822510585a20b7485849218702248282dd05b220e495c88257ed865e56fabf5c50309f15fa62fa86f9289d5cd63d99734a9431224a50562b8cc658aa834d06921b959a6a80831ca7b3053419593d8a61b5b04b3452158d9e176234ac5a90d292de6374814f242a4c325b5cb7916d60c9c1918d32ae4b5c9486d85c721b12e1e35e86c70b852dae5b58321170d039e1d680e7014a08125bccd1b16f20cb46b457e784ea09c431d836eafcb16c423857e3a0aa0b4485657e18b96178ca6657df8b9e0f42b26d00103724152b23c2192c9954f637c9646a8df1054a9e9534a7e351bc69a538d85524e5c9f8938ca8c7518ca14564bac962b7abeec01b00265122bedc88d0c195f6626782a309995f5ea5891db29695f5624c85f8afa7029c31e8274afa3028424e846aaf9f16cc2d58624a943528424c83e70022004c5ca8406ad53200409f53e7890e42aa8e3c0d9041a0e842be971329ca) (q (ReplayFast.packedGroup 6 0x1e2cb594961940a286406b80df129e290425b8943095612d4525864f2d1a28f4c278a472576191452749398dde0c6a46cc03324951c9e393872511b123ee37183290e0d212e1e383cb14ae528c51a4705a07e40dc8b4847f2055180e5188655144914fe89d914b228211d48a844dd8f4e14fa267c2132e250fe6bfe981a87e33ef47e4840f1fb50fb69cd858a876b0fc426e9252826f04dc2df85ad0b7616d4b38413792ca0fb40e083b5026e1d0c1e383cb07f2528c47d84cf0a221c1449c80f3096e212c4e695e7119e244c42487a9078a0f1c1e5832b0dc657ccb1195a10e0e180c20984150d261ae48ad89091146507249cd5e7119e244c1e383cb29461ea41e2894106561b8c49c4941947601a44a7470587da07041e383cb07f2528c26793d51399133e1fc8511026e52f41f681c1078e0f2c1fc94a311f60a8c010801912c223448df8941043226440148027099e12a44c2855712d9133e4a083c50792133c382898a9097260caf388cb112e233c48987a9130628ec539814d0656588c9ea94090062212cb22931691f723ec4ec4961abce591c4a048fb92c20f1c1e583f929460fb40e08979078e0f2ca5187a9078a5bcc467891305421c1c38486e311f525b64ec89792a61258628883f987da07041da81370b7e16b42dd85b5131a0fe42998215297a2a74af388d1237e2584542855715460f141e4892f015625b4bfe84b1276a283a4b6ca85078a0f24474892e92c30f141e484bd094a2584547870581b2601407e43f98e0a0fe24b4c5cb1c26178492f47058042006421f944887f30fb40e083b5026e14cca5e8a9d081a0f141e383c9095e12ec21e8a8f150a155c221917522c63f3c8c280490bc20fe4908892a87db0ed409b94bd0b7e00842d685bb078a16d400c83c90a4a143c54e852114ea26341f684cb0966258404184bf151e01a454284431f9e3eec2408fd287db16ec2da83b5026e14942d685bf0a1e26342908a75297a2a7455195870c0a0fb401083c500320f2404184c1096a043c5428a8f08864614819916487db04dc29285210a1e29d4ac394bd153a0f141e48705098212d45428a8f08860fb47e8841122c91c161e489610e0a01a47e8493d872224f21dac3b512cb259429281c092cb04dc49d89c913b21ea4b7988d710ce086c19783b892b3044c0e74943878e0f24072480b87460e9c503480581b2035c4d897fd134d0ed61da8137127625dc4bf814f026e24ec27d8943145a148451088052756252c26584b514624af4512480594422014404880b115e240448c97b9096628c43d3977292870f141e582150542563a49dc3c507961b5c27c43b5876a16fc2d685bb0b6a59ca1dac14f06621b844ec87ab04260ed449d9370927b1ed49a1493b8662201c489817505ba1c1a1dac2130f560cc41e283cb076a2184489893985421c1a48fc2dd2b7522f61c2832f117923ee51d860514951b6e32b865b146212dc51246a3896628c2224c38513910fbe1278260826f16fc2d681370db6557a09bc1370a4a04dc0e08a0113b20fbc35185bf0b5a16ec2da96712b7e0ca4224928c8d470e1c1bd89a513a2087448b444987920f2c2b39857300e26ac2a687892b610fbe19f852907dd111e53b97f713590fbe1f782a30f4616fc2d685bb0b6a59c44a393592e5a234446b8329237e219c4e6982125e60564030927513490fbe10d85bf005200842d680270b7616d400c89dd2ce227e44e086572bb10f3e32d969e85431abc27c413793fa04dc0e0c5bf0b5a16ec2da89f4826f04dc0e083cf0542131cac3850f07de26ec4d689b90c0a26e41e283c9098226bc322919d2321106e23a918887df131cac38225123e0eec1e283c707920f2cbfb84f9308e130448b86af14b227e41f78a7f127229d453b8a6f0aba1914351919122fa45b48c791870bfe180470984db088e497a1f7c90f089219141e283ef22de45b4302855d15590fbe1e3841b07dd11265458a8514161814370951a88370f242ae8475155a18148c443efa322103c8be42a18a4204dc0e083cf00420f1400c83c92b0e020c287893b07de25c44d68943137226cc150860500d226c47ed8fbf1fa2129c23a89ae87df24ec01080190106143c09b81c1079e561c48f83c5078e0f2cbfb88fb121e106c27c984707de1abc224893d042225a44ab895d12c6129cb61855d12b124f61e283c7130626644c589910c0a5b0c253951b0aba282a49dc50f038204dc1e7891f078a0f2c4cd89bb12da084422484f8923f1e843cf8aba88935fdc20d83c70792247c0fa84490c9e128c54b898b12ba2a3c5398a990c0a01a4c2a91ee88935fdc47d9847121e106c357844912760fbca8d893d12d218144ab493d81ae24f4bfe89d913162a3ca4b8a72927b284c3028a08927725b454c80d714291126bfb841b11f6247c0c29847121e112449d81cf01560fbc4cd8a7f154a25b40a780690fa603e63f780f887df008400c80832b0e16fc2d685bb0b6a0f24370898d12c22a8c53a870507dd24ee1e283c9038624bc2488a8b0dc22a1248fc221004e00640e480cd094e279248bc38d271d243e2bd8579153923ee391872b0e522964b47897b14ee258c5558aad148a14fe3028fcc8893088446e885d11f611240ce89d9076e0dec5298a5f2ac22972224c1cb13b20dd41db441b8042006404195870afa) (ReplayFast.packedGroup 6 0x180c1db92dd0eda570454b460386f6180c54d92bf1579180ebc689ec878b04dc29193a68203111c42789d904265ff407f810101b202ac54b860302e6201c43083c48c0702ac06c81df13b2084cbfe8603100a06dc9ff9227153652f45484603838e0dd41c983530e56607a223c9d904265ff43f7885d01fe040406c80ab152e0f1696f92dd1d4e20121a6c9d904260e84bfe83c70796294c51d895714e6528c2be80d914ea111c0a78816852f20b414b82f3004200640b48083063e04dc1e2834d0e2e0954c1b8f8b1f3216fc0138029058a0b2409b86fd078e0f2c2e886030d6e1a447c846039212207c7c0823d1f190d3609b82970dde009c18f85bf00520d34bd482c50da21a8c09b434d826e0a5c377831f03f60d3439087b910610d36301882d026e0a5c013880b0da20d32464c8c92642248a1a6c147078e0f2ca518027063e04dc2df8029058a60dc11a89d904260cb44a58a1b144e035c464857b0fde46fc91f87d310c60a0c144834d2775180e14b831f0c06280c19689d8906304dc3dd91b109a9180e09b86ef0c0620c431082a4906304dc39086d1026d20b6c148069128d1b6e20a9112888f06540c584468d471c84301c7b905490a5e4ec802710160c9c109832d146a25044a78a0512c223240c9c213026e1fbc8df88d127f2291c28b8a430af6053c3e9819503162914bfb89aa804f276419386db004e064c4a78297140a0dc452387b107f225049ac8449a38223221fcc527026d0a5ebfe8a41052e0a7c5254297929e084c09b87af052e291c9ac88d1237e03fc2938940852f253c09b851714860a5c9c383eb0a5a28ea14bc1370a5a25020c9c9d9064e009c1e583c9262629141968a1906920a74502819303830a8c52541938326290410981370382148c52341c1ac5a232c91f889725464d2c98b934f047a20b49304193896e250c25584b51496193cb468a3d148e293c2ab8645256d009e36d89d9065a084c1d083cb07924c4c1e394a30326009c4a58a29144e053c0e084b7128612ac35184b51462193c5118a2d0aae47a492b89a907f228ca0e0c94b053a28941e383cb2946289c1e493131452252c1098a0306e228b43d883cf144212f42c88a231196225c9a84027826e0c7c4ec86db0a4604dc1579837047e5fc40f986ef27ba0f2c1e4931303822abc5548027301a61344da41c1826e1bbc9ee82af306e08fcbf881f3028e0f2c1e49313078e528c487821303822adc013896f136d009e01385bb12e1070609b86ef27ba613cb798137055e60dc11f97f103e6235c43380270b7609d41b58375259d064e09b86db13b20cb41098169063e0a5c0c98965092603cc09b83c70796528c0108019144e0a7c51886030f5e070448286810bfa0eec030808301fe14b48df8a2d11a24d621ddc23f04c1070609b88d3113e5d9c95f8a2d0a5a28820c9c2970db62764196831f032604dc1579837046a1bbc9ee8371309e07049ac88cb247e4a8c4e043718a4604da0c9c1371406064c3d89838832704dc1e583c926260f1ca51890f144e053c51486ef089206340c8819313520eec9a5883911a60dc21ddc349026e098c9ad83bb11a20dc21ddc65b126e0eec8df889d129228b49ce9261119220c403180650f9d252609b87bb30621c84296862114424afc518444984260e8409b87d311960dc69ac9838852f1b6c4ec832d063e25241e583c926260f1ca51890f04260e8414b8a03144e28940a786a306e206143e988cb0fde25da1b8c6a3026e0dc40fd8939046a11244bc88648d471ec43d786a314591126ba6844912f220e2224c3750506098c936844914650dc61e383c92ff2128c518864f0f161ebc4bd883910ca0a1cba6826306ea0dc24bdd7f914621ebc4bcc8d30fea25deb7988c9145a01a42568a20852f04dc01383c707925fc415781f303f660dc4bb8297094525de09b82af2fe207cc0a386ef27ba0f2c1e49313078e528c4878213004e16ec5488a9b12de26c44b8c38d307d25be1d0818d291d252609b97fd12dd1b6e4ec832d04260c9c18f81370db65ff44a480d9148225be4b28a24929327641938213065a1b6c4a4829d129d25b639a838f11a925264ec832704260cb436d831f026e25244b2c2af047e60da4a4c9d9064e084c19686db053a252a36dc3cb07924c4c18f813712c21bbc4b2894927ba280c4a58a290db6037c51284b709560fe425a8a31144626a451697350aae61424b2c0d5026e009c2dd83c70792035c06c8a03141a5fc415789769293258406a831f12da2594bfc82a31292037c4ae496592c2035418f8137004e16ec1e383c912ca25bc4a4894b2fe20abc4b8897783e6128c3c592f692df04dc4b0896f12e2148c5084971826e037c2918a9292df04dc37783cb07924c4c4a184ab096a193c3c58a89155228b455997af2d6525b609b8027142e28cc4b780df2fe20abc54d81f312e260da4b2c961063e04dc013896d12ca28c450997f1055e037c0f99837152e25c64a182978f160a5c1b9496d826e1bbc06a83c7079225244a59811251a037c1ba895d2fe65aca4b2c961063e27041e583c92626037c32b8965145228942ac84ab24ae288a4b2c65707960f2498981372fe20abc0f99837046a25942558a910ab24a4494688cb06ea48fc1b582630509259609b86ef07960f249898a8724ae4a3454183751286))))) (q (q (q (ReplayFast.packedGroup 6 0x21940f3814d029e272ca9e89e692c30dac4ea8377026e24dc3da89eb251e1b5c4e2495f826e1ed491989ea910f085c3f791bf247e218c491876f0771150e25f89f085d704dc11986cb06820baa13fd5e70656202c467427d8466259a058c9a104fe251413f827d046608c409b928913aa258405843518abe2262058c20d046608c409b9289139e062c26089e1003e0a8c4fb82fb0f5e4b744f588650e5a157c443854326d24c7405891f3260509fe1198231026e4a244e7895f13aa09fc13e818d0af2007c10580d7074e25ac3e981e706a2217441c885513965d341d892270ede0bd4491496b846608bc4b889cb2a7a279c0a7896a92e305344b5c52512e5257e13e813705f627aa1a8c01f01ae0e9c119822f0fa62174ba683b10f560c7cc1b89fa85f71edc919427f84fe0de44ea427f846608c409b928912c2294213ec27d046608c409b928912c2275213ec9f11342083c1198231026e4a244e7818b12d608cc11881372512273c8508351003e08bc83d827d04fe0bec4e589d50aee007c1d38233045e1ec4967886510ba079c4af88dc85f7007c13e827f0aee0e9c17d87b113a925ae4f8836b046608c409b9289003e25ac15189d5134227dc4b092df121e21744f0923f269612ac4f1496b846608c409b9289003e27544d0894512c2062c06b92cf25b6217249bc01f0b5b09ec152436b846608c409b9289139d04de11989d513fe04dc4b889a106d616b417489c48b5b27544ff813712e226841b592f310be23e4119822f233e25ac3579837126e272c4f589750b5a273a1b5d2f310be23e443087a50b8208cc2d785bd0b6e08c44bb89c512f2273c2d6836d06d627ac39181850ac24d9c93396730a5659c24bbc31f12f525c64ff813713aa1e944b889cf12ee0c7c1d9886112f227144bdc335067e0d044e58973101627ea4bcc7a5046608bc4bc89cb2a7a259419d89e713f65b744b9497984660aa4850497792e2273c4ff813713aa08cc11796b5138a25ac4ba9837139525d6190911492e308cc1189832826f27541198231026e0e1c1b5819d134125ae2e082330b5e0b24b034967867e0ba24b2c233045e0cf4c1b49639326299c10a897c826f04dc4ea495f8dba5aaa4adc21d03952556432889f269d24fe01b9430803f007c4f889bf053a24fa4a3d057059a42ba49fc94713aa251410d962d11a21eb44df922b063e24fc48091bf045e195490e868100c217f41304953a6ae00824a6c6d72335252e2188490928f26fc14f89f6927f251c4f142fb86a20be417d924891375ddc1ca429781b2500209bc37b139d007e4a584c1137e252c25f84b90a4a007c00b9449127e251c117829704c20c7c44d8137152a29ac4cb80d900d2212c2918ab8826f251c4f189d5042e1ebc09b489b929612e42e085af0b7a16dcb504297928e08cc2d7822f0b6e17f4312825d306e145c14b8a7114f629844c08a39064e539214bc947052e2a54535899714922a8410b8069064e0fac5bc4297928e226c5318989052e28fa44dc947113524fe4a38233045e256c4b38955127e19544a9821312be0984ba085fd306e0fe4193894c92bf195418f83f92e261814430896b11620cf428b894d2622257a4b0c9a106f2273a4aec0d91095255e10b971292a31e2c3b3489b81b2195444d494b937e278414f894a929f07ec14d494b853a16f44a3802508da44442688431125d25261bd974c928f03bc33797529137279c2e085af0b7a16dc4f189cb11365a824a1c3e7125d250625482a4927712fc15249378ac21d62487c5652519241ebdf82fc8b5b06a42d646698cd20a6a425c7ab280120c611081c8905b06741cb81ce892f0fac44b88af092e1ddcae0444988924fe240bc7a90175204600c807d2e51202e3718849122656849f68706900b140c976476d8c76552a38ac70f0e2a1e6a395ce0717fe15846fd46b7afd24be2351c3910395188637685fa8c0734eca988d268b7f0e14609404b8bce012a2ddc033232d16d6107820d04162c2a2d6c23304621cfc1b94447841e1594057960c87f31ebca7143cb87963ebc209913e879710442078fb4826f4c24b894019803204dc2df85ad0b7616d429189f48793084c95c9570878f241cc2143c58ba20f5a1b8c39126850d363d69408852f1ebcbb541c18826448200cc9d900324b4a080cfa7081e3eaa014c411082a44b2013c49109a1006600c81370a5625d200cc37113b2006419689c8803300644ec832713990066013831f00320fe409b86d10dde19cc01487210f06250c2668113305500a600c802713b2084c2fe8673053a00a2013c31f026e040437786d1004e064c55940278202009c18f89d9042a04dc36886ef0326297449d8abd06f64b520c9c7b90c421c82080c01913b20c9c0e040298b7e16b42dd85b513ea27e44e087b10cae164495a984280330fe400c40218f665c2a00cc027063e0a5c4ec8327105a276410983a12ffa0f1c1e58019302600a4425982329460082014c9e9148500661a689d92ffa00644a88a55053e0fac9c38a5c80330d344ec821307425ff400c8a41129e008606c819301fd0066bfe8021003205a404181370b7e00a411f829f127260dc0f981eb054e0b1408083c7079225741f58fc5272220444b14101829e15ec4ec821307425ff42238897115e04048df88d110c64fe41e287d3032a) (ReplayFast.packedGroup 6 0x5f2a46ac91f14461e345198a3d18ba23541ba8a4e9467288c2c08a330f1a1e143b3891f03b2288c2c187930b020dd41c895bf1b6a36dc6de8d8d0d92064c19e938d1abd247e51181f103f2160448f8697144b072c47483752b7d247e511836b0b06329c6428c51169e086c3d48575123e563a46fcb210ab22c6a34bc78d0f0a589a1b5c36b11be076434b8a23144a196c14f8bd08d2f288c0f881f90b021a5c0e58375148e56fc4744a478b0a291c29481f103f2072c1ba9279067e293c19d8583072256fc6da8db31b4a357c6c69311254a5aea527d5bf1a51292e0239294948f15fc2c2808129e50dae1b586970a5215fc2c294f303e207e40e5837524f214ac19f833b2b7e0dd451185830b0236d46db8d2911d236f46af83910f521b849f78d8c948b4fac71548e99b6e15646df4697863e07fc0f881f925ca1a5c0c1436b86d6237e511858101a515d60a794088a7354bc5cb436b944615fc6068a430f1a1e145f6967d25ad076651181f103f223a40e48a45148e303c3c68a430f0a289432a87ad0ec216045118c0b1442290c2ba86af0dae1b2451a8c110dc2292459c8a4b06d6563c9eb853903b2237a525c1ff03e21e4c18f832517ca5cc418d4a49842a0cc4ac74a4783f207c447481c9148a16045118a431d3a15fc2c2855b099a291c36b8a35027214a45cb4a4783f207c447481c929e2290a522ce9d03f207c447481c9144615fc60681b9144a388432a8a430f1a1e143b086d70d9228d471181390f4e2e645228ef10c0a14a46f74a458b06288c2bf8e1503f207c40e48a430d92388c37086af1caa160470d85750bfa13cca8d85391d21290e511857f0b0229047128e1b0ac23032520ca3f182615646054a3f8ab6159c70f4a3d944615fc2c08a3b93e2352251cc11328fd28d6511857f0b02542a474c57f0b0a23a2519cca90ab232c2514ce9d144f556c77f4a25944615fc2c085851c1e38442ad8c06944728942c08585144611a2512ca270afe16144748a24944f16042c28a2708d228cc5128f4b2a2a28a2519c47b0b0a1604513846908ea3ccca8a8a2494630044a3d4a2d8b923bfa513c7970f1a288c31f8a25144e28a47a584751e6528a6240847b1e55289e01f85a923e21324ad34a25944a3a5c23e8f4a944b121c23d8e8c944716a42c08585248e11ac511801307ce10c4511ca231e66121c7444a238902120c74b4a21982a302250dc6c9250903e610880f89433158ca984a178f464caa367c5632b791b0636786c10b85285616d81712869284e2e884810e9a1f341ec4a11858e0b0c17294d493e3350c6a2855d1aa9278609c904093ab08cc117833b250d24ee3f19430926f4734a5682f3073d009649b8025096624ea2d6c7ad0d01009600f80250ce616b21cfc60d073e01ba4a1c14d029e1842012c025127727c4058837525ae27522dec37525ad009649d85bd004a11b488885af002e27dc4f084c5128524ee00f827b127501ce0fb81ef00e5283e02d957c941b1eb497047578f421acc19787572666537a505c6c90f662602504c9cd03911a8e0ce86a2940f11bc31c8766940b087493e81c6940701249294a01a1a20b5485040ed81da00aa45dc19f12b500260c6820f117500060008009028127fea2d83f693fb048427349fb8b6e17bc2f6805f005527e666e8d271a563444b2e8d2c93eb370c6788d672cba37324f6cbcf17c22fbcb2e8bf093d71e443c1872081f303640a78069092e03e24f4c56324ad279e108806910fb488cab0461190fa08f2307c6110b2e183a4f2c5f12eb1278e12a829a93bb0cbcaf69414803300645c349d980325ed235fc0190d7d1cde00c8736834700640d149d180325e9a4e7c0192485273600c935e8c2b006430a49cb80325dba4e4c0192631271600c978093830064b9449bf80324f4a4dec01917510ace00c82b293770064b7f49b980325b424dbc0192dad26d600c96b693670064ab649b1803259ea4d7c019281926b600c9402935700649f449a9803240a232fc0190cbd269e00c9254934b006491b499d803246ea4cdc0192371266600c91bc8057006401545c38032170a4cbc60526e9241e430885d1092213c4834995abf64012498c93111e61ad24c9c2d527cd2646119822f067260da4c6c2132925262e0fb983a9313085c1dc49498f4a25224c2c6573085260e3d3973e93031ccc3b0497f843648aa4bec5d32e350af62e082bc92f70ce4bf849798f625bca4bbc12b176125d610d97a292e70274bcc49718f625b824b5c38f2e55259e04d93a892c3107ca50495f803209ec00f9292928b0e94af549118f3e5982407c3252be1150e10795628997085480842bd8de60af2261c7ab2cf112de3d29498837f0cb40df43778712203a1b5c7a927c10be6a1c91ce85d70c9c488427d8f5659ba09bc3312be502c61bb827d016212dc25989f1128a086496a89d4816304dc05885bd05d60094236933106ee0dac00f89e113c627acc0e89f1099644440e742eb86ee0dac13e8137003e0e9c119822f12be150c9ab8579032a130c4a280d704320bac055896113c6196c9fb93b30fde051c91f884f063a248c91382f91395258625483768987130c1bbc93702260bae0e780b084fb02c40e7811306d625144ea837712c215e40ca8217003e035c1d38233045e271413e82eb12e627ec3d583330772)) (q (ReplayFast.packedGroup 6 0x3c7a530c035037247da52fd3fd02ba13ba52ec5d12555296e16a955c9207240c41783c494b3028c1024a57993e32543228ca2936f0cd44db4a0f88da11ac31c85508283050450749e58282279238ac1410e291a9e0a086a681cf05040734a5382824c32527c1412209292e0a091e2948f0504a5b4a4582825382521c1412f9129060a09790947b0504aba4a2782825d5a511c1412d811a7e0a0869e8d3b050434e49a782825d6a499c141221d24c60a0977e924b0504abc491f82825642462c141243122ae0a0934c90e705049e1479b82824f423c9c14124b51e360a089248be705042f947858282269a17cc14105f11b960a092248b0705043cd4205828208122c0c1410d3e56d22bfc141141e101a2a0d3cd148113fe08e81af0285136e19992d288af1a84a5943eb89b61b9427f42038ba2160a0ffc6911d4507e61e096f483e3578c11e41d9804609da0a0ceeb028205a40ec83eb29fa13640fc879304061e1439081f11de2115c1768c5d0e063bfa0ecc1411d3a07c40b884f703fe0cac73294ed1da207e477881d908e6290c4368e591dad07fe27b81f103f23bc42a081411d3a05c40ec84731da2290c435881f047a3b5ca768e6483e3080c7634141828207e477882031d8e3b4427b8eff148e29147428e9d037247ac16d96a9121905060a080391d3905060fc8ef10b9605040ec8473241621c447b81f11cca552476b840f0afe07fc2a0457f84063b1c0fc8ef10f0a15fc3c985810e423bfc3818a451bfe38142ac91aa8b070b5494e41f1881a07e477885cb03b211cc90581f103ff080c76381411cca07e477885cb03b211cc905886d239a21d4401886b103e54cc306870329da3bfc76b84f3047a0c9451141f184063b1c43888f703f23bc42a08eff0e06291452941419d3a07e410187850f261e34439814103e213cc390414184063b1c0ec83db081a1e3443994fd006201840fc8ef108e607fc3ee87e10ffe21d451e811f059a05020ffc03100de555452541f183e207fc0308203030615fc2c1853290e707c40ff80610406060c0fc81d908e60fac78c891f09ee3cb23c6c1f103fe0184101818309b20fac10181f90a82161611a826087d707e410181d90f0a15fc2c187930e424fd429941f984be080c0fc83eb0b0a39ea1f5c3eb0406289c27b825f03f221cc3c681d9115624c446284891d5924c61f586910afe076451383db0b0607c40ff820304be060c29986fd1ce25414aa28e6712623972462c20303b205c42448f1490e73c8452b8eb88f1b07e412f8a2709ee080c46285850e9a3c840b88eb88b0b3adc0b88f1c83f3289c27b87850f1a1d840f881ff0406097c0c181d90afe07e42c0887316750fae0f881ff144e080c12f818309e213dc0ec83db149e1e343c285830b0a3ce47578f191cea05c4499876117462e941f58b929267289c27884f71eb21d347aa48ab944e13dc3c2878d0ec207641ed8a4f0406160c2c085850a6e38c47008e3b07d63c4c7a18eab05b61a44a4288ab126529568eb88a32989294e35a8ef8944f080c52984f929fa3b4474e8039144e29547908f090d26284c78e4a559d3a3bfca7e81d908e63b0c8fc886b107a047c52a4a5782e239f252ac6932aba17448fc8a3510e20caca0c4a538e2e10f40ff857f0b0607c4ba1853294473b8ca368e9c90d300e4a54886894430c8c6b348c59cfa1d3473d420384a2080a1b5d50708e1080e2bf858306d6080c46287192a5923167328ebd04060dac0ec84730afe160c27b87190a663b440b488c514463bc2462ced11d7a39940ec8473118a3b5c208940a918b160c2c2978e90e7123c0e44797aa5637fa101c36b0e32080a1cfc5cb2069080e101839f06d60b242798a52873f097475e8ef103b20f6c206825b2a6607642398ed10b960f443cb887510da399417987e1239a00cc023839e840709740ec83db06d607fc3c982e7097a12ec294834705e60c74439820305491e5e0ec847307a221acb738e6484071e5c10194fb053521ce2c08583249a3bc4a998ebd03b211cc3cb8203035a0a9413d829b047254141ab8827072e21cc4628e9d0e86290c510857094a707641ed840d08e63a747688ee31d96048401c8143105e0f4a528c6190b8528a662b8c590ab2317a22bc5810b0628a49268ee28017115c005979a949f160c2c2842d2f1d29163488693148a3b8a1b5c25d06d528b635c85a124b10dae1b58ef1148e3a747688eff145a076423984f9148653f4435887510e23b0c514883d100623dc08f869312060ab435c81ad1d960d24a204a47891e07621b5c1f103f2291c7428e9d0372072477f81d90f1a1e142c084f109120dac3b08ef90e9a3092523ceff1da23a1474e891509f22916a7e8ec29487172c01c920a947b39a4a9a8f0a946b47e401c94a8946710f42994a23882a502a510cf2d0a6e3caa48fcef1284215020eec7a703b91a5e1938d768a7310c427c41d98afe288c0ec8caa86d73b7429b8ee283b3160451181d914420dac34b8539146a23540a787b12a7e2efa29cc1d90a712356b758bec8d2f53e459c4539a9de290a0ecc36b03b2288c3c9858111aa0c7c34b8539123e28f44748333148a1b440c9491f9446160419688e88d2f23541b58a230d2e247c512d7bb1b7a2dfc1988d2891ab07c40fc88d529ea288c0f881f90b02289248fc78d0f0a) (q (ReplayFast.packedGroup 6 0xe3c163510586b60b02836c0a508d5419e62c8c5d2b6e2d12830cc930ac63212539c39d14e60e5a4e7c163139d40fe80b95bca06f0c7c9695035977a0e0c6274d9f8dae367a819cbcb070e3362817c379291540ae1c38bb486870d0c5385029a5a63342810d57f1911407e9698b56a02f2d742b18b4e96932d741bd8b48a02359546694fed86f631ea7f5cbc3070e33127ebc7ab0f4a33627eacca3070e2ef27e9c38507062f327e8c7ab07653f3e06f982e9f9b32ac96b8c849f97313462f963d1769226e44d839c9f9314cc37c96569f3f27347cf4fc799064b5c64e45f380a217ca7e2cc5925a631327e0cc832b7e32727dfc5b10b721bec3724fbd98d632fcb2e8cb49f77070c0814fb993ca3b8a7dac5b10811380655b83969503491449746bf8c421afa4c6cc6913191b3e3678c948e571cac5408c050ab638027d8c1a30a9d02a60f980a913390d9e1b3812b058d3ebe1d5899d00560814095831c9adb36c46e48d6d1ba6597467b4fab829a263254dc97715353abe1578eae8deb1bd42fd4eeba51a3bac6df4fa7875208127d1c0b100321d8a7d0c6c92ec9395e1728e569f3f29fc1cd4a15806228527cec39d07360b847844f919a8a54c4694404b877e012a7bfc63b0b053df67be9016970f05045c382049efb11fc8d64f7b8886186a7bccd2925ae35126f6c5f9080656149fe435d880610142d38dec84e73bc413983a913ca09cc1ae857e84e709cc13885b12d59367e3da87629b2f391c71a8d9f1132342a6b7cb7f1b7a58c46da4a799b4a4b4c6f74a379b2e29e451b8b7e94f329e46b74f6d867e0bb27b5c0a32b9524ce93e974512653da628a86fb1d231a747484f598c7e170a7aac1ef03fa060a5c1c39d17060e6a7a7c0a304ed3546afa82049a9b1e9c3854ce399c6346c6a6965d1aa13d2e2e8972122053d0e2e9875d144d3a161b987391d093ce606f938a9e6702742514f2dabf241a47e195db2bf241a42088fc2926717bc4994bef97ae2fbcb1a8bf0985b0abc1cd4c21985a159c2ac8c209e571ce439e89d89e43559c3c24f1f8752160c74ec6e51d393c4e3c48f129c7738ec5224f1d9672462a5c1c2e106e52dbe2b396f896bf2dbc5c18b5f2cba2e0278cd2970e421bbc1274f158f3613ba4e7c0bd139d3bc631d8ef09e2718fc3794f0ba88a13e2784c73f23d939c60e28e7081a3288c0684e5d8036397277fd19520d13be60e18a2314a600440664ef186be09ca0bfc17f03913bae6948b7f1b7a0854b444ee38282102276ec5f312653b5e507892e9da3149c29483469d971bcc2c146c186721b043904ec7a186427c16a90469d573aac7b68415205d3b0e0a084049d7b01040154eb98dde0ce40104eb78f6624c2757c33726153ab69b693f29d57408481384131ed528866988a2117093a8e19f8a769d3b1ce42e146f18de21bd42e14d7f8ace2f6a553caa71bbd2b165798ac5064e2bc2264c5950a6613241134d679ace35fc6ef4e97842a2b1a748c69f09f13a1639e85c29ccb16c47324a7994f23a12746d6e920d93a267f48fed08ee3faa742c32b1abd39f64f284069cf739ec8338f7f082241aa73dce7b082a103c7bd4e7b9ef2104c83046f38dee1bcc2e14e758b720b1a738d47f019a059c5114e698c72160a733d2ad2bc939962dc86fa9cbb008c0b34e598b060dcc45586fa9cab0d741ca4e3b86ba0812284c50902cd38c652383471c3f1c4c38e85829c2314142c14e0f9aba0c946d74ba9a0362ea480a4a9b953608126bfc32b170935de7d191190822446a53ec05b14f9350e24c9244984b4a640a14bcfa2fe457c7e0840f1f951b6e7ce8bcf0db63e7a5e7c40f08223e821e5c3cb179e44e260ac5fb13492c6e58d901a9817144c9764c0983ea07b40e54c078f121dfc39045f78a1217dc189816717fb14c437d4be5aa3e2faa5e8c03f091e569a5e7d147082a3ec25d8c21d23a12ea620a8f68974b00ecb7b93af1747266c5274b97a6ee1a3a5c9c0312aa12e1e283840496f3172ca664b53a19a10547c44b3b891e47c259cc17902fa0812590c2db21a12c6e381901e957f288c0664abd939a0812081c11102060812409c18d0e52204a55dd0030b8e400255cd1c91e9d2ade10f819d03912ad60fa81fb02612acea8082c102ba2a5a557c9a50ec12ab632a92c295571b44aa74aa9968e2d0c5a68b512cba2d4a553c3251acd2a96ae38c49189a2a8e1948c5c95432b7456c832915d92a7e1ce960305d92a7639b854c9537049c0b341d7a87e59040eb4a999b8e0c9c6bf4a9792720c6c2f58624952b22ac1614a9383920e6a548c37b1771152e2a58a8f8c7211c22a4c54913152a361b48276951733146518cbb188e597463847e9811a06e401a80b90fd204fa2a9c7370aa526b609081b9006a29543fc814291b7481c341924c8017173431583c10a6e1a4446d85a5111e22a400540bf935a00ac27780bf1513068c23080a8950f3fcc85e81b9208d2a16230854e950712244df4a818ace15645fe4a7f834a06840154a7d8a164dba53cc327066635e2492c9252d6129de0f6931e94eb0eac0ac820481c303a407084d494e7087c439415b875a056c10e91d1030601e44e64a0194024122538c6d105e11556232873b0aaa128a537c33724e9127e2c18141093d29ae4af829a900b109c4024a6780b201541024a638b92) (ReplayFast.packedGroup 6 0x5b3c65087c919054da66429367866632ba9afc7ab260d2dde96b8b7696fb144c2024b71a8362dc45be83231ab94d363ae87149ce3033c066801b1ce1286e50d8720a6872d74b408c92a673084403480d724c6599299bc0690432498caf24d7b9b7e35ec1938b9ca6672cc41938bb6a6334c6456146978d2e36e2995cc9325a6334a98ed31d16ad4aae1b292aaa6434874a6b80fea63f4b5c5a5531d991a0c9c6355319a8d62b72988d43716991bae37686eaa61b1e8c992523d891618d49164f7f8a262e46748939296cb4c345b28b9118b93cce04b8f3297b32d5c5ad8b31247a2d521c4c38917b12f86a1c8f7f2ad12cd659a8be1166e0cac5fb530dac1e36ba984d7d30921449e56e92d315d1070689381c11f494bde3169476a5c347fc1ea52d993124b649a040a983f602a289bcadd15da0ccc561513183da072288fd2d725b5404e8989013223e2e12809c331065a377a804d0092026120c2429136a027404c240900ea5b72eec0578adca5ab49b4a6a906ca28346a480a9141090e44f295ecdb92e3e388a95dc5fb1e3d44c662e8d3106662da288fc32f175927eec0c93f729ad11d623a911f090227ea894c7890bf511d6894913708ea44c295ac5611c8d4ab63458260a21f443c17851258d861b4c2e15123890242f288fd12508f6448a804d129224a121c8045119a232120488f51878b9e461c1eb4be980d211224bbc2a3004a0ea478f878912ee22ac1b6438197d20e02955c63b0e814a4e2fc9292a553049c16152a78cde134a952ca7d09454a76164839ca53317b425146eb8f121bac4bb4ee38bda3b8a94bc66f0ed603bcba8529581ae498a949d57f080656142fa831aa51319bc944528f862e29f418a528981de0a6a93cc48b0199499e2c189e50df54986379831690d3047c43447d98fb204fa92fc7512e21496e14796bca4b30e14adf52578cae465a92ac65519692e268df8b88a4a7195ca90524b824e0b12832d003036e415a7c8cfef036e410278acf1509f1364eb8983b9180b58dc7274381a496364c1c08de6871330146d8838917d5366eac78c889a7b4b4c6474c05870a0e0c6024d239a46366c69e4dd9aace305267aca3b1f212fb60d1906c9133371c67a8dd91132364a5edcbc7031631ea2dfc5bf1a522f6c1c38d4894030c141ac820485a70b4c50045bf8b7e36fc1c48bec8b7f0e0c2df5025a2021d3487c4fe9a0ca40940dd8fe8a4972fa45fb5065837a06dc83252438466273291bc1c503860812915c3ab024e4e7a789c7911e25489e2d392a6a44b0b1498d8a3ca30b00e49544127824e4612911c75321f947260dd91c8a43319842fd51f38e6a247a8f7c7950f0e1c82846c19f2eb9418e846909c9d1b26cc2514e899d123a3423f848520c547b682790ef05aa429a234c63508d147ae69d92d31a4d47a63998a8f0921478eb7186a11f4f04ac0938fa70581473e31a846ea3931d4c2b84e69a6361a7231ac6351cd146f6a2b846ea3772a3cac08930957318b455c51b98eea4cda7eacfd519052e5624c8b952b393b2e1d58eca84f309e416349ab8dde26aa616c2f1185a0bb280fd01f169546c665791ad969e321426d8caa953b39942c144ed89da2a72608ce2b1b7a0e1c6084c0f981e38a41c38dba9843428c82582d1218917de2c38c2080b301642fb40098ab600224b7c20d12dd46ae24291aaa20b02c44e84a638072298a481c039120513fe01a84fe947f159451f48fb8f5623ea508c6a11421278e33789e2932f1e9c4cb4f498f56533a542c03727010ace37c82b294df1aa488245558cce15521b3c6a11e91069e0d38a8480ff0564537407b8d520d9a03bc07b00ee01fc012802a8be708d42f947c584521f124b7c57912dd46ae31698269e770e9479d418f8456063a8cec2132a81046e1d2811a92231acc48851978aca53aa4d5d68b1355462665592d3190945968198c909c6f3fac6444e0f81e208124bbc2a3004a4592344c2ed12ee0bc2342c6850d12262a6d0ccef2a1e33d26aacdbf0ace2fb26a5c3192d162672479c7c1285519264798648837f29b40df4d0d9c9238dc68688991b4134be3598d258f3e5bb2690cd551a96338444c8d2493935a2c4e44cdd99ba34846978d31303a34aa5c8c32d172135ce70783211ae5461e8ff86489b47449489584111f51359e6d18d66944328845bbd18716d20c845bb5187864e0cb468c4b71a8360c841968b708d2f1a5c5cc49fb88ee44ba275c5eb0bda14cc4cc850d09d627ea8c2c12b040945fe0d08102a2fb008c0d29542a2f31ee439051779a62346462e970317b945d64ca848708fe43a28b6c6d30cbd45a678582eea2cb197c7ac4dd199ea35ae6b58dd12cba371a8b1c21516fd457e6af8ceb1b6a3694b2e8db297b32f6469383871a79456e2b1856517f11d563d18754a297320c650832f189d3dde6508c830652318a40bcf77102d451eb2c8b5b2d32324289fcb5719a20ccc6465035990640d47e046f18de2160a367c6cf19393f2e7e98fcaa27731bc6508c451972597466146cf9946320cb9e86cea057317c8158c4c99b70dfc66d5139871e367e39a8d9ea25b33641bd8c7e96932d245a54fd39fa659fc649503f96962d5c5a4903ea2434f546464fcb9f96316288dcbbd19463274b1e8c82a22b1ed43b35011a0223232889cc9d22234b4c641510f85da)))) (q (q (ReplayFast.packedGroup 6 0x597c5c14b8b866a0dd46fb831f298a4caca778fcd074a13e449784d9088244a40d6838d207e3fa45c58cbf191a32d46688c7b0dd24fcc7eb865b1e193fa686b8fe926023ffc54290faa2530e6c1d484c909f224bc8ef8f9d2fa21602536d5bf20c11d8e19a843d0bb2109c29384bb098a0c7c012868d0d0e09443b1919514da4b4c83047638ec644a49cf50178aba334a7f4ccb5190e4584ade47fb90f21fea5c5d2d30ac62e2a6a9ccaf19562d3c09b8c649a9f081c0e48b3c9a3f356c68f94072451346668c930f1a9d347e68f930f1aa5379e1cb8fe89477405c5ab45578aae3332474c8e90ac628ea6e9c80b10c12e2e6f38dd326c62e2a74bc2191d2d29b68ca953118c22d2c6488a6d04fd46566468975191a33447eb8c8d077249b44304b95804a00ac5ca80c8952b50d454a4b97a32a590cafc9069172e3f0a96acc4d2a6231628accc4d18b2314450c8c5e9fcf035c06f8ae29bb7025c0784a418dee29025c0d20727e92cbe63b8fcc96070ef41df915895832b0459b4acb95962c0c5974b7596ea2e024f8c9f127a537262bb857b0afa38b26cac5f3049d355e0a6830098571e049f74c1f9baa15746dc4a3b91d2155c6ed49f1947627c42ab8d5695972b2c58594dd165d2cae6ca8cf71b92376cc0e8dbe947f56fc6aa46198c3234c22a0ca3f0a823034615855d183d221e44393409653060417848df91be2ca47f38b1c91bf2cac46f4fe78aba2cba5eec5630ad22f72724c5830bf61cda5ebcbd718b92cae2b185571655272e4e59178956b0a6c55a8a6a97e72fd42ab8bf29ac302a449c4b95939a04c2540c473150124ce12c89328d8326443604925924a28c2005c47b00152a666b08a98947f28fc72449e3a3be4b524d5c42b17291bd619c89aa8cd719ac37a463781de278a14cc6370531152e052854a956300941518ab0945f00941518a2e94f700941518a7a93ef009415189f69ed31e047b443b587860ed2275c5b709d53bae5128eea9cb30ea472c4ab38d422aca405c32b10153eae206977a9daf11cc76b4ba5804a2e92304c5c90c1127fe1df89fe9503070c5404f438ebe3d0a499cf5512651b0637786c0902715844094a07813a281a3abc3850ead25a61df89689f471ecc7d14653864e3eaa328c6510ca62072726ccd3198e15845e34c239c9a30a46178559184535861998d6096db401c0de81bb1fcd099e045943116da099a69ecd3d199d53be61b92d3188153b6ad981fb277d53ae21f9718a9cb4efc15254e398be2ed42b38c58a9c3094488ed2890549394e92d85829c9b394c2b3855b1c99401e82e911d0372401aa6bcbc707063232a67cbbb178e2f244bf8acc8abf157c5e354cd8ed60a92a62cc6125a631aa285c50b040952f6a3f80cf26b60b1a936cb57101631aa095c2c3058204ac93654b780c21612a59c23f05490a6614c965ea9530a5415254a194d60a92a4fc33b2e89526662e8b4518b2136c626548f847e55fa590d48f29262c84824549385b20b5c82c548fa166522e86182dd208d1bc63c086f08c33086457944298852128a1fec6f30b8626cc30c824707fa17eaa3dc2192ccd3cee06b8f3aa8db1bcc4de546b84aa55faa2dc24706352f5e5eb83331665515e09382be9c935b2472454418eea0512721ce43070e3062a1fd5f503911406370814f2ab214023f4c47d0fd145162c987bea27b45148a7840f227950e600a9612a32b465486e85c921b11f1677381b91d3102b605687c4a86f0c1c1ad8582a86b0ea415f542b885e14cc25394daa843035c4254ec3aae63b0a8bfc3a922fd4f760a093dc9a2f1b8c68b541d8a1e4e4aa0dc9b91f5d3926712855f1c914e4602b80f0a56b4e4401547d98fb201ba729d2b51ca5456e10785908e0f1ea438340e79cba039a52fc5b3249a297a77fc03300723dd2691c2c91a45383e0fa81e90a223c5266eccdd1a5135568ad8d5494cf3bfc796430994ce0c247075419ab7e2cdc5f8936317ed5036a4094ac9a9b07cc1ac831c8cfb181433e8c8199023532a01c0d700d26122076c0e901d94ffe8008f65295a3fba9f8c12714854fbe3c185faa7d71b8ca4a4e41adb636243748e408deb0ffc37a4fe985820b4a7d9cf631f663fa420a907127d306dc81c53e7aec2133a9f0c7a52ed54f76296851708093ece7d9913d082a453a9ead4072c614f4e4f88d5aa5c3067c2a752cb87fa134a8edc3a72f2503ee05780fa8f2b476c11e46f18f121e443ca86f09f4f3e9c1615181a19641240dc8ff4a2e34b2c951436d855e3abc3c4836ca2c332ec643837b18f12a3631c92348c974b84325413b827646048b0841322e10d960518a8c83b318ec1b281d91485106e20d9190a7a330dc98b8c86a79b477c341511fa23e4f0a5f2d2d717c94f0e57480af178d4eee04b84a2a233446488e53b5954e317469883291a314ece250857ea74f06e49f853a5991a33441948c6aa73f26943b14aa7954e0c841978d86a73709f45db53919336017a6b9c6f325f1344e4cd927494b335cc689409f813e2962689cd1318b94e3653b829a9a27344c1948d26a7173144657832f19094e1e06380c113354e0678497d326254ddeb258c94942b1c0c2e48a14929f253c49c536f979e3aac24384852fe911a61d4940508d1070620184050b62527a080cc8318ea0dec6514029838200a4080536d98c6) (q (ReplayFast.packedGroup 6 0x151c1b5400380d61ab405e80c50186000c111852923e20434ab246ad8446000c0358115061b560c0c1406b822a044c294800309ee1494295806b16421da417882232e8a538c55290bc80d70a8c001851500d6149426684f10a5613dc1518a772516055c0aa82232e8a49f47aa829d09860c347b683ef221e0b1c8a2835b1dba09842ea8a2687df16cc2d5862507dd0c361ce83952ace479c25194bb11364aa418685b30b564ef2261cee3075f4bb4130406b898212ac00184f704461454295928b2e8a055403582330d5a2a0a11dc91311620ebc11d90332bb2130c32b865519c908ee7218e412b8232da05dc23b01751ab614e835f16421da4178807086bf0d5c73a964e84df037c4b7423b99ea27d44ba8605065227c4b148d7c82ff343405dccf513ea297c4ba407da26a3ea4209912a80d7000c244927d09e2153c11197450a56145426084ab07c20f7c23984f705da01ac8cf876900e30a8c14e8071154a3f2a035c37523320bb4945958504465d1493e8169054603cc14e974111360e741ca881106be1d0c9428761069209bc356879d0b86176c0388fc32bf2012403e806b0bfa24cc3eb87dd103e230cc0589dd01762a9c96b8bef1222156c1928d648177416c05d823b19ea27d42b986570fbd01f6176954d14b240d2038c9f925ae2e4469d400380fa044c00188170446073c0bf8ab705c207d40fb833b28ad000e001881709ee14a429281cf00e2179e18f833f1f8901c615184cd092609741ba817b063e088c0b480f32c863f0c3ed8a7900e25cc43eb8877296257e44b085e7008e2fca3edcfc304ba0dd40b480f304a25df44b085e7008e2fcc7e645e7a3323f0c03587db0fce3f345cb91752dc9000e40b84f704460f6c1f084ab039e4b9455b958327321454278800305c2490c16282510b66100c0714003839e4b94295851504ba066c0fb81f504464e64ac18ab70a4a12ac23981ad063e088c0b480f30bce0cfc14e8a7323d638ec3a196431f86418c5f280710fb61f9c47880032f42400a2f3c16901e60944683802b080a08c4aa685e7067e31743028a2e9a0f0944071831f00ba100cb6985b127fa09dc55a833f1f8a0a8cb218d0725a6338a600cbe521fe17348804be58b92171c8814bdf97be15946ad455f998e157c655473ba80a49a413b873b0a9927765f289dd180120667e9881894bf3f4450fc6052ec1205e151852904ba044c084833f09e206040bd852b0a4a145418f84f706760a7440b8a1f147f1da47e5876914be28fc8654a5fa7ca433a50fc4f70a2a14a4292852b09e2205c25590350ed23f2c52f82d32196338cadf8a1f265e4e82671cfbd29dd297e1518c5d219a1814671481784460a8c1ba839d072a0ea439a9405040a38ecb5f881709561d843ce903514be3436adf80bb1a0f341c3028dd09a0f37146798d692cba373a52fc9f517220eccb218865113e33d452f860503c238fc95f8e3499eb38cc6848d852cba38f240bd6bf072a0e741ba84cd09261cd43b0879d206a0d2467a95bf102e162446789131a0e55348318fff222e258481190e89a0f317469989831a5933d65c89643182f333c3028cd0972331745c88d5881774b4c4f6820f017635ac6d04c13890e304a40ccc5b176a313c6268c3118ba195c30287df841a0fe22f3d19921fe42648709101215a421c7ca862d04560efc2f385cd0d261f7c40c4a8387c22a0a3efc8010fbe01ac024800120d530366488bcb195e243c6684bf3a102422423f8fee973b06e42b94b97932a47b4a5c9102972318148bb4b2b873a0e5439a97649597329c6578c95195a58a46524a69978a3932532cc95193615746514a5f94ca377c7238c291a1638d4a6f818d14bd2996b1b86051bf62ffc67e8dab1bf20634b4e8a5f841a5bba4eecbff19fa27746d549f19b9a305c68389dd8cae4b0a4bace3f1b0e342cb2e8e3492235b7c5fb48d5a7ca40448a8489991f635d240bc58711aa15945f947638cea587a385c9751d2d16b6a8795bf0b22205c6b140bb8b22543c46788d11226240405d870b1b021ddc2d645bf92ea3c341088b0a8b17066c8d98e65239d0dbe3b483950e6a1d82049c4bb095e13143b1840d004a14442948527087e10f42138ed10d1a1a1c128829f0bb2024c4c084f90ec2297c4d241bfa50a2312049c5d9075619cc2c581bf012651fc5c841bf87560c7c1cb9437172e27c496a4093863e00940df8093033a4aec3c4830706dd162e2ec83ab0ce600947248307172e52620dfc5411f964f240df4093839e336c2a0809319ea3bac5ce8e1b163a388c6dc8e2504221ca469740938b7e162c6868d970d662b2c049897513ba1dcc69240939b9a29a46788a65170a024c6e1458bab7a3a5c2c545bf99ba4b4c690458bab7a162c5958911113106fe2df8eeb1a8a30347118db9037e2e62049c3a70cb6024a5cecb99173a598c5cd4f0d92ea3a5c5c24b118f461642584cb09161615645884e0f91722dbe6458c9325d62eea50fcb6f143d3056630953118d52e2e10891da8ec70cfc012843d084e176434686870ec609443b0928518291d8e343868d098a12ec293843d0ec617641708511095e10340128335053e09447078b8b038a51fc518807302ce3be2707c427087a149c28884bb095e0e6c26483a91f7e13e474885c30bf61e2470793cd1e11383e28885811c1e) (ReplayFast.packedGroup 6 0x2d745ac92e716a123f633e8fd1292e287c66041d3896a13042638113022e042454e850f031b0dd418f8003054644ec5658aa909e231a447e872303a60e4c3998a75193e325c6318c39190637dc5de8c9b0f4e195406f8213031a251253ac67d1546525c5e1818d197919f66478547990e58a464441d398d20dd418f81d3039206145b78c690cfa2a8c2a341d386ea0c7c7ce8ab9155a074c5c1949714e92e0e6628cc1197a191499a48fd80062aa46348375063e0a8c3b088fd0b061b7459781850cfa2dbe64f8c9714ae277c641467d9546324c64786450cf92cbebae8b8291fb31a400182a30c9e5b2c1f3801100260054b6281670a9a08140c288fd1fa2084c5518865192e518461c48fd9926323c47e8c8a95732ab45518a74955b324c6478c8717764b9c6454aa39fa2084ca4b8865187e51846594a9d822e04240018ef11c76143c72e925b153a09d2175cca118c6320c1758b4c951343e420990de95075a146474a798aca157a53aca570fb5299e287840494bf13e428188da86fb5a5c1be8d0e94b322ac9558582945f32ec98b8c469457000c1518e1f068e45147654a1da896324a508cc852b7a32aa4fac229001527c6315975493db1d849428dd893bb25d424849bfa8322f1a4bac981151e1d824b7d5670c423c82499c00305462d646678cd52b76323a46ad5b90c1920a61ab94568fbf1c143ef82dd1d1120667a7829a90230a8c52b8fd5219d1f6e5de8c9f18724c0c64146db93ca102236cc5b32bea4ff2362c0b10bb24e7a2e0c62d04dd16268b98fe30822460a2a3c6e318c10da64c5836917c11506b729102899b3d2c927405d845e017401544c38caa321a233ce0725ae36c2230c0a508d90dae6438bc106f231e21b1cbc7191a333c5568cb4861b0ca464342319eee444a111d2d717d504ae11d8c5929c64a3462640a381460d8ca60924a81c71bc428640bb8d4204aa05ac12706d5000e08a800280e34d5cb3487688007044c00180710446560cba140038446527c0388223061a0cfc0bd831f0a56149429480712332000c020908d044614540798109149e038c882837514e61d0c9cc92e5141201cc15f819b046216dc2e080bb08121bec533875f0eba5c942c18d1d092224bc05a8a7881c701c40bd82510a4a14a428a80030546006c0718461099a126403881cf0a4a000c1ba893288c3423425580a7092109be2e6864d23fe47e211dcfd3205507665de8383190505560aa8bdd17bd05566a48d7f1a89041e190832f1b1102fe5518d1a81772874adf8a2a80e3044c03840a7afca100a038c54700e207ec083928a80e304542a38071251605547aa822312de29d429585250a52145405380b1000605a4151826f0f7e02ec26682f10d5e13cc36286d9136602fc2fe8ee3144e0ba425181d9142211042a088d5219625c471b8589119e232c48988b926ea40cc5b740bf899a02fc7ea823b093200a473d8eab179e5e940db87db2f6618145e4423b925e153c6088c0f0a8218147d99191231a41c481c94e722d502fe8a08fcc817714ac151852504de1efc14e854700e24a2c0aa81471eaa088c4b78a750a521454053800301e611cc2558b8705e21abc36c849108825f4c2338461144e1c8c05d90111faa25c45e28da30b12233c465823b1c1d02ee05d80be88c311847ea8e7b1d561b6c54581b706f62eea233ca1105d111861e580be87df1184248426f80e2029cb97417fa5a62eea038c52b05461494137829d044625bc53a85290a2a029c2a3800325163d540aa815700e212ac0bf407185461efc14e80711fa60dac8d092271cd2093c958826086d74aa498d8a9484df0a74111896f14ea14ac2928529014e151c00182a325163d540ab826f07de4aa49398aa520122cba137c29d044625bc53a852b0a4a14a428a84ab154a0daa0bfcaa5201220647e640a7822a149405340bf817e4b5c6ae8d6d1b4e33a46d48beb074a3f3a05fcdab1bf233f45ff8dfb04de381a053c2a30a8e029c294852b2e824a2c0ab81550a2a29dc7aa822310520a744ba800309860fbc05f835f2fa60bb436c84911d1a133205fc5470546029c294852b2e82000c0208811044620a414e928b02ae0fbc7aa89750a2a29dc1ba89bf088202fc26684671e2a1b5c1728a930a820dcc85e8723274a25c496b8bbb0012322a05fc0030a8e029c020928b054614a429597411022088c414829d02ae0fbc7aa89750a2a130c0aa8a7706ea03cc23984ab017e2a2427c86af0dae0b94549837306921c8c4f885fd02fe3ddc05dc0bb25ae35b4bcb89ec82ff42f499589dd18461e7c0bf49f18db61cac7bb90bc93830b6c73540a7873a0e5439a83a9053a25d42a3800304460a8c9458a772e8a010428a85290a56055c261974107de27048be80a7092213342519651136525d608a896f8a8e49f2499c92f1f99205ebf190cc8a8f04542a3437d98e60df45dd47e7a5da0a6c94496d28fbf3df4ad447cd8ba21f323eec7db204e40f424090388fb71f6c8b7848323211f6e243848522d51b6e7558e7b006a1ab636d8eab15722f3a05acbcf1d5602d436d4547867e151a096c12d00d5151e29485250a8e0974001831f0546133481a9625093224bc8c44547867612ac29285290a2a0a7418f836ba06a5314a778ce325a6321c061d65d191102f66298c5518925974618406b814a))) (q (ReplayFast.packedGroup 6 0x47143f280b882a3171c10a8577074e035c491925d303203fc02385e30c5a00bc04580690c1a239440f87c1031e4eb40a8881497bb2ecc3378bc097b7136c5dd4bc5aeea5d7a5cbc5e300152e0e15f82c1004653025b7c657245e037c91c4b69a752394a5b1d70913092cbe5978db904262e62597c21b22c52ae62558cea955b36e45cc832d1a89254600182a32e1d0d466e08cef1b1e372c1a88bf08f070c9c1968d148187321c6418c3701863182318c78312a10ebea0f83ae8a7b160c18386a688b318c429e89fd2396116253ac5c323e655a2536c2d52b3502d628380b4947f212c6464a2f986631842248ad89457013407849df83ea54da4dfc3a50742357247ec069203d09fe3d4827e911b137463848739bf2037c67e485ba4d212421eec3dd008120a6283853290233dbc81c841320591f7e7db9143082a455a3ddc3751f991ce6036888d238901ee03d8b69042634c236ccd5318a119f632b96a68cf318ec13a46719b4a2e3436c8df080d7097403545ad9a2a34fc6a0965d19bd09ce1398cae86c71ddca6443618baa0f9a1aec6571ee1074ebd883e6828b051465741a580060a8c55488fd198632e4622965d18dd051600191ac816b016c0b3407b842a086c5b1406b80f60514035811702260a7408480b506820cf4058831f05463f1416994571f4e16cc2dc85ab0e7219c47d18a2a816b109c1f4831f00060a8ca778aa31a7a195c05a8fc5034a12ac24c91b10fbe0f341ae81cf206906961518d3d0006073c3b48b3d206a08ec1b140b5863e0cd433e407b828a045c14e81090546131c25a807b06820cf40e9407b828a1da40a2806b022e044c14e8109096a130426383e9063e000c1518593039e01ec33c834704760b4c1b0812713264894a6a81a480f72e1c2c9833505de01ec05a414580d6109c0a24417873a560c5394145828a01ac1f48113053a0c7c2d684ab0932105c1a0833d1f8a1a943d9837500060a8ca77901f1a7a531432b814d0f7604e428987db07221d843918811191a31cc64487ad2729204696987af18f64e5465f47db978e4b5c5dd46a59c020e7220bc375063e000c49991b129de2a8c80f8657082e24ba2d6c14506ea01ac1f48117053a0424128831f00060a8c2d6833d203e144c3528fc68f771b641a68c8c8db31ebc8ce46a5a9de338c10a92d7191e321c64487ad079d16b61ba831f00062ae4499833529de2a8c80f865710520c1418382051a9a481c27c8417879a0d7464e95bb19050d76302956110b6105a0c6c50f06b9051625a84c700d6045c089829d02120944001818d028a1a94a9e84032b0a1b64761418d866a0d040c64361992232bc66a8cb92f66277a139c0030546321464a8273169d06961518a75034a321464a8273995a084c50f83b0834b2ab410983b110ca227c51781a5143e19143ed41a598864c5c65b418d896a13042638593170e06346a1854b0ec206920c6c4b5098e164c13984c10a1e0a8c0c6892f159506962c9839b06c202d628789a680d7045c089829d021201ac0d28341067a16b418f8fc505a6515c3dd831f05461c7405a84ab147d1eee8da88728b5b0a8c26384b503a71eec05a82d30a26074a0d2c06b022e044c14e810904a2000c2d68347137206944084993860a028c102481180060d1c18f949905a60c141028811097a12c48d88431016201045f687de9023000c7e487692c4a073c88d41a5898e000c1a3831f0cf20b4c1828307040a131c33c82d30146049c25a84c101620a8c2c981cf0ed248947e994d5034a433c54e8a751f5e295c02095d111f916b6035829d063e0cd42d6867d80060a8ca628aa32c6e407c13f867d0d57084c646467d954658dc13f880b191a21846c945ad822612d426084c7039e1da4408850f00060a8c89d8aa90cfa23f4a4b8fea80d7045c14e810904a201ac19a833d137216b400186ab097a12c48d8949913260c1418382051a9a0e5492183dd1501264e079964317ca10c479646ab90520c1410295f50d5614ca414d53d0a6516b608981170212131c18f85ad0cf11a9615183050d4a1edc53945ad896a1304263837523320c7c00182a301e6164c35285ad2a9a5bf464f8c97169a320c64a86e1029e26543d3919d0426277c4c994948d4b0c1409392250576354233cc003054631746188c4d189e316c5a286050cae0f1a035c113022e0424035867900060d1c37e9199063e03cc7e285ad04665afc7d3882914de16cc2d586a51e422cba33cc003028916b6afc8fc32c8655342f0804900da2f94bed41d3817a313a0a2c523068d01ae0898117053a04241a081d3172e0dd418f8b6f172e0c7c33c84b129de0dd449986571546000c8d8892f028a0e4c1c78003167a110415196371266195c079851109f213643cd806b137e08140a381671706010c2b285ad21ae5ae47c94145a656191487d814514da32325cbc4b50982131c1ba831f0546589464a8c97193e30e4641892f29be2e46220895496df12f455c41d3863e074c5b74b83874e32d45ed8f3896df0dd42188ab9a9de531449982310cae2a8c30295610dc63202551d02919210d8e30295d906c519e61ba8003236253bca6289330462195c33c864526560e4c59e8c0d0c0a57641fc8c8c8cf319e40a28c9083a7164c0e94a9d988a32446578cd517965ecc9814a7580060a8c5a78b3116aa) (q (ReplayFast.packedGroup 6 0x1edc43f9233072249a243fd4bb094e540a42bd2a124151f5e47a893e889f36346db8d6f032a215a226c0b1139e46d2225d29329450a669d482990b050ed6923906d0391062632a8a90801f2d1410a87a90b0e1bf44e389c309f61b840a788bd18b65964af39067101a563cacf950f2812232c2f085c90d22104c02480310242225c45c86510fae1fe4484806d23ee5c8c2b383b5296227fc43f887b001e22a40c489fd089e4ba21dac4d90aee270c32a939d28261104625931318ae113422583b48ca3048401885e110ee228c328881d296227f422580db092922f61518ad7168a2f14626481983f64a923f9d3bf0df51f6e1c1806e8f03045403546ffa52e0a92306c1f5033a20621ddc5690aca334a13ec25d04f90d3e0e89405274107fe1e181fe866f13e40e58391240d024e151809282ff19bc152406f80de2cc4292817f178d09f612a92ac82ff01bc5988003159a08642c3827d179a1e8c58888d710ce05fc5db8bbb13121f6c194837504760d0c5e5417f80de2cc40018acd043209f45e68b1111ae219c2c3833717961bbc0bf87da866f2eec0378b3100062b3410c827d179a2c4446b8867119648fc19b8bc90b0e22f45da833b17b60a7c5d980d712922ee41b697c304c608d4141427d869e09f45e5434f866e2f245dd92d3063e161c3ed8375065e0ca45da8bb7069e1b54178434f8f6a26840378b3102b251b42d886d7273d0cde306827d179601bc5988003159a0864b1688d11202232c339858713422eeca6787db063e0cbc1948375176a2edc19b8159069e2614bb18bb30d5e56cca5287810dee4e7a1a7cbb917760ca45db831f074248fc3d6857700de2cc40018acd0bfa181437f8bbd01020eec5d9865724ba0d3c46e460d93ce2edc0378b3100062b3410c962d11ae219c3d687f317861be430647f3979a09f45e5806f1662000c56682192c5a233c48985870fe62ef44cb86050fb61d3c92f47f380de14a4598433780de2cc419b8003159a268c4cf87f32f8608fc5d949e784fa2f2c0378b3100062b3410c962d119e244c4f38bc317be0ca45dd4bdf80de2cc44c1852917792f6e1ba87da93cf01bc28a8b308c1b01bc5988003159a2eec0bf974c84fb01bc306417f977601bc5988003159a2f3411d89491d5e2ee2037c06f02fe2ed2037c27d178e01bc5e687a32bca235c43393c5177505fe13e8bc700de2f343d1817f1792579446b88671776133c18f827d178e01bc5e687a32bca235c433816913422eec3ed89e726660dd41bd8bcb0dde2ee450bd7c32d661cf4123877f0d833cac36048158f462f6c50b417f84fa2f1c0bf8815176a0cb45dd481584fa2f1c0378bcd0f4608542c888d710ce0c7c5ef8bcb0f720a8c566806f179a09f45e3821502d22eec40a933297bf2eec199827d25a62f1a5eec8d103c24b1a037cbbb04fa2f1c03792d297831a4c08f8c2480df05a403789a106664ccc1968bcb17823ada5edc1e127612f065da8bbf8e5e1cc44ec8eb893cf2eec13e975f178d24160a793aa902b1e94037893113420edc4a4837517725f0c795873d048e1b023c5c2130dc20ccca4a427d8a422ef413e8523179509f613e8bc3292e2eea297cf27308909f613e8517179509f62978bbd04fa13145e4427d977614bc5de84ad17821e2c5df8655152209f23c5c52f09722ef2297c78b0a5e2b323c5c2a3179218145dd870d86664f9a297cbbb02a3084403487ab06665db4a00406f8a5e2ef43c58bcb00de2f241518663159a2f043868b3102a201a4108921d0fe222c4b1d850f17851c360378bc90cca2ecc3318bc105462b342978bbd0c9e1e4440a8bc70a322f0cc22870d11422edc41d8923046a534240ac06f179219945d9866317820a8c566878b179614bc5de864f0f221ea49ac9525119e232c489923f112e248c98b823508262eeca68939a80df1e2c5e5852f177a193cab0890511a6205456689e7166201bcb148bc30a325d9c5e349e7902a2b343c58bcb0c9e14bc5de9561120a1fd4034821113ce487406b8bdc902b1e2c5e5852f177a1814327800316622eec109833307f11e2e3c58523178d125e06c921d092e1fba00cc0192ec91e2e2c381510c1b14ac598452f8f1618342978bc68c1b20543064a9181b20844548478b8f162f243068b3102a212b45e0864f0972131c5df8acd042203645dd8a9186665b6447fcc1b10ca1fd444f95e101f91e2e59884c502a118365e5853117962cc42968151978e23fc3c58bc90c1a0544566478b978e23fc5e582a30cc6149c3c548ff97b62f1a13ec4c7159901be5e0866f1766035c598827d178e01bc3f2c7e5303109f63378bb30cc62f243278791095a14645de8bc32ac2181441a88ff046a244c4c1831f25f22edc13e8bba80df2cc45e0866f1766035c3318bc90c9e1e4410c95d9177a14745e19647130e233c46588d10bfe22c491f91bf124603fc11a8047005e01bca6887d7176e21dc1fb930e902b14a45ed8b308fcb46fc46896468f172b345e08bbd00d254943d487a317962f3436495668c1b0a8c5e4821502d21eb42c3878b0c9e1e44b1688d112021a042fe8bdb17962eec3ed92d306ea0c7c1969333176a254cb598a911799054610a87ad0c9e268c4cf97672a42232c46888d7247e225c8df89010d02171c0a88bb30cde2f04a92939d2ad64fdc032847f011a) (ReplayFast.packedGroup 6 0x4a143998369098a02ac51881c30532294c0a381fb170e507421b803f0a1e14947388317046a1edc3b0873301f204a4aa682419896314c62b8ad7189a0e8c2be80d9032a51ca094cc39192e3dec64d40738b5a34e2038c59500ba0a8c25f8309098a1abc1b496110966143c29286d709e646dc1208a2500e6073c0e4958306ea07dc522807122be04a4570407380ba0a8c26284bf0a1e1abc36b8525048228941b483370b2a0c2427b9611096628c4a1680732dee101403883470d1600a2120c05d096612fc2ca84f3236e0ed436b852505460c2427b83692c2224bca16807300e20d1c120407180ba12cc25f859509e646dc1da86d3054600944dd86d72c221edc78985830eba2694bfd824700e10da614f805c81f332546528ae1194e03e45a74309804a005400e947f141105fe05380eba8fe0b12053d43f039d01762ca87b7014e12d4253817f039e07240fa81f70336067c0cc80eb09ee559c9428761239e4ea425182a5251201741f293de81d7148c2ca817f0392067c0fb81f5014e12d425387b701d624bc45c91670a1e53942c540eb8a1e16540bf81c9033e07dc0fa81cf07260dd49db9583014e12d401284a7095a1edc2928a2501d616c42d485b90cce1cc4557924b13161abc36e86fb06120c54a7082630c7a128c1f4833707a20da46c68db70e5a113a1e8cac9163e2c64586850086d3085ca4a83b11736385c430880712090cde6d28b131bd65bec6f943098b2a05fc0e481f5014e12b425a92ed094622e4a7240eb8b2a05fc0e481f5039e4edc05384b5094e12b407591b3054a06963f3876a82ff029c0d280730b2a05fc0e581f526ae1edc05384ad0c625e542538a070946143c1b487e7096a0a920bfc0a7096a05fc05384ad061212d40e184a728fe1d7451885950f6e160c19b850f0a4a13cc8db94cd11725f4491b81670626447219bc5051f710c2605381a5095a12d43db87692ace4a143b0839100e62f84399923d299a128491b95f70553133415241a5894e12b425a87b709ee00fcab392850ec2143c4c080cd14621e3c0e9923d2775029e0538431034a123c8fd41a5814e0cdc1c887b707a21d843c792852ace0c242ca81c92b0655dc1f1857f0862134408a806b0632000c0c28375034a313c9888c83169a31d464f8c6329be0aa40a68906834b10c4268811500d60c64001818d06ea13c42868523228e06922bfc0a708620f8c14e84d087c70f44ab380a70f6e0cdc1c88595039207d43b0873101d6130401282a5053613340828aaf07c627322a5cc4f15ae316c626974b18a51336121829a87a313dc05343378862073ca07876886130e4c8cd86d523ba073a053c521014d09065b084748253085c1d8886110ba244c42781292df62262094cd9d1c3a31749cb8d7881d71654ab48900814f029c07587b70b2a072c9ab812909a2073c31883690332031ca50412989a216540e580b1039e031c4e6810584820a92075c959014f029c12880eb0982000c0538393072216540828719068e044c0e4819915025404a9e8aca820b03ac05387b70ec21e3c3c040eb814e16543db802509a203ac38c871f0e261d844c0878f061212440e193dd04a257a44b740eb89a2149401280a7072616543db8347075603ac942876113020c2424881c3018e0304082899d02510c262a5923d039103ae26880a70b2a1d740758309039212440cd819f2b010c263c884d10a4a0e4c1a383ab004a16543db81c3018e030414c8105093e52a4a0d40eb89a214940538393068e0eac3ae802507221edc2c1853d0dee0c2c27991250612124431f80c7018248dc5ca80eb28590c262ca88b90916277c0e44129866e0c72082c23f0611029e2ca80a7020a0724540812909823252094c595020a07240cf819b03ee07d43db84d1092222e4238958112ea16c42dc8635269a143ca7286fa820b029c1c9859503860414089802509a2149406380c116e22d944ce8996820b044c094875d035a029c039810503860a64268848b004a1b0c36982a504c226a4121828b0c7e44920eec3d1054904a60d680a700e604143db8a1b0f6e1d8439787330e464a14ab38073038602ac053839307220dd42ca850f1bee507427c83370f3613642c08129063203542668da71a4e36bc6c58d5d1b5a19540ee44cd899a504498287ab1c11133657e8af5162a55bc58043d185220982082c5230f6e161c3a18f43250a1d842668733247a11d485e8573118621c41e890b4814f0e4c1c885950f6e1af405381c900e60414aea82998b2a043c3c982738a4a5bda082c5f9252615fc5c381410b6617c42fa85ed03f6041404b8299080a294c16082610a0600ec55a40a78a462a0435e8375014e130413940a78386067c0cd81f703e61af41c983910f6e134424884712b0216c42dc86352f5655dc28780a70df600a412983148d7b0e4c3db893f09a2149435e81f503ee066c0cf81c3092222e4ac08975269a53945b046bd927e134429283930b2a1edc0e4848b018e03044c28073004a1edc35e86c78ec2286c398872f13b11af6012934d0d8e1af447a499787561bbcad9957b14a526160128b61075626741028025054a52a414694ed0f124b34789493f8726165400184c10a4628945408113039124067b581c891eb26a4152479b8b2a507427c9399020a1e6a45ec76b251219bc70892ec9173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161476c84891961161631583c106123bb42e480510bc608a4005874d1dbe191ca2388ed26923b02280c8fd222512360e4806e8613097418483e589ee01b2184d43d03ee0c24bae878f07521e1c3b0839b10a23b2209fc171027d0eb61e0808d2a210c26449806c85eb2a645ba8ba0855710c40364279958e2b3c560423d861212345db423780ea01e401541ff8b9e1f5c904406d90a607fc12d806d1cc107fe762823703fe000c2c2808110aa3b347378169006e19cc02883751dea1214bf0840f1da63a64a2f83e51df608f476082f5059a0aaca6d84b309523f3211ec3a9075651d20ffcecd0a021f8411b803700a208d413085e307520eac1d6891b1dea08f477d91ef0e0628dc46a840d081e3b4c08a942b2872462c1768e990a0609e48fc8edf03fe3afa11ececd059208dc01b80511236172c42a83ab05ca3a6476082f50da228dc4208ed3081e566411e4841a8560aae27d85031dbe0aac34d88412c2d23562e593788fc314041d58b6123de21541d486c9072d01b611b850100a2011c766803300c2215411a83ab1dda105449080f30006235403686fd0fc221d4130834705ce3a6452e8efa92433b342808eed1cde0144019867317be246e2428ef491e710fca1c45858a02161402848e3822a098246ac0470066172c2f1841511a9215611b8ec9015607bc0fb81c7084a3a62429c5011dd921461d482f119b5140611b825f04fa097476680511d323984a2f8ec5008e05c477a85cf090a23641f2840d08223bec2808ed2905f5194a1346718ce204e45fd43db89a60f6c26a47cd8ba2527232ec3bd009210444794629882a0a022eec481105d0d560b7816b2491023e2e6869300621f3452e93550e921d14435808f10d90a0601c87cc81b75f6404984d2811f240c1018209107a29b40c58a5b0d26047c1168039077a036c1aa862d103a011448d85dd12890116022808f0f81036e37183a5029a047c1168039077a214c42a88511092244c0f388e32506588c06d85dd0cea18a4140865c8eb7062c3ad92fd1242249cbce804503cd0e7ea9a88750fc221ac40f84150bc6011ca5a94ad073e502c79d806c97bf1054bf04bdb97b606ec0db903a97b740740dc9150979b2f340dd81b920352f369f4914e97971fa48a6491baf8a246cb114bc989221294a814bbf841a5242516c74f0b9a28b2137cbbf0b4209ba5e3c11f23092f160e78f6300dd1f363e683c48e73104c0248738977b17243a88bbc978705a42c38532977f173435c929f125919262e686490d712ef635c929f12552eee65d861b188d2ee610a8dfc8a5f14bcb1d4bb78b5211ba5dacbbf1d6d0b7e75382de97670cf45378e1e973726943b34b95a1d611ec87c4b6d8d0e135a5b2c11328f126de00182a3279526464c889b69663173cc1645b38b9637820d2c0ef03490636210818c89db16cc2764b1f8cf24bfa40cc7b713010f4601e83d084fb097c13e470b8f2220622dfc5bf0b0e1c2a581c3c116052c5610d8587167a000ca3d4b0d8a563da2580d2291b252ace2e98ab28c97173c3254afda3e2073a276c5ab09d91e563ca9518936f1bbc4db4a5197ba4f1a4e8c0b1043a274230fc61f14a11e863d387a11c152b1e104820b041a2b1a57bc6fb05492bd65b69007201e06dc82f4af1807a10e404144ff843a282208ec11d290e13fa47ec8fd224d2b3656687a90f5636aa566ce050f6236ba564c219264601c255acab50f5e1e947144ab59b761e846df4a91868a5bda540caf7261e2bc253cd3b5148b505cc0c4a35990a30ec2248caa940f044c4c549fd808e00cc2e79535082a178c43597e12b5e2364a37881f0cee084478894ac93cf1044a6589dfa90224724e7c48f019a3ccc29297d893472c7c5648b05292e2c624d0d64d21f1157e3648f7e81a701bc2af8a7901a5267e0fa9130932f073c03747e7a5da4a24ba787e6931b266407145f78bee309a4c5c09d24f12616b4392990c4905860b0831492eb1ee478c493790d621d4436881f0fc224da0ffc1ff10d525be789930a927f10f42684901a36e01746ea48b98b86091c6b94899823e20be0dd879b8072050c417920a86d3173c1b4472380062d3237dc28b04c1142e28585828dab3e4483d46bd841208345a54615874a0e84630400f98ba31640078c548be3397404f45ad846a55fa2bfc023002609ac535450d81523c4c18d45018bda113e2e99466884b06dc03743e585b628d21f1c4270bf10f46029842501050da624091d2866f109cbea431d95ae2b0c1918ad8827f06e409f4319837201ba184c48d23e102960528f1c85d707149d992368533122c0674241a55a135a0bfd7cd12ad03e608a84d6817b26947ac407181fa60642df405d8a46149405e87b700e21d8402e82a3004a185412887692336096c2ca84bf2c221cbc0bf873306ea4a141b484c509660d1c18e953d028e560cac280ab048255346508c3915be4d7c64140bd8b2a017415184bf2c2201c43b4919b0f6e1d84397817f06d212cc9428375098a03e4ac18319017a01842928b610a1e04a6554898d018502f62ca805d054612fcb0880710ed2466c3db87610e5e05fc94280f906d212cc1ba84c50d1604a4ac1831924ea02f4130823505d504a62fc92ac817b0c64aa6850f017903e62ca805d054612fcb0880710ed2466c3db87610e5e05fc18484b30f1e) (ReplayFast.packedGroup 6 0x38643a68ee8974f02bc60e8645183124d624491b31061078e2bc857b197a12244b0850f294615e42bb8e1b1b06121c2898e470a2a2e9c79e81e310f721ec454978b1dc1078e19581db03c61dc42bd87c7126a4f8ca1493a29a1b3bf477b847f0afa52ac44888c32f123ba23e3c57d0af6586a281c08d0afa15e423e97831a1905062818499080a37240968595028111de243978887e70fcc2188ece87e73444213840d1dfa00dc1f987c71e810fce01b848508ee21ac438887711860fccbc48f3c9a23109c01b840d087a10fc79f8f611cf211dc90883f49a1f045472d4d0d8af215dc23e97868b3b17441e2859d243d1f1e20787c69a0f48441f94cfd881e0fca67ac48b135533be01b84778b9e529a1fac57d0af6012420883f488a311dc22840a581420292674c03b13153396189830b255905ce034891b264e05ca671c57b1b6a15dc2878db899bf0a8c6474cc58c76292a64dd5c518b5320600182a316d637f45104c79abba437263acac12559312e10b97469893000c012807900ea1e62621c003004a12840298798984f0504202417780d2084446788d1100e46fc0bb81e1123519460a094c28aeb08540a786e10f4e58b44069329119e232c0248913112e053c3708215101a4d8c3d393d72a1e15d499486910c0200c432895ee966b52c4024954694eb165459a4a67a6ae17ec5cd49f5804a0a944d4953693e30a4c15247fd8be636542e189a90c7d1fa657a806e849b1edc3b3413f89ee14941ef84c1004a1edc09f84bf0972129c3b48761155e0a9412189ed14ce006c9d4824c8bb740140dc90fc827f12fc3db84b907be1304012813f0c2e2aba09fc3df0c4a17bc3db96872f9e5eac260802500ba04fcaab8a75007e5282125c4cd054904fe09f825d00ba574c0b8ca8700dd04fe33683df0f6e1d849428731137a19b425c83df094e123c24487690f6e1d84942956709820094557824b03d626040fd81650b0217bc12f85db0e620bcc164805d0b0e11cc3a1833507c20c5c286964f04f604fc037817113ea08e687881b920a105c64fa89f1150e08e441288f702e21734b914171a0b243bc7cc90fd02e21fa209fd003184e463c7ec913320de06e409f857311821ff2613d05721da26b487d49f593e23fec7fe8fff13ea4012125c73107be130401289bd02ca56142fd83e104963bc40544c2591da4754ac9908e93e342247f790852116420484185cd13e119b63db87610e6a1da402e839486a7062c1a944cd8cda1332608c2a5066a53b226ecc911696323c26e8c60981f01bc106820b15b900861a08020981b34ac6938d331a225ce46964bb3a0aa00e486c405180a22eca5ffc0512c7d142e028850a8abf01442af45f180a217c25fdc0511e390bae02882ea814b0144052409f80a2027a5f9c0511df122f602888bc96d301445b4444d80a2113253ac05114e914f6028853c8db7014436d499380a2264a500c0511401028e02880a294b3014452c4bf180a250da2c5c0510b152fbe0288e7097db01447244bdf80a24fc25dbc05126992ec60288f7e9743014491e4abf80a22afa5c3c05124cd2dd6028924a96e701447714b6780a2473a093c051024d2ce602892368c6b014431a4a9b80a22a6a59ac051170d2c360288fba95e701447a14acf80a23a42563c0511619034602880d09583014459c4abd80a238c254cc0511cf929fe0288e1e94b701445d8492580a2249224fc051093d040e02881028b0301442c0414180a205024f2c05113c91c5602887148d4f01443534a5380a2294a525c0511495291e0288a46948701445214a3d80a228f2513c051144d288e0288a228d3f014434f469d80a21a724d3c051134d28760289388942f01448e8491f80a2247a455c05111551e4e02887928f1b01443c6478580a21e122c1c0510b0508160288204939f01441518025242e1e348924945809223624a0cb5b0c0a2d62493d42d26112486ab4885a9237084499648ff84264d7242ac2170caa036447f8956839b535417d81cd10a701bc8178a1c90a31e2474e4363abb218141b14841ab424fb447d47e1841608345bf800316091e0602887808faf2d9c1908b728f071e0cbdb47c582aa454a3ccc051043a2af2332d79d12750eae00a82b91a95070624c81c087535f645b684a284df0b74242874f04dd01ae028806a861302c43778a1685af0cb464141ef827207ba0ecc1d9189d0b2e255894085570b2c16b9044847b01d40c141fd84224ae49d541f780ea01e453f41ef865a41720e9c665254d01b65ca916e80a308f4155806d03fa0ea43cc81ef03ee01440018183007a13dc28a830905e20eac03a8a93091e074c4e7430980da13dc3eb823d06120ea41d5839719b63c947528f0f13823c8a1d5c06d09ee520a028c3ab055601b411e830900a208d4130810d2316123c90243ab8fae07bc0fb83ab03921f8459a87c51d011f8611e8ec48faf08f4184942500d90f96046862b270508f61f2823c8f1f2c3c1a08af28f0f323c1518adc8b0b4dccab8423d8b0a0aac0368ef506123bb402885e31df608a477384f128b23b7c0058ed9013a08f22c2ce811df60c2477685c900a2178c18f806d04521e3c3c38ef50ec23b9c243874d0b0a1f5c2448ed9078218ac0058edf288e3b04349920e8faf0aac6df8df50c0a38acbb885231c4916163a6848700da)) (q (ReplayFast.packedGroup 6 0x24045858ddd170a195406c814f0dc20e8c0ca872d0b2d05fe357855502fe32341a58c17222505fe5968bad1bbe393c702806902fd15569698554817b0a9431886a10466302426680bc81d74d5c02e86a1046603ac9ad83712b4e005415297fb051609b42e1972f058656cc12e8c2b2596135a075d3570d425fec075809b2b4e09c400a828b058e5404171831a81d718c49ab86a10ef603aa3bed2d315f24b64670477b8d423044a5e477980060a923b8c65f05491d8e13d801f13511d6e14796a48de349dcbfd8c0918910d561b88be0800b00141aa439f800a0e7a047c005011d1b1e002875a8d3700145c54685800a1d8a2e8c00523b5165e00292488afb0014be2411b800a046a2bdc0052825079e00281e68af300143e94577800a1df22b7c00511c1156600288dc892b1d7c3ae858281fb036424a956b01fa11041f480ab2292252c70a4555a28e16fc3578c8d191e32441b1958f19061444644450382a23232271c39305e112de3d986c688a3011c2f1893688571cd4aa9441f82b21e621fdc4a104090fd614f897487e723a460f417595860cac0a687a9042a2b741f98aef07ea107c40383fb02ea01bc0dd95ba883f2b74430975e87f72124489880f15ae0e4c42043f586561ea410a95bd25220dd446788491226203c4208ad687e71b8c19584b715ae0fcc57385592b7a4a441ba88cf1092244c42043f3865658f4037819f07ea1544ac683f309b22b94756929087eb1cfc56d837b2b750fceb1e806f033e1544ac684d915ca3d249f987512b5a22da1b3cae90607000c5ab4223993a088c2b38ca284473f5411142eb8052444a0f1cb390735076e1a0833d1529010e0e182ea800f328c577806916b900160038005085a010c092c5d30bda1c5ca2a4005800a3b52003c0051daa04942aa80071dde3b841b38e9a824b04940038061100a0982092c555008604947ae8eb303b613cc7a841db800e00ccbc288a910e252347b04125800e076c77083670249001e73180050aaa3b5400383031d3600e476d81e31ded09a604c826887a702640664367a4f624aa134c10f004a0504215803b04d10c0e04e8cf484d3266cb80852518865f6212cc41f1675050621580532ded049602185790af624ac435881f1146138c09281191d420d9c1798303028100160028ee103b713cc0214099812e02645fd400587e600147674141a95a3a7a002c00510d621dc451978503b500162bc857b02825e1427180051d6a52347584141914a21e40a081db99fa1f1c0ed85d104a63c120edc3f51cbd0506452887907ea398c01c8269114a21e477787c704b23c1ca46869a800f11442aa80370af215dc3788483000e076c0dc856d117e230c45188712f0a24b41e9840d0a063d040a08f5283b7076c281855500861abc7548499084e5f543b88e9f1d6a397c4fe8eb30a1e5e3a003c4510aaa120c2b780071d663ad4496868510d5001e2288555090615f42bc857b0aee06e42b688bf118e230c43b87ed10e253dc2cb83fb000e4d123b8c43f03b6140c24c850f29b51bc6758855508a2010c2798f4d2f0a22a4438892d1ebd1a6e1fa87c71cee0964781468590ee0fd43e38e5f0ba3096474f456f8aaa172c2288037081e341c1ea450388a2140c74d41db8af215dc663856f08a2076c15185d10ade15f42bb84a9196915be34285770ade32aa342c6850afa15dc2558cb48d0b15541e686850d36135422d84908d3715f42bb84a519691a160ed84510ba315dc28dd3c31955076e0ed8555079a12442bc868503b615dc22d84a91c8a12946fd84730ba2010c357877b0ef21dc428996771c8d0796316826683b71a1402186af0ef215e40ed81e50ee215ec2bb81cf2b060dd42b78e1b1c2a067c5bd8bff17322c7467183b710ca1fd448d8def0a36388c95e949a8d0b15e42bb857d1c5e372402186af0ef2076c0e78b7b06ea2e7c6e185131c6a0ccca4d45d18af215ec2bb8dc91c2a116c71c456f8aaa114424284831ebd140e77485031db515561f98ece88ef067c41841258d360494a3844519cfe010c228886b11465e142798e8e88a30fcc74380391d26523474a43f389ee010a134c40f1a0e384a021c0431d060fcc44984f108a23b8477b8ee91dfa1a441f985790af609a47778edb28c6258476a44519cc6043c1f984f11dfa15e42bb8ee11dee3ba4bc5874d04d2229c76d88c112e606b42b743f39d9e11440198efd07e63ba2228c45100863bf423b8e871e623cbc736826919d23ca2134c47b04d111de23b85551cee3ac47af84510072078c6748f468aab3a6c77e803907e70fcc77b447780863a0a228c4510226010c68744518086114423b43f38ba20fca228c03308a111de0898e8688a3044c77e85d100863a5474983f38902215cbc441e388a2222cb0c404380863bf477b80370b9a1214905887111861a12021cecf09e2343477b8efd00863d14bc588a7118211dc7a340439d9e3bdc1f98efd0af615dc244896110f6078c49a804316323852021d7d90aaa010cbc588a711821a1623b8ee8808714542898f370f8e3c0411780431ea217542f786f10e6e18943428550808715f42bd85e128520fec7398043164b045457849358a1e20642448ef71dfa15f42bd89351c1a2c662438ee8926b12244b080ab0af6155425984b5126a2e9c58c8b270c8a2c925d3c57b174e) (q (ReplayFast.packedGroup 6 0x17e415192ad028210a628f94da883f014c54843ff8d0e160a1e9c7911e660304bec43a386ea073a026c04d09450dc61788b2118a10d5e2c1873716cd05d65768ad902ea2ba21a7c48128ed0c4627b9192858729543f1944c85832a84a689136852b08ec9e08cda8217462c01d96f72436042c3c9427d80760f4a0b8d2952c8d051e04d93ae81e318dc934876a817b044c00182e30d920d1c05e81170212264a05ec0a100060b8c364829d09ee0a8c18f86af02fe540439a93c100de0934a4c80bd097a2a8c81a94ef0cfa56ac49940bd85c6000c1a380a1236224bc4f184b10932452429940a99f4214ca050c0a1017a1a8417295f50ebe1d741ba8233022a05fc08981170212540422b820514020e4418884f3092a479c07884bd0862459c02080a881e3059400182a312fa127c07897350a6503c60a3834900060a8c07984b5098211a427b892f015200b43568c4f0ce22e32075c8bd09a1028605e86a105ca57d43af80f101420054a80845701d609f414a8495061e03f4292852909aa01e495640fda5120b2a075c2e5014e1a8407880a1002603f427b8491017a57d411982c104b613cc8f380eb228e05c2160c0f1014203f427b804085531654113424195820102078c2a905ca029ca7d8241017a1a84afa875f0eba0b0c49884950df20c4418780f125120a94a7584b30a6503c616092ad099210fc8c582050f260a7c07842c38d0e0a94a59866f058353ac26842a9814e0b941ca94fb017a1a84afa875f060a2fc434394e109a652a42ca82048483029c17294fb072a1b4c12042958f221a1c4f892f884fb2fc452386872951090605e86a105ca57d43af875d0466149429497d916da135c24a8ecb17e218fc187849d18e9074613e8a26817b1a8417282c32866568c05e917f01f902f627b86c90d420b9416180152866008c1c881d12bea1abc55282410142303c05e8ed7190a31949f58cae84830b0c0bfc1170212049a05ec2330d421b4c4d9849505ca50cc1ab82c309ee03f4afa875f0eba0dd405380bd23c62af42ca8227158e14a456085f3048102f6364849d125e18fc892891f1f9a149429084b328720d1c0ee40a18da61d7c3ae86a104660aa4050893113521dc2050c2330d421d743af80fd09ee124415480bd052a0b94afa84f302fe479c160865f12fa347426a802301422fec2ca950114020982160c2e5014e0e5407e84f709221d7c15482330eba3b2c23184950df20c1c35082e52bea13cc8f380bd2a0605fc14a82b914d600ac15284bf255a14cc0be879285530a5427b80fd09221a8417295f50ebe1d741ba823328660b0c1a783570046347424a87150582117424e84a905524492160c4910046347400e8a9908e216c472c8ac70a1e0d1ca1c8b612baa3f0214ac0fd09ee124435082e52bea1d7c3ae84a5052a50cc161834f06ae008c68e84710e2a16c42888e58852b13dc07e843f087a124435082e52bea1d7c3ae84f302fe479c14a82c50046347429e8260852b03f427b86a105ca57d427991e7092205fc29484b9087e10f43af80a7044e09845f88a0101423472149cb3f166e0cbc59940fd81fa1a8417280a72aae0b0c0ca8357054a1d7c3ae8a41046644944d782990c7d065607e875f0466065424a86e50cc244920cac0a701fa555c11986a105ca0b0c0678357091606520bfc75f0eba08cc2f9830f0c6a449207ec6a105ca029caab82c481d71d7c3ae8931138a46ea05ec9b308ba3b2a053c6a1017a0e4c1c882c501d6029c245947e814f02f41c880eb24d21a841c982c5002a007401182c1240e5824afa875f0eba08cc05384ff03da347424a853d061e0a6c15280fd141e4ab425d943881fb02f41c886a10726029c0f69609058a008c0758d1d24d20b0424a830f05360a9437c8015003a08cc27f86c900ba12bc29940eb817a1a841c98391058a0b0400e80230ebe1d7407e83070a7a2da4075817f0da627d20bfc6a1046645b2075c29501d652a207ec6a1017a0e4c1c882c1058a057400e802301fa51fc59c817f092a0c6c14994a9095203c20bfc0bd07221a841c982c500460b040ae80fd167205fc11981958da63c4a0bfc28d04e103f605e86a107260e4416280150582057400e80230ebe1d74364823309fe05fc24885d701fa252c1878f13287209c414f8a2704c105fe05e83910d420e4c05381ed058a005400e823309fe0b040ae80230d92017436980fd0f221be478986f704e20a7c0bf862508523c6a0bfc02304e2548c37d40fd8d4208cc24a831b0cbe27c205ec6d3017903ae33180f0817b073c05e87b506e203acb97943281d702f43da837118125fec350823326ae2e6c3c680ab0d9201744de8b75058a0874a2d831f053e51fc16584bb222653bc80f9127154623f40758fe7147d03ae9698c9129322bfc89340bd839e03ac152848b017a0a2c14693570c620d5406380c10d4208cc07e826d1746170c364805d0d4205fc26a876b07fe14ca0bfc2330c3e109c61540fdaff64d5c31880eb091602f41aa879d054a0a34063847301561b2402e86a104661abcb9782c50582481c5ba801d083e56cc103831f02fe129428880fd0b224b4c46891bf032a563c6e093f7160d06566e393f7161d03f6364805d15461b2402e86af032a2c04a4a88650eee1b843fa889f1c5a2c8c07e8e3c832b01746e18dcd1b22) (ReplayFast.packedGroup 6 0x43a409086910c560234a5588911152139427d92ed210a11561149382847313c487884f1047225848734239884213dc278861f06c243cc7fe808d0c562f948cc90f704721d340c6849308aa225444891d70fda230c47680b30ae603cc2c384d70ce6191a0c6c421031a5f6230fc61f08f6121c4b08ffa8c3f3ffc23f85c392c243a22cbc42107a214542a44557843e28222aac06b04c11526a2185a7289d0d8621085d50bda0d84a2a80110a26507a17ac5630aad075e6b381d7258a0bd229fcf13062d14f67958a4a8a77555c8f28a6a8a3b035c07f92b3269d13b6bcf92088017002c7f98115091e10d413e400b89e213dc860825304be430c0058489217642f485f9079217208a45cb400ba182430c2e69047006a02ac21a811504a6097ca8485a90b5642eca5790bd150e42fc83c90b30e9a01bc11485e32a2e002c1648ec7217257d44b080a5237a11bc9728831180e594c53744c989e2501204ec09d091e00fc473449b8a765182086c10d04f9125e28e8bfc889f1a2c2274469806e00cc7b244638d260b549aa44579f0e56247ba442d885a113a20fccb916a20ccc64343f9842e08445a543f5abee010a190c321168d0eae0208a0886e3301c7d0401f86e21b243d9831f00ba466c50d92850bfa0eac15183f5003e258cb458b6b0cae32021fac3710d920c7c25b43ab804a12da1b8c94d228d0d9e0a7821100d2125a17cccab0ace32c215dc2630505095e63b92d68327122425140c9998a276204cc2571919015e151864f0bfa25f412e80570132130417c80c916420dd415180f3025237f41b38c8d065a0fe2064c0570546097404c84c105f225f42fe80c903260bc462d41938c9e37f41788c588193015c04c84c105f2193c2fe82a306ea03240948dfd16c63232094cccf25ae323a064c3750546015c04c84c105f20a74b66864f0bfa03246fe8cf119c24b0cb4683ab17a5032668492d719e5015e12e82a312fa193c2fe8003096a19bc2558193165e04a459083750192388402b8d008253000c597864f0bfa0a8c094968d1a8a37f46a341298c9e17f4094837506e1064e1518667022612d424d81090006064c4b18b3d057624bcb6a84f113b24becac18a7305920fd410a86aa87eb26dc87d90f520ae43b44d6900285f3095400182bb167a0974151897d0226042408b9567083e1e441fa958305f2081220fc2a307565f3a1fad58306350eae255825504ba0a8c4be811302120a7430e931b2b065d7454b82f98d1229ca15dc00304ba0a8c4be82f1164201ea0c9c2f908e6064c05897d90cce0974151897d04aa1d941d582f105762c8469942bb8c9e1e442fe800325ae4b4c6408cdb2afe0c5c15d89d90a650eae1518cce85f311cc0c997d90cde0a8c4be81130c9e17f46fe8c8d05f21d940e7901083275f64337864f0bfa0dd40c98dfd191a0be62fe825796c631020c9c3752fb2126c33382a312fa044c66f92d71562559c4978e5127ca5b5499a89d909da3912094c00305462cbc0648db927ca19ec71040c99bfa4b5c6dd4099853a0a8cb6685232fb1015e6fe8b631b7100ae06380c10055007629382a300ae007404b809901920a7c34587b90d0e04a43c482f903260fd412b973d068229c212bc2a300ae007404b80cf053e02ac12b83ab09662a3429f43fb8d16589217cc3f5054600943dc80570d16007404b868707f602ac14f852706ea0be41d5c4670756320a1fdcbb71436176412889ec85f302ac02b801d0d160a7c15180cf0f72026404b852701921a1c094837505f212cc54680b687eb1a2c151801d0132015c04b962487574b5c3d28c41260e2ba217cc2a32c4a095e6d28b1319f24b5c9838def0f4a01746fa41938d161ee436481930d8a09443104129926229fc6ca8260819300741518a30812f00fc218898b019a148c04b83a8813310fc13e401d803a032404c401d8e320072064c12904ae0322094c52b04b6123c14f8057095212fc25d868b003a1a1c17c86210f720184364848b05460094055918b02164ebcbfd89390e1e1b44366851312ee2fb466d812916e228845bb913d16be35b49868b0885f30a7c3b6871481330324956401d80ae123c25f84bb0d161a1c00e809904a2032204cc5d90f720a8c012862113da4ab41a0833d063e17643dc82a3004a1c4c78f83970d4e336c1e582d323d50076247868b0952122c25d85d9053e1a1c3dc82a304b61c8437786eb0132249c0a38a2b174a441c0ce801d05f22a54bf34269a3822c42064c68b0d0e1a3402b848f091612fc25d82a3004a094c06486c90da21b34387852b04d2091c78f8cdb072e0f2c1758339989e0b5e16b8b4c84d30bacb128b7081930a8c60383f50022006c00e80c925e22ec2015c3ab0055078e3f28c8d03b71eac62540b58dae036a02bc057054628c429380570a46144c97682a316da09a43dc92ad28fe02d40ed92ad0e320c7c17782d31f8902d602b82a3019e0a7c19e8345038a070c05a83fb14a5015e295851303c6115c38987190e3e123c254848b097e12ec5be805700b60074151841f063e17e43dc83e90156269cb69840309f2297c5d88acf27fa1ccc3418549184e0aa414f8b3919b6379c86791eb13f21f7c3be87491a3d078e22b8719091e12a424584bb16fa015c02d801d0f720ce428989a72da62ec4399868303c645a222bc4bb0952)))) (q (q (ReplayFast.packedGroup 6 0x69c01e825b022a094ca2494392316013423784f1039e002c59082f1280a0b140b0806f063a317c62880af0ad24062058c0830876510c2eb915722aa1da48a7874d000a41248a7901b039e2f3460940838106097c8664083891212a425381a7009a12ac01e8083091e2744865803d016213dc278852b0ed23ec42fb872b0c0a308a0d3c66f0cc604541524193a09242cc16690a0809b014c026418d89aa135c22f84a281db03b40c9413d805e171c1f24127a81a24aa091c0af00dd045e58a85b517e900662d4801882231b7c39286b10f3e1564acb41038912004a075d24504425e5492381c681cb00e4ae640d196c20d1c064d009248e11d202bc5b10b52515200bc0572876015c01280170d1610cc44980c9039e0e5c0ce853d039219bc11084d48193015c00b87170e3e1a2c219839d04762c8406486370a95032612a80250e3e0a3c525853d019218ec13b86a9306e14ac28982a90be1015e00980171126130438b871f01662cac590812a802f1c5c38f868b0866175417882ed0466005c1ad82b71496015c47a40cd9046247a00bc71f0e2e0bb4178871b0e221a2c009848911260f842788017019a2da40d38a58819b095438f871705da08cc38d8d61148605fca8e86370595005e219868b04aa004c02b875b01fa547200ad58324e9004e34580150a46005430b843309ae015cbec85d507ce005c0098011019a1024072871b0e220d5a066c513002902ce70081ce802b097421985d507ce005400994552f565f3cb4385ed019a02cc26b984b08de034427482b309ee0bb4a0282c681a3000c29940b3816612d4219825d0baa51540848117053a03342f597cf2f56224c2fe850f07ce149427b82f106ea0bb40088a9b137a0abc0f98831185a20640378acb150e01bc35e8a4d01d2034466a8b59198214bc65b40d196c60342074d61d188903466488c872c520d42066c4f704ba10cc2ea94550bda5a1cbd583e70026224c066866d0866175412e889309ee02cc14e8109082e2bf4590823b1862326c62d8c4d260601ba066c4d73096000c237908d019a0e745909498819b1da42648394816750ec2ea843307ce004c26b84d128aa17b42f596872f5603c43b5846f0b26488204bc46f0a8a1cec81840918e3a1efa002c431022609f400240458b060d6c51e403f85e20bbc0938305058d00167ad800509e202749704005800213dc278800523e216a42e28437245a00fc0898bd100633e4c0189052807f3d6c02297fb007e00040898097157e0334110821d07a6595a022d1f10b5248b400084f709e23d6c02285ab086e00fc07480d10122044c5e8839701660d6caa68a6481a303a4916838d2ad21d04059c1fb02260ea4089850f0a4a164c5f780b30b061a1c07582a481670c4c18582608123315c628855d18bd01168f885a9007e559c3b491b700ba03a491681fb012100c601890f121fa43e487490972126437c1e181210d22178404a822b140500167ad80b303f647c42d484f109ee000402280052ace46dc02e922d0123128cbec4045886e0004ae440059f2e10dc87f84f1016643d41e197fb035a47c42d485c509ee000406882c9071a55a482b90fb1de6440c871909b024200c4a8b869123ee1784024822b0e961d1c41787f90fb2569427e8045103a0244317800481a35fec27890fb072e501453240b3a3e2171427884f7007e02cc06880e9961a071455f40d1827a43d2059c03f01a2033a000c42109ee0004059803f23e2169c2e295f7024603a4081813c81a30444068413da206433c82b90fb17263e5a091c00109e243d2059c4f1000243d40918001084213dc05992ed0a92466480190571f2e440c84486910452011c0d8812107860234a899484816713dc000812306c213ec0c691991802400c87f90571f2e440c0dc81210d22139445688a5114e200c3f691cd111e2304530813d02de02cc0d8c96121d902ce046847d0a6e3a2c05984530ae215b42cd80690d666024303418d8842048c0009443007a014c2cb85af0aae400c18c9056824743ec000c001020704542cb4001884213dc278820f007e47c42d395f70472000482c90fd12c20634877849308f614dca868891118603a48e490d0800313c41078239078610848f885a72bee171401f83610d22040c87c90531dca3e4c2e1818d024200c4315849301d2044c86595a705ba1d3c41590972a2e1924484890d045602540d886770cea01143e0881d1002116400085df0009040e4b08421041e47c42d395f7007e03a4278820f047210848f885c507d2063424981231f1e413c5c990c881d3577c4928103080e033406780e9167108e621091f10b8a00fc27b90f721e21d344b0818d21ce124c23d81132b4e42546f491d711da4782091c47b0245083e11c861f084246641b084f712c206342498573041e09d482c812103720b0c877427587d21734091874d0d2217341e18f8f209e43ac50a8121037242e4a8b82c923da09d427d85150a2613941a391a7115a0bcc84087d5295909d62e692ed210208a42f1804709c220942d287cb296a189c849808504f609d2270c1b90e9a23dc3ff88c30d6a04f45ce86fd1785083e1f48abb1ff64014091c74d0d2218ac29b950d1122475c47b88a9118623b435a84e709c215ac2b886470dc2048c107880c8ae746647ff83c3180243e48298f9321fa) (ReplayFast.packedGroup 6 0xd966268c5d2e5a31621a1c63b06c90b3e1998e2683ef33fc5a78ceb292e340a0d4c0032ba5060e1678b590352060c1a18cd4830707dc0d68129195a148c0c143438666323a0d4c34303ee04a465682cf16b206a4660855f15d6148464f8069120a20248df80fa8abf148c2638cd5059e2d640d48cc1193e525c647434383ee06b40948cad0307333c2b2818283ef323c1a18cd500de04a465682cf03ee007c66b856b0ac6157a2b5c2cf00de07dc00f8cd70f4a2d6410989f70686335418f832d18b60c9c636853118fa0dec1db886511a6148c99e8cce8a630e34be182af2d1e091c8d2873d0d8107de1a18cd503ee14c466b41f780de01740fb45318a62157e2918cce8a6304a450c8cac868706a466082cf16b2323c10994970f160ccca488c9f0d5e218445896910a7104a66478343199e04a416784db16b104a666a82cf16b20d0c6678c8f0a6204a49698375063e007c196832719ae316c636837b061231f2298c343199e323c3d881a919820b3c5ac814f00de54fc62d81830ace335c4b697070251060e64781a919824a340c1953086870d0c25c8c9e86870b3c5ac81a9198213042538aeb06ce32da167c525199e0b3c64792cf10ca234c0018aeb2c8e14ac66a42cf999e323c81b8c8f06ea333c0d48cc125a61bc40c141a9835214545ac41f7a5a6333a0f4c25d28d506a628981a90a1e333a0d4ccd52bce235c433975f191d060e64787db18b65c1c5418375030606a4b1c8c6d064e0ca45ac853119a906a60f981a90a522d620d4c33303ed060e647806f193e06a40f481f303062d64a4b81f7864e33544bd8c6c8353323cb1c8c6d064e0ca45ac834319a9060e64787b100062bac10c89f703e606a4664855b131e54c4468831f237e060c03081f701fe035410242cd9d8e0b3c1664557af6632ba2a5c92326fe0a1a2a4c717089e489c2f585e90929151604d8b6886e70dcc7ab889a8a870b9478545378a4a32320dfc395037e0e72297c5bf224e2a8ca7780d700e246fc46888632c8e52446464031806243ea27ec5e10bc6442a0efc0d503be483414d44fb890a27f2274c4990921139e3a6966c827b0f04116811f0279139653c8afa834f0b9c57981a689c3311c6518cd90cfa335a0b0c0ab02c11326247800483ff12140ff423d8efe21420abc157047911364ea844c887707ac21d447ba926522a216c0a11cad05062f6842c821f043c0a0420984121f82051c1f5014511a68b28a9c823b022408e4463838a2fca22ecaab1655116633b868488a7067c2c5444d867622e221dc1fb0899028e0f480a288730abc18a4421873a0e6c1ad82ec859f0b3c16d9044859b416485882cd1d8d10760918aec87d746e47b842b1851e09dc39885828513158c93841fd8f465aba07cc069309207840fe40ed81da03e427b8c8519563f34969837505e24e2a0aaca35058503e6292868b09660a7c33980ed169e32bc65282c3190a30ec1fc80d90666524432d886510ba1fd491f8289046a0984030921c81db10c400cc0130a4613dc00086fd079a301c0aa80612886169c2d585af003213c4289852b056203e416482f106ea10e496b800b01da1a246bd8d5f165e36d45bf85510f460fcc1d2814d0dd22c446db88cf11964f6c39488831162499420c841d07d61784342860881f3055429584f70a46002c21086ef22f203e2158c52302aa14ac1588aad00150ac60aa852b0a4613dc000800b0d2e03b6176803d13d61bbc1589179022a03b221cc37525ae36920aac005000213dc2918c072eca1eec59082f1039e2f1469c815515110c9627b806a850b1b5c1c982ee820f195c14240bf817e35a469983251bc502fe08380be886f0edc96e8c04886b2dfc5828db51b4a084406b814f02e51086bdb87830fad105e22e84d6880f2cfc1968bf687cb0cb464943d395de2d746518cd7111a33621d4c6ed0c2648621bbc4691f1600bc7fb436187923232041c23b073a020a076c02509aa03b426b43578bc22352191c11110390c4e08f879a84071ecc2af408f85aa023a0dac693006e0ef416a8915023e18a452e890308c6080c43581b50f3e05ac41e86c714d90b161e0813c82ef1e8c164874302d20b14034937d26b24c940bb95250a862344055831f228e0cb4643806f237e318448d86ef01ae30dc33795b3047e53b48da94ff306d0b163d18215058a0c7c191832d18c22b743c3962d119648fc1ab8c85053a30dc18984ab190d0c4e95183cf046a4082162c2150b0e0b14bb89127062632141abc64524a60d4614e8c3686270ddc037874306250c762898c888627031416480b2858b49643c3417782ee4d62161ccad05462b82159c0c7008109d663595bf18c108e609c8bd8841f1b2425b41c78f561e9c64741b18f4a24a43ac41a7af9e4ac20b0c1b9132d020e12d8083087213dc08a825302c214ac291851315e2013c1788b21216624e45628b77181a0a7c4fc416189ee058429282f1228e42ca0b0c11509e213dc21c816107a214cca5182f116c2002a0b0c439209213dc041825f02d2002c0b097d9091e0bc45908c5d219a2c6c3818bcb22a5058624497d88163330c5ad8aed19420d9c65c4083886a069c0b080832886175c3b480b12092073c292852b03020bc40058b2113821f120d3c083000905860418161021e51f20b0c0832886175c3b485ab0b52)) (q (ReplayFast.packedGroup 6 0x15fca028a8f092203c42ca89170a7600b49d7825d1f0e42cc21690b921765c9c84790bd1e6a427a066c0f104ba034400485950b26049422785ef0d16003c2e987172d0e015c27984f7028201cc2fe89210536097c0fa8ea30dae03342a7848b1526073c0e6827926da574c6bb40f184ba174c38b80090b26074434597cf2562152402e873506fa03c485940d18ba61c5c3458073024a113c2f5968700ae13dc068825d124253b2078c009089e1c5c29285ef00ae1a2c00780250ba60c7c5b08ab324c1034622785ef0e2e1a2cbe78057001e00942e980d124c24ff40d3833503e649cc95840d180121a2c38b97cf0ba610b41579353256102fe06c80d08013113c279868b02821c5c00780250ba65a1c02b84f700e617f405f825d04be03940af8491008213540c6844109d6344c4cd845b2e86081c0788acd18061e5c7048e051bfe53a43ba800881e31c5c2e9844f0bd613cc3458141001e009402b825d04be0394b4384f702be063402084eb133617bc95a927d026210b468989c9017e03c40bf8c5d02c630a45538af482ff1b5c15a838082c71c5c2e9844f0bd613cc3458141001e009402b825d04be0394b4384f702be063402084eb133617bc95a927d026210b41539743040e344c4c689c9017e5f3c95894330e6a160c3ce8591119e21240b18af517cd058e38b825f001e1a2c0a085d3004a13cc02b844f0bd60974072968709ee057c0c680410bde272455240f18e2e174c22785eb09e61a2c0a0800f004a015c12e825f01ca5a1c03984f702be063402084eb133617bc95a927d026210b424884d508b6344c4e480bf1aee049407882b5276a432c96b891082bf174c38b800f004a1a2c0a084f300ae097412f80e52d0e01cc2d284d481cb07ec53b80e30a6502fe07280ab04be1a2c007802500e613cc27b849109aa116c0a0849d0ba61c5cb43818d089e17ac2f786af0bfa097402089c909d6344c4cd927d256a5d0c0988207085a02fc384834b15ea246485e8bf511a6157a072c4f30d16050438b800f004a174c02b80e501aa097c0eb817f0a66038c0b1815f09aa1a2c0a08717001e00942e9968709ee01cc2d2845f1d79075e07280d504ba1a2c007817f09aa1a2c38b8073001e050427984f70ba65a1c22785ef24fa015cbe7844d004a117c2d2824113364ad40988ff3017f1c5c3458141001e1abc2fe812501e20ad405f40e583ae039205fcafb017e5d8c9da41d78d1658da072c17f0d16003c09284d5089e17ac279868b02821c5c2f784f7001e0094039845f01e203bc072825d04be122c02089c909d6266c95a927d02620ad4272417f89e61a2c0a08717001e00942e9968700ae135425181ed03f6038cba18a32824b1a2c00782a481cb01cc245825d1fe5034632a923b25dd025e072904a801f025c279807309820a8c0a080030e2e003ca518a32812f025c03980c5039e10f42a4400f89e6097438b8003012e2d848238073098201bc85e81bb037217142a483950a22501411c800e812f10f40898073054605042e9871709565c7402b825d022a000c2fe84c114661b5c8a484f309ee038c02081f32b0626646a783ef03ae29a485e407384ba082421e809705461c5c227829d000617bc2f584f702fe489c09284b500ba0bec9a9850f15660c5c068915f00de01cc5a78c7703dd049638b843d024a113c2f485b700ae025c151820902fe489c27980030ba6612c519914901c62d840f9843b23ce48b43f4417f84125cbc04b8113054610f438b8209089e17a414e80030bd604942fe9145039e0ba40bf84e12442214c52190492ca607a40c1806f0d7a11a45ed84b515ea587452b8b630a8d13862f780cd2f86574c3f44209887a1c5c04b82a3089e17a42e9829d000617bc2f584f70d5e0dd42a4842d092a0b9c18b84f30c3e0e6c9c081130412574c804420980de28dc55a8209208e42f42708ca90372204a30fc2a3071a184c8a280cc8c27044c84640978d1624fc21e8717089e174c2f480570bde049426b859303a2184ca1d80f10afe025a309c43d024a1daca1d4609a6ae1e322e4ca851f350e862c592f500920e822bbc6e306561c1a280c2192bca2f74733442bab9e1d8a17bc2f70af10e863d283a12ed258c43c586e10b921a3c2f086b111ca473443b881d0e4e242c32c8576884732f4a4b8b5488334c5c65a44118bc623521e6cc39193a2d3456f8ca301ae08549318b1080a7014c36d437d86fa1cd411d43558baa108ca3442db863e115c63c82db209a104482542b18e621cbc4ec8c0682af08740ab8a0500f24412028c60700ba1b243d98025250a559c25b805106aa538426a40518d921ecc21592850c0e1da40129567096e0a94bb2873104a218340e481ed2a6e0ac4934805d068a16fc18f825b067a466c02883750dfa135c0c6849107d20f342808fc323d6182420c85131102222444288af10ce234468c83b12ece34ca304c31f0f1e4b4c57c450180ba1b2401284b7068a0c7c280460780ba1b2434586870ed20dc48cd831f04b601441a28fc50a023f0a2fbc1f5268d17b641681c88bbf05f404f82368b8b2a9485945af969e2d5c92b8b4284e728c413945a58916128a2cbc3832fd9162e10993d529210926008801b049227222b9cc8d25e6334a186cc67061a32e22b8ca9f05e115aebde8a368abf16444bc87a91221) (q (ReplayFast.packedGroup 6 0xa7410d8233042a4b5c2c88c872e2e30da119c21b191a310465a821312aa0eda117c0032639086e4b88c8d0f4a1ebc728407380e6044c00181a9003e087c00980df022a0a8c10d822f191a084c1998233056a0d7455889511c9e1bbcabd83aa856b06a403980df022608bc14e8c8d064e0ccc0098d0b19ce1b44ac184f9211a5ea4158c51324990a2606f82a303060d7462042339fda334a117c11307464b5c00181a9003e01cc10a829d054608bc67b92531bc908be10f811300e6085414e82a327b608bcb358dd6845f0854a9087750caa195c1448ab919d901ce08980030352007c039421b871a49aa039c21f01be000c151818316962d5c14e821b168601cc1ae41a982260a740d441d7991a310465a8cab099e2e4480641a98546060c00980df000653bc80f81a9096212f48c4900d0882075c6468cb512aa133a0ebc21525a658b4b8b8c868353037c15181830006407ca7786570256004c08a911305d60fa40d4821524a64b4cb1681ed1196008444b932b27a21914255918883530a8c0c186570006037c80f8c8d099e084c0eb8c1b10ca00849f2889f09561062095c5fd17720f1c64641099f5a3e942e48f6680fb037c151807c804304ac010968d021204ac53f88e280431e24010412b8d961c7cb468a4b056208cc1764109845e1b2c08a806b096d038e87d8fff090a435a018c0030f020d1c05e82512a7900662f88b68802700c41648013091e12ac25e80df0006006427b82cd164208cc35284b70a66451c2788a87089601bcb5f975c806313dc06f812b06ea006408a8013091e0a7408482a3030612ac25e8003006201bcbae9583156e06140cd82b52e1a09842fc81a90d4a0bb415382f50d12511416785b90b56038c55480c318d24b5c96e931d18d6241c63d42f59f9226e41f086f4859f0bb434494450b7216ac0718aa90426030a15ac013091e00c403795832eba037c095837500320a741518183095612f400185fd0baa095454b82b500f6466c34480172f9d00c606f812b06ea004c14e82a3030612ac00186bd006217f415ac09925ae130c6fe4031835a037c09580190026123c25584bd022a000c13085f9006207cc0d486a507360d6417641a9a50a0dc4b2b403180061af40d680df00320a8c0c18013095612f4278803106e207b4299844b035100c60098489097a037c278854f022a04ac00c8261095617e46008a9f14d200c2095c4f70026123c0e780df022a1da4095806b05e108962bd85591b321ca43419528840f0a8c0c140138862004a0e0cb4f027201ba0b2c0df00064c7c181407d8306081c7e640138026006608a83248027037c009811500060a8c27b81650a66006460384f1015201f40c181c1044a081c8c7831120e63f7450a9190844b13dc002837508f629c40e7812a83830eec037861305ea405c663416582ca144c0d4807d800a04548cc800101be5f64249801301e643040788ff306ea01f42438fcc80fb44d4895807d166a3ea20b2c00101be000c0b285131f91037e287852303820894198834b053a12d408a8261046a000c151818301d2107c06f92a3106a20e4661889f3089070615a834b0226131c25a84c1059e070420184050b4e00441f3900c859f0cc408a834b044a0ad403e81131fe6121c86042b58a46000c2608b4f05460fbc15a82cf1b750ad600184c107de28dc5a7833106960a7425a82a326ce33ac6d98dbd01be0ad42d6883487df13041988003169e0a8c6578183190a0e0650f84ce844b130400182a30bfa148c1128b4f195e060c3868c84844b131c2918057098212d411283810ca21184009982487030a8c29184c1002617f41a5829d022612d400183ef070224bc220818301d2107c5b781c78f5e071c64843ef8982004c198834b022a575415184c70a46130425a8003146e07a4565438180264022198c4c1098e0cc464a436182264022198c3310226148c263834b0006293480443318226130426385230696000c52684f7054643047f9847f14ae121c198912e869b43ec801848321b50d2e263834b022a01ac35787190e46143c6418c990f1632821a5c50f022a01ac26384c109ee1c6412e8113096a0a8c1a581c126de2b2a1a5c113022a01ac26384c109ee24bc38c84b505462b2a15ac3331b7636d4b148db283ab0a8c0c18003097a130415a81d503d90cc63db8819096a1304b9b8760856b0a8c0c1901f05270d341b0429180d21402127c291049d09067e88861122623ea11cd83300dd082634687be840f494432292d7192507be1a0820e83db2a8c8898363191a075eb898a1f1545069e00189b7169d05fe52b86050aad058e87d847f1ffd057e4a390c082833f7c2438fda826318f4334412997ae0a4c1988406824b06ec86b40f1839e1fa2068c7ad0cae1a049718dfc819b03a432b913f232e4da42d7407386ea49ac5a4402d842e086c574400f9b363242004c43d0d1600240398125094e113c2f7800f0ba61c5cb43805709e613dc2c9859503a2034407880cd0afe501454785250922143c48b80dd2aae059c016929b06860812016c7170d16003c0398009094e174c2c981d1019a03c42ca8735122e149413c850f01a21abc2fe802d22ca3f54ae9834b0a8e04a2016c7170012149406895d3024a003c345807309e613dc0a08009094e174c38b859303a2113c2f79687019a) (ReplayFast.packedGroup 6 0x26621783e3255901eea1c81a11581014e21785830a0a014a039c19300d70aac82382d1213d019e10e8a5b16e500c60a4814b0f9d008601b953880270ac427c40038006026496980b30006004c06f8caa800700c403d80210006007c03987b306dd004e0188013022a044c0359008806301ec36480b301be000c8d886af00ce02f41518073013201ec010801301be000c5d58e4f0f1638f408980312011019e03980670d5e02f404c80df00062d5c668878b197e000c06f8b57096201cc059807b0042004c089829d0062075a062c7db18b102f603992d3013101ce059809900f6008406f8003003e404cbdd8129018a243a033c0bd0166037c04c800305464b4c0398067169e37bc1c08e22817b000c18f80df01320a8c9698183193a2d5c6688c170e1902ce03d8003017a007c05980990042037c96b83752e6603163ed9498817b026496980b38546060c03d8115018a02cc25584bd00f6008406f8115000601ac1a380bd0a6654f41f19148818b01ec25e802101be000c0d3812b019a04ac00180df004201ec0d384bd002604540d6926f018a1244934810903da2d5c0b781d48257000c06f802100f6069c25586c906e249540958b56834f28848098965041d026606f8c8d000602645a541778d920dc20b2c45d2e6502660108099189904de3b3837d209103ce364836e81671b24035409980f6004c15181830f5a026463081371922570c037821f0d92044c50595672732080a04cc2a30306085403d80990dde0a7461b86571bfa17f419e973481330bcc1518183042a008400180f3228e32441b18c8309620a7410a8c872bce232c44b923f06c6274c4eb8c3727a24a8c2ba861080f70264010800302ee01ec5a28b5d070a059203dc00301be008404c8177028a02cc10f807b065a314406281a725ad05de03d802101be000c0bb40b3813201ec01080df000602cc0bbcc85189a32345a58c93097a05dc19c40b38042000c06f80990166051662c832d16ad02ce010823b25ad026610384bd004202cc11d809901be000c10d806f2236323464985670289086e009820702261244220800301be02cc59e802104760ec4432889f040e12ac96b8cb5269e0a746204207804202cc11d80df00f601bc17c8a108167044c01080b2834f0dd49358cda820f08ec0ce8cda8133008406f8fc480f7008406f8003013201ec151818318b2317c4f48657053a30c204cc47301be000c15181830132069c08386af0352081c5a58b57147660f2103c473065a323483082150eaa1dd44f441a999260cb45ae41a78546060c4db864507c905160bb9714820f0264239802101be000c08397d90672051416c8165065a32340bb8c92828b004c08a8589022612643824107804202640018527228d0266039811500d600840018099067a50ba068c26b16d1026618f811500d61abc239802101be000c15181830132456499580d119a2286464840d1820e32340688b4a820f1d5c1c2944081a3158c2658777256d0266151818301be1914995407d85a21f32039c01306c1019e71092d31b75008603e802104c60264039800301be2cf41518183020e019c6488c830c0a0a740688c36820f0a8c0c180df000644fc0f640678546060c03e802104c6026403380df022a000c4bc88cb247e1b5c299806b028a574c14e957f01d208d408341458132037c001807d0546060c03980cd967a07b2010c0670042033404c80730006037c59e82a30306574c0f640cd8132019cb46807312d6051406684ab0006037c59e82a3030601bc0f68a4d083e44fcb16865511ae57644338c7f25be3242066c0672d1a05144b5829d013201cc00180df167a0a8c0c1806f03da293489f80cd0c0a49fc96b8c90828b25945da409980e612f404c85fd0c46044c14e825d034e004c06f90090289069e06f80030546060c066806e8133026403e829d097a037c00181a7236201cc03e82350962037c00182a3030601bc89f80e9083e15948b88a0c834f026412881a88133019c08a86d70aa901f6010806781be01cc03e901100ce000c59e8c8d053a0a2203ec06700e6000c06f8b3d040e01f40d384ab0132602465d41a780e6019c103807d0006037c59e8099034e32c42b2867f0cae0a7462341a780e6000c06f8b3d00ce081c03e8099053a494c5ea409980de159c1c383ea80fb000c06f8b3d00fa355433f865706a101f600180df167a12acc048c8680cf081c03380730006037c03e8c9316ba136c99592d70132336203ec07300de01f4151806712e20a7400180df167a191499f88d710ce4bcc61b8c850cae12acaec8c8719220f3c18e407d80ce01cc03781a71faa01f498a8c82834f01cc0378067097a069c3228567309a32120d3c4bd034e01cc03780670006324c65884db0aca4f3c487953101330d041ba885306124d0a03ec07301be3f54233406781be0a8c9f284bd193a081c15180df27ca12ac25e8073053a000c59e8013022a019c19a9293202201bc6208573196a026443285fd113e0f2cc22839b2c9232fa033c2070546037c9f284ab00e6404414e8003167a03cc117806f188215cc6468b5718d6334c65a809910c221940a686430c0a201c44f865300ce1ce498b407380e604544ac82e700d501ce039895906ea0592039c95906ea01cc08980030352007c00980df054601f425584910882))))) (q (q (q (ReplayFast.packedGroup 6 0x5cf47e340b9837e088c05c82a3068a16fc1a0833d063e320c0df84a902125cf41d8886503ae227c6fc8dfb1ae22e3c9a7814d0935075e18f9110817314d40d682a3068a16fc1a0833d063e320c0df84a908e6042414f92d31c0e2c5c6828df91a7635c45c7856d0f4a61246259415029a231c017886528c21fb404480b8837f19cc53d82a30c0e083c36497330682559c0df41d58546181c1ba895303b106ce1d083c327e506be18f9277003d06869dc8391014e1da20c9c00309ad04a60b5812882e7002413041718a4e302a0b7c67501e105b60a686e70ab21a6417e412189ee1da207dc229058903c63208322815302a42648ff4815302ac0e7918100dd0236046812126f63a2a041c0610022034c04180a901e20a8c14f8c0f00de055407d97a5190a5cb465740fb854603ec5768c91188a1ec406b844681f7159415186730f52163446891bf01f61e1c550972c82ab2ba49d28c8d1882508466840a981e2020c1f480d300220a8c03084a90152303c151829f02aa068464681618f5633420aac2a30ce6055499087872e5a2bb20aac7ef237e225c431922927a102a6254959d0bea17e404180110546018416081552749020e054808281e3094c35b40d381e201d4151802500f22734040801102da12a40b0829f01a505b60b080f101020a8c13e416181e201d4151802500f213fa0aac29f025b08640c98a2f2c8e0ca44688b89186d03fe10c936b243903c621f805281a7087415180252fb24e1c52940cb8a2a4bb2054c053095210a2029c0610546004414f805301860a8c054810b06ea014c14f825300220184299957f00160a8c2df868b0ce640240aa8491095211041008aa3203e449c13a815122410326164914681530a8c02980a900c2004414f80c38b7e44fc074913702e2064a054c2a30022014c14f80f1015614ba029c01d05461a2c00987b9053e462c0088061015258ac1e88053059647a494980c32656407c89394ef01ae61241e688151919030e2df931926864c74134932081530a8c12983a90d1650e434380a90f720a8c0128931306e301c36886cd047a28f2054c2a3053e1a2c00980250022144c165820f00c22a2c55480c318d21e94054965b034102a698e8327145d020e3458012809f004c00882a3000a510c00085a90b565f645b6800b0106267c2fb8bfb094646f4560846f0e7e013a041c01105462db4bec84f109ee001401e80ed004a02a40268fb10d1a020c1788375223e034c7ff408386de020a054c00b00225f6427894430b5616a4000801305460094052849d08de5014027817902fa287411b404f89ee004415194392ca60b1cb00401380220a8cbec8b6d002654240b785a90b56175c28987890dde14ac27880a92bae462c026846f237a562c10140138a56004414f867300c20554027801105460a7c129943900c21ee41518b6d2fb2009406492150da21c8460382f105da272c377835f0c7e119400940c985461ee45b680c90e1e0074bec8025125e126431a86be819316fc01287210bb21bbc3768a9514420b3456280c9237e23440fe93f9155e34da064c0ff01ae30c2027c01d201200fe14f80110ce601840aa40118a4a081c26284bf09660a8c8c58011007e03245a786730a1e013a064c2a3201211d4064803b01962a34279958a807f004415184c50d16462c10384bf09661ef41298273007e24bc8ef846d08d626ac27985a90c6a18e42a8870f03e6037cae98315085a07348d4913d2092058480a403f897e0a8c2628273053e1a2c2ca84b30a4600fa027cc95194a0b0c1b38ca6807f2d3cb028a370ad607dc4d19293074e035c108891b0fde00fc0b68579030a1e4c24681b3035e3eaa01fcb4f2c0a268c10880d7086a05cc199814f1c2d004625984c5009e00443de82a3053e1a2c8c58207097e018413981d7201200fc5a7868704a624c4abf81f71346035c108891b0fe2201c97a8ca6809f004425982a30f7a131414f918b0d16081c25f867300c209cc0eb9009169e00fc3b08c65190a32c49f082c2807f301c0ea863908d9004600885232ba500463de82a3098a0a7c8c58207097e12cc00896f7007e477c49786870cf209c44989107144900fe15184c500225bdc10384b3053e462c515825309661314949868b0bb2165425f87bd054600944f68687007e11b4235863508ee1bbc6169146807f1ef415180250bb227b44978f130a7e1c8495d831b1156289401f81f31525004615184c50d16081c2ec829f231623cc2ca84bf096600940088245009e1e4c15e957f157e507427c8b1f025a1432103c595098a12fc25982a30d165424076803d09ee13c400585a90b561494291850f053e037caeb918b04a61e4c236820713921e242a680e9083e02c489b83f9034e110c211969a840f1a245b042038d12020a100cadf192e069c61c41d783ae403464a41d7854611046418adf192e30e410b81a683ab19cc8068ca5190a0b0c4ae8cae834f1474a5b861a8343323457482971969064e6488aed19a21124622416f8f72508a0a5c28b0401052662e819706c6287c21b8d30825702bc9b24129815603d40e4818503cd045611f81592b623a8c21c879104ee4efa089c38d2f85042614f8c3881bf037c526914b1f8e0dd44da972f1fa9037e2928a4c819b17842f19108817b0fc48bd841522b902ce06b80d919f5) (ReplayFast.packedGroup 6 0x14842799405245a109c3b581ae81b704ec290800504ba176409d8093021e09447ad81c30122109c06d81d305fa03bc94b84a3159e259c31e838d05a22af209dc093021e3d6c0c981b30cde0bf40778967167204ec53e85930b0504ee7ad8093021e06cc0778b3905fa19bc0c9825103864a5c1c689670b262af4185854481270974155825b1eb6070c14f84c9012612cc262835f009629d4b12409389920074021825d04b63d6c0ac809300965f6416c813b01790b660e184a11672291c414413b863e2f3c09d874d2655024e264809302b3007414f80ab063e0564125c52907210566173801d00861a541cb8f5b09e65014916922709921a1c12e825b01560c7c02597d907ea128c05e80d505b24cac55181db07e5000e001815882eb000c0ba41858006061205cc0030171068600181a0804f000c0134155800605520f7c003049501ee001807a8187000c061402d800600b2012c02503dd039601280e4877700942ef43ab80064e4211bc025046d014600180508753009429843a1804a4ad21c8c0030a5d083e012820e8163000c058437d800610720c6c00303190dc600183d2822f000c08b4363804a14f2015c025005502d600180b48217000c085436180060f6a1afc0031bb5029e00180a68553000c15440078006001a1aec0250ff90d660018c0e86a3000c4f8434b804a299a19cc0030a350cc60018c10865b009425b4327804a1e6213cc00304f1074e00181d281b7000c06d4325800652ca191c00315010c760018ac8862b000c47e40a580060292188c00308c5077600181dc80e3000c03841058006041214cc00305310c2600186fe8607000ca9b42fd8006538217cc0030b7d0bd60018fe685d7000c30c42d98006237a168c02507f90b3e012941a8597000caab42c580064f0a161c00325b50b060019136857b00949c342b5804a4492158c0251d090aae0018a30854b000c55042a380064c6214ec003224d037600180dc851300947654287804a3e7a13ec0250de5056e012815a84e7000c2da41a3804a068a134c0251399096601289b2848f00944d842458006547211ec0250f0908ce01289a4845f00944ce422780061352112c003044d088e0018aee843f000c56b421b80062ba210ac003158508460018adc840f000c576420380062b6a100c00315a907de0018ae283cf000c56f41e380062b9a0ebc00315c907560018ad0837f000c56941b3800613420d7c00309a506560018ae0804b000c012419184760df43b3416f84763e22096c00300c22a8409693a482b316c42048417094500de496886b090a00dc2e583bd04564bdc2e085ff02dd026e04d97ee828f000c57b410f80060a92067c04b193d01161df91f48087010c88a8733021e182491687690f6a18c415180250d16033c02e804504a2051c2eb825914cd051e18f80b723110116151810f00861a2c0678609222a0a7c399922d0156034c13081af046a001423a8ae11876221c6424043821e0014021868b003a043c15180cf01a609841c9805d127a51fc3da829f06ea00940a39217250a559c2ec87331742011455793df059a091c0ac84af0946012c53b801f0051056666e8f7925ae4ed423a414780861a2c00e810f0546033c069826100ba28c43da829f032a1d746ca85f3016647f429984af08c633944e74043828e1d743da810f0546033c02e815903220a8c518829f13ca010c25784630a0e102a021c9e503860714bec849f00861264385419184b61a2c0c896250095064615180cf038628c414f825b095e118c6ed8a470d0e5224672849482b3043c0024147821e0944002810f05461a2c90b80cf0e5e0174a3f8733004a1ed42ec8aaf13da109cbec866b2725043e25d868b003a12a414f84bf091e051c0ac85f903220984041810e832302ac151831f030b449ca778aa31fce078a0acc68b26ae18243b4804b054600941fd8253243244920a3c68b091e012c3da82a3004a051c94285d9155e0564b1287b5028e123c90b872f130212fc00e818509f25facb8284ee830b1a2c3da829f028e4a141518025091e17645578159095217e4130833f06de03040e281c32722285c61341598d160a8c085825304b6020c90c41478212123c245804b0f6a12a414f82a30eba1a740a380c1038a070c0ac83fb02db096c0694159934e4e4428541478eba0a8c0ca868b00961ed406e8a990da61b5c1ca962505460094085825b2b2a051c4b7917c82130a8c01289ba817316fc05c40f38272407a05ccaa3224e407c47e850314a2579a059c15901a649d2044c5c7219d012e044804b01be02cc29291128167012c6508c8301be0a8c56f8217292221944698861122622c4403886713b619cc5a681b32bce32642878c9c8113012c64180df05460224259829f017212fc9bb8adf194202cc0ed40b980ba328a044cc9d1906012c06f92d280971ee4291804b0546075418f83410d9e181c079404b8a46042414f84a9037e320c0ea831f067a0d041a280b9054616fc1d3867314f6180ca98801d162e21cc6fc8e071ae22e3cc24865b0f4a50541c2814d00ca312c430886510ba217c9208849113e079c91f88f9046a05b49a79317030a022414384410c660fa424883a907be08942a987731bf6480c0c8804a83ab075c29181d483af148c36481d683ab1a2c7e3837503aa0bc4b9e41d78da2)) (q (ReplayFast.packedGroup 6 0x15a4069881104b6013a069c4a90001026600284a90966026403785691ffe026e037833926760b0a04cc1cf000b12a4002406d873a05ba008c25b0021016602c84bb00b212a4036813b0ce6016434590010916123c87590d921f218ac5d9834e80db0264345806d255a034c03780ab134102662fc8253027619cc06780590d1643847ca9625077e0124017848921d643e4315809909e243cc82a808d0b3e168c3e84099a1f216642789055011a43ca036c05900da123c345900101361a2c04c409b80da0164239868b0ce643fc87c84bb09521224875862b0242026c60091010e9a191c47691d71d1613c487941218092011c87085f9210d026e345809b04a2421a04dc68b00b201b482a90ff091243ac31583c121f200bc114808d09ea43ca036c68b00da43fa04cc25b1f2901b604c806d0d162ecc87c805908e61a2c339834f25ee189c04d909881330164248829f2fa60264036868b0ce643fc84c89a103fd01b634590d880b301b402c831f024202ac14f84c5003a092a090c12100da016418f84c523110486036868b08621f7204cc68b200101b634580991eb601b409082c320010486345813b01323d6c036829f172a0d640378059063e04840a09001114202bc4338bbf0762582c1be837505d505062598441200202bc100934f03ed048604c8f5b0d1601b40378673019e0164076890f058a4002076c06f063e0dd41c185e701720d04075d733047501b6345809900de3214106805900da19cc06781951f2a01a45a7833f068a0cec6288caf18ca0e0c3e44099853e016433980cf063e042404c8c85169e03ac02e81951962500c61d40eb8212070a04cc05902120a7c09d831f0d162e5404c80ab012603ac00e839081d712cc07540998d1604ec5ca8059021201b433980cf063e40040a083150b2a12cc23b83b480db096c02cc68b0ce601b409092ad0132033c0768059207a00148b78bcf066e106a02cc0ed0ce602640678121255a01b43458b95052a5f5402c8eaa852b03b4345809d200103b634590ff00da1a2c24390f8813310c407684af00da026402c4121887e1a2c02780d31eb603b6036868b0fb901b601f80ed255a01b4090840d0d1617e4b1241218966321414f806d0242070e5a78c3b19562fa40ca412180da04840c7c68b01da5892090c06d081a032c956406d80da1a2c09d8121200104ee34590fe82430a7c03680ed0d1643641bb868b2e4a19cc1ea8f9510de46ac47890992fa62cc4875406d9eb6012c262801d2362462405997a480b319cc02c80cf1eb6034c34580052c4901663458f5b01a6098414f800500da1a3425782ab1472010c54691df246a04ec6ca85b900b20c3c09082e9052a4332036c06d172a106a045c48b1fe5002e00590b480c70094185400b80163e1a018c65701ae0e9c10c962d3006494c4c381c31196235c0318065247e4974491862d011600c40c78187127500c62be8579295a00c4413418781ae062c0c3854a863b0354c0142ebae66088a012c025081a0baa188c527004a0bae3d986c900a20dba16cc227032612243b5408f80fa023a105cb5305a1020e04080828257082c09541c78ce6071a16ac3330b1509c60bc83ba8177028405d41d3867a0ea203ec03900f907362c3831c832f1374108418d86ea07320c2c033073d060616a8bc0823b00cc32e4035806a04720bdc855238d05262e785dc82430c447ad40db80d22052051c40d067e0424292821d0302061412e80db0242064c1138473039e124c17e86a303921de412892691ed6028c8cc827b0922189c27b85412c863f0c0bd899523da0524820417b82f642c4116811f132a47b48458047075905ee16a90a7132a41dc0a4c4df104252d2090c18501b61034028810904ba0cfc18f8525043a064c113848b0d460cec128877901fa1dac5c182d9102e060c3028aa281b710340c28051021206040bd833f063e149410e8c5d029258dc1ba818d144604840c9822703961da41598c0903320cec12886af04d20e8420083e91a2e036c48c88d3116a0c8c9ac8d18831b14942068051074605220c2c40d067e042410e8185031a123c2f6414998ba065c0a49637143e0ecc175418d881a074a0c2c40d021214940c982510676149420681090a561efc0c082b30212043c0bd8525044e03f4077866f148e293c193860d06864a5c20085b9170d042608481cf00861a2c0c6413b8d1a0ffa084c33f0d16149409d852b00861ed408497d90cc608740e48b7b133e0cec10e85150b02114c251800109f22b3c3ae8b86821308743458525067e04ec02181c903360664ac1899f0f6a0d7c2958673063e06b423984a9019e0cec624829f23320afc13885150212061434e875d09ee2e1c1fd41858ce60d942a090632c86171c276818486bf08740d089170d1604ea0c6c33f027704ec1ba810712b504ee0c6821d072e06740e48673019e04ec15e8b39144612a4247816d053e0eacb12418d98125fec62481cf219a3e2433980cf082a132486240e181c20632029c25b00a5070ec009818822f09cc58a81c3022d0d2e502801e86170df465742d181524312120c3290481075614f945283a714940c941c3842e07520acc6310695025e77f809681b7470c3838d5881273d6c06d81a100ba04ec049810f04a206bc213929681b704ec049810f01b60b9c38c83970d2a) (q (ReplayFast.packedGroup 6 0x38a012c013002a19cc00880cf0976001414f8059194a30ec5a7865b09b6183c47587eb004a03fc464831f046a4ab2012c02f26c251349a740138ce6004406784c50976001414f8013004a00a400e91bf13f602bc29391b0805306b465a89ef188227cc655833916ae196c09580650fde48fc44b92a326964d3c98b89430c6602540c3869a804b06b43398011019e13140168005053e4c848df886325e6007414f800526421fbc91f86730022033c25d8f5b002a131402c868b196a310465583390a3a4a8c55d8f73088a23bc305401d91a225e200ac673002210fc06740138436065410a890f2676136c1ba82232e66081a008c005053e0164345840d0026018412d801102da094c029807900ea045c0378015190e30dc1088c8d034e4c8401f8441237e322c46881a3267e4b046494015802a4c843f791bf112e2344295801d196a31040aa98452afe32fa00ec7b122b5005610081f704361ec41e781d72afe147c10382a52e59004e002829f00b2004c00a820103ee00749568235254620e4469889f262e611420981d71f0e25e410d85190a2e0b0200ec0150026103400e8109067e0d14037821f040e165c292821a803b0c7c00a8013042a0a742918207292e143c0eb401580261034002829f002a30f406c801d063e4b4c62084bf187600a45a1815100d23114c248025188d00a618f8005053e30f406c8109068a048c0ed8c44803b0a7c00a8013003a4b4c7c38c4100d214945a1401d800a0a7c00a8c3d01b2004c00e802916860d9c48d8c3f237e145c4688979188100a6295801d853e00540098c4501d20ca41978c33186202cc292806f18824b5c99d8379188e44e461a40158026085c002829f05ea00a400a93210fe21fbc8df8849247e218c021831f255a08d446482830ede1ddc13183b7003a107c2928449196900761ba8005004a007465d916125e60e140378c5302ae60cc0e98b51054e355c6334043b092212c65d802519710056014800505ea004c206806916a2005418f8109068a010c65c4015800a00a400a8cbb00d22d4402c84130026085c95682350096319c0278cb30a32147c65a830d25a5013e65d87a505ea4c3c3748153116622dc41b884d10ce0a0c18083b725e6098c153837504724582025c0b30a4a01bc99d8cb4802b00a4002806916a20bd4009840d004a005465c8043063e0c3419792ad18a608d42928cb527f24b5c465837506d648fc15d836c8087001496981db196a048c25f8ca48053004c10b80590086104c03493171142225c41d88670fee232c951934112f208d4956831f131252441d887a5005212fc025805d00c5012e3d28fd7068a2d72021c65b000a0bd40098217053e4c8428e88c90fde46fc11a923f10c64ab49a5831f04c648a4c24898910960ec41ba8029097e010c6588fd7088600740c68ccc8087009417d8caf0886332a014c37500261034076804f19a5004e002829f00b2321c61b82110026321425f8c8d0432010c99091bf11a200a2021c2110432104c98b8897119600a65888028807f084410c855b007e487420983ed262d00fe10891bf11a24fec014cc932c8e00946484013881a001423997d90b0e0844643853716960d9c2878c88800b0a7c25784b3009600140098029192630dc1088c8d004a035c64887e500860b0a014c005096600fc669802900de12bc02580250966010e0b68015003e02e200ac0430212005201fc0830052001496992d7007e010c111403f86ea0014037822302da00fa041c5bd005201bc0b687b1000a12bc02584b3053e013c62380d725a60c7c2248007148a02ac502404f8086014401f80b90212281201fc31f069500a6009800509660a7c0d6827300521ec42b2890f2a6216341ba87db06f20c7c46891bf007e02bc9a08c471c0630c201fc223043e44e410140298966086c00284b319a612cc257804b004a058425981ad00520dd45d78d9f018900a625484b3035a0ce414f93071881004e25484b3195612a46428005196240dc01484af0952012c0098c850d0e4ab40c792ed03aa1be4462825680530a7c25784b30952012c0148013021202cc9569453031d00a60e18c84800b12bc02584a909660a7c0028c85038600142548c85095e12cc01f8109005100fe002801309523214257804b09664ab40c781d5016600a6037933b1955004e254825b007d0016257804b09521a2c259829f000a013c014825b02da094c00980831eb6026c805817d025a24bc24e80a5245608da014c099255a013c00284af009612a434584b300523d6c05e4029809e0264956829f0166514c01440bd8136032c7554099809e00143a184af009612a434584b302120cfc7ad809b04760e745d44029800a013c29584af009612a434584b326de02f47ad8563021202cc9d28028809f0014257804b0d16014c0278099179e1d4c05e4099809e0a7c25780050e86012c2598499013200744974099817214cc06182c1228e574c03496491691013e14f84af009612cc027400589520004002404f85f2013c61b8211191a4ce45a5404f8f4a4b5c1db821b18822d5c43280d702410016027809906ea00143a184af009612a4259829f01a6158c2ae821b191a310466380d70f4a5d345bd8865147604863fa891a81a705b4257804b00b2437c2098f92809f0014257804b09521a2c259806f0136) (ReplayFast.packedGroup 6 0x6414e8aa3020a144404a897f0286322204acc6900320a7455181050e8631ac65f8c8d012a0b54386817b10c25f5c17f41598b0a5024646401b886253ac031828b018a10fc21e81590032103400d85272ba640248d8401b88e6006c0bb95d280375c943a1801a82b31d0c21f840d1eb611cc21e94eb2e4a031410780632ba60a2c00dcf870036247485a4157ae4a098486790ff2112436c7cb8093296a11cc4ef415585ce0b848809055011e42b20a9d6750855053e12e81478012038a0a1d3632b1e1364150413f9fe242bc85484e7215504e619f801e826f1b4400f412d871e007a091c38d003d04660968058821f149402c804b0cde03bc2d282bd1885042e03a80791582068c0d5810a80ab01545ef410b85d201cc00f410785da0b3400f40f780320e7202ac055049d03a633780ef0b49039e21f810a81c72c84018c2f1003f3134018801f095a038a024c2170772218448988b1100e053c97a976905aa4fcc1e4804900ca17fc1fb87fb23ed038e629801f0a4a00c410f80e3020a31445a281890a5a3172071c0310972007a018c0e300623172071cc4f043e007c0a88525168900c6291801e805758bc37183a50b1e233447c88cf1226212440388cb0f5a0cacad093d9255e15dcb118693023e019430094b5104e209440088f7107e050c35c82ad08b25ffa00fcc4d01c6526400f802b02ca538a015cc59206e007c082821f01c652645a289c3138e31641078c5f0ac631444bf92d7006246bc1ba8cdb18621bbc12495b3005646d200fcc5901c62d1410f9499027630c4a9891af0dde0c7cad981eb2502005400f810706ea072a071c21f18b2039c940953102760dd461880e9002a08ec0718aa481d30c7c37840e798b2051c0738c570ab601bc2f386f081cf039c0a387690d5e4d5c2958c5d18b2087c10c851511763154037958f25ae1594552969718a256c499740e798b228a4a7185bd1175038e9ab95b081bb11cc02540af887e3e1a053c791051e5a4a00cc5210031017607184871fc1014e093908880533e0c83a9099024e4242011c62d2f4200a447690d3306a41f200dc86f11e2423cbd090c08033006436987b700ba002400d8063048e165428784f300461f9c021824d02b2090c11940438d861b243ae80a1092a0dcc0fa80428047006436b8063048e04fc36985250f6e017414680230eba0e5472a826d280a0814144887f092203741658166804704fc12693530e62248200dc0190d861b4c02982590036125436e837509e6143c27b805d1eb61b2436b86af0a4a0e54031940501de008c497887f008713343f9402384f201bc5a78a25190a0ec4a4a88610086385a00dc5250032017436b850f09ee3d6c36486af0f6e064409b914103822d3c6948c5d0f16350200cc0230a42014c28785950f6e1d843989567250a26043b4805d0a4a018c1b780a729764ea400c876b00365f7419a83ae814f069407480e708dd0276062831a80471edc02e813f094e027401182cb13b9027609f87b71032559c27c869f2839010e0a78807122655c409c80431a72260c62e408b8246192a03bc119230901ae294815500ba01dc245804f013a534c031849d277e02945038a3905564d6c035839316720afc284849502a501ae00f805d2e6646c402e87692232029c03582e91f8901de0318155011607d40cc819b033e01dc68e829b01720f74134408b80c6091c97281cf0726018c13d815526b6017400f899f0622043c057829b277e0954a4c8157009e03dc239808b2e4a057c0508b8082bf1d0c166815f056a3094313864c82af01740e78393003e129436c8431201105560d0926882a74ee4934805d018e013c05282cd189a1da40a3c37525ae31620a2c63700c5050617088da80231734008413b84f6018a096c4e9009504ae003852d2655048e2cd8b78800b00140a34121800a0b62001c0050005009e0028026821f00140f74109800a05fa048c00501210416002818281c3001407040ff800a0dc207bc00506c103b6002819681d700141a840e9800a0cc2069c005128103160028324818700144c240bd800a077205cc005020902ce0028308815f001418140a5800a0bf204dc005182d026600297ce812b00145804083800a58da03ec0050489018e002810e80b300141134053800a06ca027c005035d012e0028192808700146a3403f87160d24a22402f8e9e4332010ccef10de23c443a87ed10d6475424285cd2a76008469a94312f4203dc9c2402d84424e3a014c5cf24020f62012c07d0369007616890dd0e9e436a00ac37501d5004e111820306f60842008c1b90e9a0602002c005053e19cc00880cf097613140098c87186e08446468c85043200545a5801d11a207f4af38c930622324200ac673002214a406740138ce6004406785290ce6004406784c5005a12ec002829f002601bc00a8cb504363104655801d10c6009400f913f263a051466981d3129231ea012c02d077252441d887a519a20dd4b998cd2803b46fc44e9365269e02ac23e8162802b004c03780150ce6004406784bb000a0a7c00e8837113a009410081f7254608d4956831f032a4d3c220935103c64cc450c8222804b00748df8005053e27ec055802525a600a423f84790ce60044067843121b500a600a831f255a08d4009806f003e19cc00880cf000a0a7c5dd85630862)))) (q (q (ReplayFast.packedGroup 6 0x4e419a831f00020b9c27b818f041658940b08019005f03b40c6806e8003007400f8139066a0c7c000802f2bfa063c012d5fd05c20092017c01f003a04e419a802f0ed2011c043820a808f060c651402f803e000400e8139063e0b840388377180201740d1804729b21054651802f0106176c18990b081071d3404790aa8003007409c800101521da40419003220643ec0de8751185e06fc5fc80991681020e0008769003e02a409c801d066a020a043c769010703fc015c74f2445000600f8c01003a04e419a8251063e0b84000900320ae0c6487d400180e246641ba802b008e00440418197000100468cc8f991eea3d947c280111f25020e023841315123fe487290a500224132023d00120aa4404856801121f100ae8cc80cf0056328c4b08641204a00d427881a1005e020c02390fc81071d3409f90850b861a4c09e40718032061a015c0cf2332328c3d09025005e068401580359f321d347c9402fa0b21d34829402b819e19d432089bf0056176c0c8402bae4e1d343a290df210a42ac27e83bf04521a4c2f2811f08aa03ec4ff856f010e549a00ec01f006a1324b9280ab0056103409c827904a2109c00e90ff219e3e5c84490e3221a436c017910305c642bc82b90fb023e06ec8c2402fa0ae00cc531886b10da51742ce881f239a1c04a5a92310b650076213801f006a1324b9280ab00561484206813904f2094418f801d0d5e0b8c04b802f01062d940388f891eea3e1444c8f9280e35c9c48e88d92d8e022c435886d0cee21dc8e6809500e2437c8528899209901c6a589429238a03649eb974900e1025640f83bd2092428483d816b045a047ca5a85d124261e6a041d055219a42b487c811f0bb900be26482d120960494037401d884e1324b92840d04a2025c00e802f01063e247cc8f751f1a1d3c531828110de168447883691f25020e055972716ca007c46c96c707aa022c435887110de19dc40f88f711e2020c20894ad296a202c06b87f100e1020e83d8a2d211500be7ca9055210e4404870802f2e4e297435d828128ba21ac43780830b4221dc47891872a323aec05f401d89920c7c00e8769265500d6218802b003e094401a82e3012a433c832806e812b109cb9280a5012a02b47f88fe5023e05247ff40ad80c609ec03780ad0da902567c4907b033e431c09d89e6806b109c21883772e4a00ac206813904f2094418f803521fe400c8678f9720ae4224832910321c6443486d918503e21674a2e80f5023500d61bb972504f20254031806f04f61b540528035015a3d9480294b529020f12056c425090a3dd44f3904c814b3fdc1688425209500d61de801f05de0a9c7c4904920f6067c7fa9727045200d40c24095a002415488090cd04de4362015c521081a04e4128801f06ea0b9c600802b0992018c13d8157020a071c031827b1eb611cc00f84c9012e0cd4037861505ce0b841ba840d04f20c7c2138299203e2a8c13a8b03029a0564099804502aa0f5c33a85ff10d621bc47880a50e86025475d8f8e808b41f485190d921ba033486b90d504521a4c3a681f88057007c09c840d05c20b9c18f8251066a14842188025233230041ba84270056018c082861500de05d480f8aa304ea09ec0e3814d02b204cc02283bd02aa0f5c33a85ff10d602941c7816910b602d2052c10507364cac1a48641022203c4421822920ed01167c5907d21a643647fb80cd2e4e0efc0564025a1fe400c7cb8ef3004900ae18f801f04a204e419a852105c20b9c218919918020dd42068279084e018c082861500de05d4052901f154609d413d81a5009e11cc02283bd02aa0f5433a85ff10d621bc478802b0e860254bd08f828057018c13d8105063e4cac7ce80f114d200ac4f74045a146434c86c8ff721ba033484886930089069e82690a5011e43920d2d0ff200600947cb415582aa3e520d1d04b21463fdc86e801121ad009682b9103215e009486d41a1a3b24012017d0ff005e44020cfd1a905a1066e86c90ad178e41520ccc2d120922f1c8504169871e02ca034c10502d201a496880ed0702081a0cbc473032b04143028caf1922081cba592d71972129c04d4193822e040a0c8cc0317c609045f5418f820a071c0f38c63190632845a68dd312ad06361c380fe8313033c0f38c972f82320a0c3c2f902050396072810c821f0a6c031410383da041207ec0df083e041416080b10caa03641fc887c81cb018c129803b00b203f40878e4a81871b5c00f409982a2328a00bc433002d02360828b4b030e0852023d0592116401487790f70452011c1e0808c802f097404c801700ae0d542ea825f0206016406184f101c9026600c80170012038c2ea80570132041c264859303a20d6c3a084770735005e004832d002d061eba58b5080b7188c12a825f03d224e402d83ae8307060c3a6875321a1060e865874f21f906066388b5d19a609fc66c4053a1b6014c87f417fa1ae251486f417b954a2a8a0b7c105203e31a4149416d80a2036e082829d203e444c99580f901b63232068c0d102da5a543b1416d97e217ec15841658c3a185c388801f0ec608f41b183971641058e08282f9228e07b20b0c427023104a606c8957052e312c1e4812910c9057e06295d2818f0b8400c80c70a4a0d1a063c30505c2024c1cb839d00c60ae4063895f1671050eb518b4a812b) (q (ReplayFast.packedGroup 6 0x3e031852109ee09ec0629199001e06b4294815f2182423c80481e51fe5003e00f82e5081a0e6c0378f0914d2003c5438f9325a2109c0bf400f80ba0d32006c00104c2007c206800f071a018c062861501d6052c29082430412041c02a821d038a057c21891990019003e0008261003e018c062839b01721bec2908209001e13247ad85d9020e108415b848b06b9003e03185210412000413082430df603ac062843106ee18541cd801f081a041c210800d056e160c24b95d2801b42fc860908f21863fcc82390b5006e1672000c25b001a00040078013002a004418f801d02da061a00ec019041600b41bf40118022003400a800f00020b2400e80512e7500460098001001a003c00a825100220b2401190cd01120092011c019005a348a00ac015063e0034009800f00a2036c29180158026003418f8187002a00041648013068e003c0068019072e067428788310992024c0639625094e37b200ac013001a0c7c0c3800d0002004c00782210032033c1648347063e018c5a68c8319425de41cb878b099e067464c88612f8e211415380c705bd004e1a2800f0146003419d85250461003e007801300020b2401180150415008e00780132e66003400082c90045004e009800d063e01c4000800d0026003c1648251005208ec105402985920d1c17981d9219a3e24168812720f5004618f8186801f003c1888010801f004c006831f001e061a012c2d11f1200cc01240238712007605482d11f125c94019801c8027003418f852b002500761288024802714940c9400f80020b2407b400d84b6003400082c90a52144476885210a4e094400784c92e4a025c00982b30182018c1178427020a071c055840d05920c7c074829d203e2a8c00e80d503c2036459c8159196632d401282dd1491007614e81db039a3232009c0010592094476882f3001e132404b97250a421034213804f006a124c01787951f0241f4a2894b0801f0004164852904a2148476882f3001a06b4206831f233210c4b92802b0026003c23981cf094a252c4cf8427003a13cc01a8063203e01ac1cb8131026a50145e484710052021401140359f1a41fc870812721a5008e11583bf00462a1408e8f6480473e2c7fb97270cc90076006800105920f7400784272b0609444cf805f04d2252c0e78ed10a425884031806b072e04c4048827d01a1003e00082c90a52149c1288ed105e610c4015852100ba46c2006c0010592003426480972e4a0944206831f0a52144476885210a4e09e400e86af00460094a6b87db001d00be843879521c1008e1ce875d0ebe02843698063072a029c144826d00850076128800d0992000416485210a2214a404b9725081a008c3b4801c804b433401282d0804713e4037802305320502011c09705920c7c83496431f860f5c22889e1203d004eb9291991eea410482b90551fca412c2288cee801b0034153842700020b24218804104a210342948ed10a420aa418283070026027c1678021851a018a009c31f002603cc037400d884e00342188001059230841699725233209442068ed107ae0bcc437802b11e20174010874326ae18c432685fb0c4e0ad2010c4312e4a00041649199001a00ba009d1991eea410482b90551fca412c821802109f5003629482a900020b242188041001a3b4494e80a10a72481c0978a0112be018a006c0010592094421880410a5200341ce8e5500c614841ca828d051e09ac1128735040a08bc55e400dae4a4664206801329120bcc006874300560174014842700450036164919907320d24015805d001a5f7c014886b0f86207c9ff401385922654834854120c6004c677874310d60e648ea94c68027004c4ca402f84a2103400ec23b00da433400e82d08057014c7cb40259f12007683d845107ad0036006904a802741a42a09063090a5bc2008d29d000100367fb90d7274e4242000c25b003e0d04000800d00220cd419f831f031e082c0c3818f003200b408280ff00262d2407c80ec8023103400f8341000206b4218972500220b8c00e90db215e2f1c82b401d803e0c7c1a0800100220cd419f843105c65c94206800d035a066429080250ea60a149954011803e10c4206800d068200040d683350022007487f8f972206436c87d8bbd0ea224ac349869110ea42bc87a8859007d0076006840d003e0d04000801d0021009617c8105038e2a8c60a901f04fe202c9b88c8c803b0c7c8cd802b0a424caa008c2d1219e3e2486890cb00661204509874d0b4216ea006c01f0682000418f8375067e0cd40068105038e004407683b310c2287c4038b5b18de468c1034011830e088430a8105038e06b45a68c6303ce32846418213029a04a4024850f1931003600f83410002018c128801f05ce0cfc18f833507261484288840d0c2a09ec0828c01071a0b841ba81ad0862109c9958aa302de066c94b804f08e600440ab848b0c8200d433a8045034e04448c2800d12d100462398097081a041417382e1004a00444a581a30c82020c0d0926904ce4272000c001003e007409c8335063e011c043820b0dae00ba043c18f003d011e00e81390002007c19a8769008e00bc10540478ed2328c0c19103219e1d4487d40018002007400f8139066a09e418f837505ce01c4049810503da03fc23984c90156129c0c495fd032a4092000c01d003e) (ReplayFast.packedGroup 5 0xdd409180b3016202340a88546809b011c94783af009e006c964403d803e00d60c395d3008e14ca014c04300b1009e0048092803f148c00f831101b5007e17c801f004e4c44151931d020a1eb412a80090bfa58b46fe88cb0eea193c427836300620dd496b8b4b18e601ac99b402784aa016cc1b801b0166016200fc003004e09840b88084800710fc1298061020a007c64181e7169a084c00180df12ae218440392f5193255fc47f8c62804f05dc013931101b5009e64e8c8319464cec037806d02023f1a00fc25f00c2007c85f80032ba6011c07e853321fe129c87c810d2f5a121c800401f820a1814001820701a6324400f801919b203e4ae982530006007c00c81050c0a5f7402380b10086004c01386af020a18140588043040e0fe464897dd09e613dc39d8ccb005201dc934912d016e0652014ccd9192201bc8b285610361009e0188107006a52fc13b80b3009a3ed200fc1050c0a081c64880d3038e026c148932525ae02ac1ba81b7132d000e291825f02ee036c09b825f02ee007c08297dd1e2e094c0308031020e039c1ba80a50246000c16382a3263a16e43d6952525ae09dc0218c868007007c3778053127200a4abd8063007a07ec13b92690006009a052c105010600dc08782a3063a4c72051d0df21ae103c87c40a1a99642da04fd0b3217a1d4c860409984c24bb4b124097809e021400b8009012902160429624812b0b6caea4093a182430c3a690bc81231e440704063929e018a00fc06302a6007a047c06305920592045c181003d02261648162810f2ca400f40858242018a041c571003d01fe0318115003d01de089801e80e30b2405d406d83a6007a035c1df00c5017e2a1801e80bb0b24a7f405589c6007a029c991003d01461649432809f1f9c031404985923952023d48f00c501169df806280874a240314041a71a018a01fc2c916ed00de616801e806b441c00f40339eda007a017c15b00c500b603f801e80570b24a7d4029ac2a018a012c2c9235d008ead88062803b0b24a80401b855e007a00ac0ef00c5004e3378062802310fc006c00d0e86000403182610df608fc008801f0026149cae34013881a00047c390c1211e18b421890b5224616ea008c001001a0e4c294801a801b0034164800100c60e5c13086fb0692149c007c0630a4208fc30a810504f60b2400095c7217e430484785c70cea08ac3168431265605ec13290b5022217fc41983bd10350036293800104c210340068063018a02e405e86fb0a4213dcb92800f002206b459c85290a22057c0b3904700ee42d2008c4f7003e0b941cd8f5b1e1211cc53490bd20a642ac86b92d110d1))) (q (ReplayFast.packedGroup 4 0x3a008c0df2225003e0018179027200841388c4900f6042c93484910f75003612980288017000c0bc807500f200845608c49050e042a003c52b00070004005825504be00240018457001a53ac00180c9006a00640498006801b041c047871b1156004c03e400b80060034005843f000a0984062801100e6038c03880510692003a005c003001a032482390bf020a04ec04480470032430403082530b8e0424005907908e600e4905886b0a1e207ca1580a0801b000c0068011087e1484071973302e6009c062801c801b148c006401d82860094190400d80060034364870f01b60b5c0d4801d02860e1401f401d80060314abd809d062e05cc0f981eb02ba13cc00e8b25289200ec0e48119280a29a4051400d800611ec071810713d6016400a832d01b60174022803f0285000e001800184ba0002001c01f0a42007c001825529d5000e01e8037003e000c0068261018a00c4061809f011500f601b815f29d6007a01bc527003d009e0828623217e430405786fd081a04ac2188427203e0a7432290b5216e01941ab401f807a006400f8003006e3e1c0038027008f3e1c0828261217e08d4062804719062d346318ca104265c4c42393e2808f01a40694037807a006400f8003149a057cae982c104c205cc0238057009a0414130814f006e) (q (ReplayFast.packedGroup 3 0x1494005843d0016095412f80090bfa04140018139001e0d64037800d0622015c0818013274a58b46fe88cb0eea193c018884f0c2a0dd409692d718c231cc1a9818b00d60bda009c13900460134048807e801f002c12f8009002e000c09c802d028e00cc091805e801b002c004825504be17f4001813906b2001c081803106b204141cd800d274a37f432780830081003600d92868017000c29480030a4a001c00181390022002c13080cb0109002e00684c9000e0044001813909ee021c1ba800b00aa01bc0258473032a2682005c0030272094c0058028801b001c00880030272003428a8098801b000c072800d01ba) (ReplayFast.packedGroup 2 0x30a4a00040018529001600140a38009020e005c001800d14ee49f4003801100b202540a28067005500160018529000e0044001800b001a29dc0828261000a031405c802f2b8e045c0f64005800a025a006c00b0006020412d825300f201d40be817900b2010c00a8205064e0124085400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35329 : (runProg 6 (evenMask 217) (s35329,get4 s35329 0) p35329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h44 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R (R Z6914 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z4312 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,Z5154,Z1809,Z1809⟩,⟨Z2658,Z5782,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z187 84),Z3652,(R (R Z7180 u18 18) u82 82),(R u84 Z187 84)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨Z1941,(R (R Z5362 u22 22) u86 86),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6034 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,(R (R Z7291 u18 18) u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1367,Z4839,Z1367,Z1367⟩,⟨(R Z2214 u44 44),Z5477,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3082,Z6271,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z611 108),Z4082,Z7795,(R u108 Z611 108)⟩,⟨Z1510,(R Z5004 u96 96),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5640,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6748 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,Z6992,(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4384,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1846 108),Z5184,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2691 84),Z5811,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R (R Z7216 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),Z4682,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2010 104),(R (R Z5380 u22 22) u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),(R Z6119 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z7643,(R u1 Z415 1)⟩,⟨Z1395,Z4875,Z1395,Z1395⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5521 u96 96),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3119,Z6492,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4126 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5034,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z5704,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z6790,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3560,(R (R (R Z7037 u18 18) u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u84 Z949 84),Z4440,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1871,(R (R Z5323 u22 22) u86 86),Z1871,Z1871⟩,⟨Z2755,Z5860,Z2755,Z2755⟩⟩,⟨⟨Z282,Z3745,(R (R (R Z7236 u18 18) u82 82) u118 118),Z282⟩,⟨Z1283,Z4733,Z1283,Z1283⟩,⟨(R u104 Z2071 104),(R (R Z5405 u22 22) u86 86),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2995,(R (R Z6182 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R Z483 u42 42),Z3976,(R Z7695 u118 118),(R Z483 u42 42)⟩,⟨(R u84 Z1435 84),Z4920,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2314,Z5553,Z2314,Z2314⟩,⟨Z3175,(R Z6595 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z695,(R (R Z4256 u22 22) u86 86),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5080 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5726 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z6846 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7128 u74 74),Z141⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4514 u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1906,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R (R Z5962 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R (R Z7262 u18 18) u82 82),(R u79 Z328 79)⟩,⟨Z1315,(R (R Z4790 u22 22) u86 86),Z1315,Z1315⟩,⟨(R Z2104 u42 42),Z5427,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6211 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4028,Z7740,(R u79 Z555 79)⟩,⟨Z1483,Z4966,Z1483,Z1483⟩,⟨Z2358,(R Z5600 u96 96),Z2358,Z2358⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6703 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4278 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1756 106),(R Z5116 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2597 49),(R Z5749 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,Z6882,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3436,Z6972,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4332,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨(R Z2669 u20 20),Z5786,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3660,(R (R (R Z7186 u18 18) u82 82) u118 118),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),Z4608,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z1951 104),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2902 104),Z6064,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3842,Z7353,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1375,(R Z4854 u96 96),Z1375,Z1375⟩,⟨(R u108 Z2225 108),Z5503,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3095 u44 44),Z6404,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4090,(R Z7815 u118 118),(R u15 Z620 15)⟩,⟨Z1519,(R Z5010 u96 96),Z1519,Z1519⟩,⟨(R (R Z2475 u40 40) u44 44),Z5650,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6753 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z6999 u118 118),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4404,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1850 104),Z5188,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2701 49),Z5815,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z244,Z3703,(R (R Z7221 u18 18) u82 82),Z244⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨(R u104 Z2059 104),(R (R Z5385 u22 22) u86 86),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u113 Z2956 113),(R Z6135 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7650 u118 118),(R u65 Z447 65)⟩,⟨Z1401,Z4894,Z1401,Z1401⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5533 u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3127 63),Z6539,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5050,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R Z5712 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z6825 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R (R Z7042 u18 18) u74 74) u82 82),(R u1 Z92 1)⟩,⟨Z960,Z4458,Z960,Z960⟩,⟨Z1880,(R (R Z5327 u22 22) u86 86),Z1880,Z1880⟩,⟨(R Z2775 u22 22),Z5865,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,(R (R Z7240 u18 18) u82 82),(R Z294 u86 86)⟩,⟨Z1288,Z4742,Z1288,Z1288⟩,⟨(R u104 Z2075 104),(R (R Z5409 u22 22) u86 86),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z3003 106),(R (R Z6190 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3992,(R Z7708 u110 110),(R u15 Z513 15)⟩,⟨Z1447,(R (R Z4940 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2340,Z5558,Z2340,Z2340⟩,⟨Z3188,(R Z6622 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z4260 u22 22) u86 86),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5085 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5731 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z6852 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3620,(R (R Z7135 u74 74) u118 118),Z159⟩,⟨(R Z1048 u22 22),(R Z4539 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1918,(R (R Z5346 u22 22) u86 86),Z1918,Z1918⟩,⟨(R u127 Z2847 127),Z5980,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3797,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u79 Z341 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z4795 u22 22) u86 86),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u106 Z2110 106),(R Z5454 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z565,Z4040,Z7747,Z565⟩,⟨Z1493,Z4975,Z1493,Z1493⟩,⟨Z2368,(R Z5605 u96 96),Z2368,Z2368⟩,⟨(R (R Z3228 u110 110) u118 118),Z6720,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4292 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5136,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z5753,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R Z6891 u74 74),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z6979,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4356,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,Z5163,Z1822,Z1822⟩,⟨(R Z2673 u20 20),Z5792,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,(R (R Z7192 u18 18) u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),Z4632,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u49 Z2920 49),Z6080,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3858,Z7450,(R u88 Z393 88)⟩,⟨Z1383,(R Z4858 u96 96),Z1383,Z1383⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5510 u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3105 108),Z6458,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4104,(R (R Z7849 u110 110) u118 118),(R u15 Z631 15)⟩,⟨Z1536,Z5019,Z1536,Z1536⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5659 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R Z7012 u110 110),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4412,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5313 u22 22) u86 86),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2717 49),Z5831,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z265,Z3719,(R (R Z7226 u18 18) u82 82),Z265⟩,⟨Z1264,Z4710,Z1264,Z1264⟩,⟨(R u104 Z2063 104),(R (R Z5389 u22 22) u86 86),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2966,(R (R Z6155 u74 74) u110 110),Z2966,Z2966⟩⟩,⟨⟨(R Z455 u74 74),Z3883,(R Z7665 u118 118),(R Z455 u74 74)⟩,⟨Z1410,(R (R Z4905 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u108 Z2288 108),(R Z5538 u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3152 127),(R Z6563 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,Z4160,Z677,Z677⟩,⟨(R Z1627 u24 24),Z5054,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R Z5716 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z6830,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R (R Z7047 u18 18) u74 74) u82 82),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4470 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1892,(R (R Z5331 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u63 Z2808 63),Z5870,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z298 u86 86),Z3761,(R (R Z7247 u18 18) u82 82),(R Z298 u86 86)⟩,⟨Z1294,Z4764,Z1294,Z1294⟩,⟨(R u104 Z2079 104),(R (R Z5413 u22 22) u86 86),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u106 Z3007 106),(R (R Z6196 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4004,(R (R Z7728 u110 110) u118 118),(R u15 Z524 15)⟩,⟨Z1465,(R (R Z4944 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2344 u110 110),Z5574,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,Z6663,Z3196,Z3196⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z4268 u22 22) u86 86),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1733 u42 42),Z5093,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2549 49),(R Z5741 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3637,(R (R Z7167 u74 74) u110 110),(R Z166 u20 20)⟩,⟨(R Z1070 u86 86),Z4558,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,(R (R Z5351 u22 22) u86 86),Z1923,Z1923⟩,⟨Z2855,Z6000,Z2855,Z2855⟩⟩,⟨⟨Z349,Z3813,(R (R (R Z7279 u18 18) u82 82) u110 110),Z349⟩,⟨(R (R Z1340 u74 74) u82 82),Z4813,(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5460 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6224 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4052,Z7767,Z579⟩,⟨Z1497,Z4981,Z1497,Z1497⟩,⟨(R Z2373 u42 42),Z5613,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3235 63),Z6728,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4298 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R Z5142 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2632 113),Z5758,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,(R (R Z6904 u18 18) u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z6988 u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4372,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5180,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u84 Z2683 84),Z5806,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R (R Z7199 u18 18) u82 82),(R u65 Z225 65)⟩,⟨Z1171,Z4644,Z1171,Z1171⟩,⟨(R u104 Z2004 104),(R (R Z5376 u22 22) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2930 49),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z3863,Z7633,Z406⟩,⟨Z1390,Z4870,Z1390,Z1390⟩,⟨(R u108 Z2275 108),Z5517,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3113 108),Z6472,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4112,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u96 96),Z5025,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2513 49),Z5668,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3261 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R Z7031 u110 110),(R u1 Z44 1)⟩,⟨(R Z939 u20 20),Z4430,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 Z1859 108),(R (R Z5317 u22 22) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2743 113),Z5853,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3733,(R (R Z7230 u18 18) u82 82),(R Z272 u22 22)⟩,⟨Z1273,Z4722,Z1273,Z1273⟩,⟨(R u104 Z2067 104),(R (R Z5395 u22 22) u86 86),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2990 u42 42),(R Z6168 u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z471,Z3934,Z7688,Z471⟩,⟨Z1424,Z4912,Z1424,Z1424⟩,⟨Z2301,Z5542,Z2301,Z2301⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4180,Z689,Z689⟩,⟨(R Z1631 u24 24),(R (R Z5076 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R Z5721 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z6839,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,(R (R (R Z7052 u18 18) u74 74) u82 82),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),Z4496,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1897,(R (R Z5336 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u63 Z2820 63),(R (R Z5887 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R (R Z7254 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1301,(R (R Z4786 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2083,(R (R Z5417 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u106 Z3011 106),(R (R Z6202 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4016,Z7733,(R u79 Z544 79)⟩,⟨Z1479,(R (R Z4949 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2351,Z5581,Z2351,Z2351⟩,⟨Z3200,Z6672,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1737 u42 42),Z5105,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5745 u96 96),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3352,(R Z6872 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3644,(R (R Z7176 u18 18) u82 82),(R u84 Z181 84)⟩,⟨Z1075,Z4576,Z1075,Z1075⟩,⟨Z1931,(R (R Z5355 u22 22) u86 86),Z1931,Z1931⟩,⟨(R Z2880 u40 40),Z6019,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3823,(R (R (R Z7287 u18 18) u82 82) u110 110),(R Z375 u40 40)⟩,⟨Z1355,Z4822,Z1355,Z1355⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5464,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u127 Z3063 127),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4072,Z7784,(R u108 Z600 108)⟩,⟨Z1503,Z4988,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5623,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6738 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4304 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5147 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z5764,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,(R (R Z6908 u18 18) u82 82),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R (R (R Z6915 u18 18) u82 82) u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4316,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1812,Z5155,Z1812,Z1812⟩,⟨Z2661,Z5783,Z2661,Z2661⟩⟩,⟨⟨Z189,Z3654,(R (R Z7182 u18 18) u82 82),Z189⟩,⟨(R Z1150 u24 24),Z4592,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1942,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6035 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u88 Z382 88)⟩,⟨Z1369,Z4845,Z1369,Z1369⟩,⟨(R u108 Z2217 108),Z5479,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3086,(R Z6279 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R Z612 u74 74),Z4084,(R Z7796 u118 118),(R Z612 u74 74)⟩,⟨Z1512,(R Z5006 u96 96),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5643,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,Z6993,(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4388,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1847,Z5185,Z1847,Z1847⟩,⟨(R u84 Z2693 84),Z5812,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,(R (R Z7217 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4684,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2029,(R (R Z5381 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6122 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3874,Z7644,(R u1 Z421 1)⟩,⟨Z1397,Z4890,Z1397,Z1397⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5522,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3124,Z6522,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4127 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5035,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),Z5707,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3267 63),Z6818,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3561,(R (R (R Z7038 u18 18) u74 74) u82 82),Z88⟩,⟨(R u84 Z950 84),Z4448,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1873,(R (R Z5324 u22 22) u86 86),Z1873,Z1873⟩,⟨Z2764,Z5861,Z2764,Z2764⟩⟩,⟨⟨Z284,Z3746,(R (R Z7237 u18 18) u82 82),Z284⟩,⟨Z1285,(R (R Z4735 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u104 Z2072 104),(R (R Z5406 u22 22) u86 86),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u106 Z2997 106),(R (R Z6184 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z484 u42 42),Z3980,Z7696,(R Z484 u42 42)⟩,⟨Z1436,(R (R Z4937 u22 22) u86 86),Z1436,Z1436⟩,⟨Z2319,Z5554,Z2319,Z2319⟩,⟨Z3177,Z6600,Z3177,Z3177⟩⟩,⟨⟨Z705,(R (R Z4257 u22 22) u86 86),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5082 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5728 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6847,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R Z7129 u74 74),Z146⟩,⟨Z1023,(R Z4522 u96 96),Z1023,Z1023⟩,⟨Z1907,(R (R Z5342 u22 22) u86 86),Z1907,Z1907⟩,⟨(R u127 Z2840 127),(R (R Z5963 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u79 Z331 79)⟩,⟨Z1318,(R (R Z4791 u22 22) u86 86),Z1318,Z1318⟩,⟨(R Z2105 u42 42),Z5428,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6212 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4032,(R Z7744 u110 110),(R u79 Z556 79)⟩,⟨Z1490,(R Z4968 u96 96),Z1490,Z1490⟩,⟨Z2362,(R Z5602 u96 96),Z2362,Z2362⟩,⟨(R Z3225 u118 118),(R Z6713 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4282 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1757,Z5117,Z1757,Z1757⟩,⟨(R u49 Z2598 49),(R Z5750 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z6883 u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,Z6973,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4336,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z5160,Z1817,Z1817⟩,⟨(R Z2670 u20 20),Z5788,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R (R Z7187 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z4616,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z1954 104),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6066,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z390,Z3847,(R Z7366 u110 110),Z390⟩,⟨Z1377,(R Z4855 u96 96),Z1377,Z1377⟩,⟨Z2235,Z5504,Z2235,Z2235⟩,⟨(R Z3096 u44 44),Z6412,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4092,(R Z7817 u118 118),(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),(R Z5011 u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5653 u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7000,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4406,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1851 104),Z5189,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2706 49),Z5816,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3704,(R (R (R Z7223 u18 18) u82 82) u110 110),Z247⟩,⟨Z1259,Z4700,Z1259,Z1259⟩,⟨(R u104 Z2060 104),(R (R Z5386 u22 22) u86 86),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u113 Z2958 113),(R Z6136 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R Z7656 u110 110),(R u65 Z449 65)⟩,⟨Z1404,Z4897,Z1404,Z1404⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5534 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3128 63),Z6540,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z4140,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5051,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z5713 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R (R Z7043 u18 18) u74 74) u82 82),(R u1 Z104 1)⟩,⟨Z961,Z4460,Z961,Z961⟩,⟨Z1885,(R (R Z5328 u22 22) u86 86),Z1885,Z1885⟩,⟨(R Z2776 u22 22),Z5867,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z295,Z3758,(R (R (R Z7244 u18 18) u82 82) u110 110),Z295⟩,⟨Z1289,Z4747,Z1289,Z1289⟩,⟨(R u104 Z2076 104),(R (R Z5410 u22 22) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3004,(R (R Z6192 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z517 15),Z3996,(R Z7710 u118 118),(R u15 Z517 15)⟩,⟨Z1452,(R (R (R Z4941 u22 22) u86 86) u96 96),Z1452,Z1452⟩,⟨Z2341,Z5562,Z2341,Z2341⟩,⟨Z3189,(R Z6624 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z4262 u22 22) u86 86),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5086 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z5738 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z6854 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3632,(R Z7142 u74 74),(R Z162 u20 20)⟩,⟨Z1063,(R Z4542 u96 96),Z1063,Z1063⟩,⟨Z1919,(R (R Z5348 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u127 Z2849 127),Z5990,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R (R Z7269 u18 18) u82 82),(R u79 Z343 79)⟩,⟨(R Z1336 u82 82),(R (R Z4796 u22 22) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2113 106),(R Z5455 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z567,Z4042,(R Z7763 u110 110),Z567⟩,⟨Z1494,Z4976,Z1494,Z1494⟩,⟨(R Z2369 u42 42),(R Z5606 u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6721,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4294 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5138 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2622 113),Z5755,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R Z6893 u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z6980 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4360,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,Z5164,Z1828,Z1828⟩,⟨Z2678,Z5802,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z212 1),Z3668,(R (R Z7194 u18 18) u82 82),(R u1 Z212 1)⟩,⟨(R u88 Z1162 88),Z4636,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6087 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3860,Z7458,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1387,Z4859,Z1387,Z1387⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5511,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3107 108),Z6460,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4106,(R (R Z7851 u110 110) u118 118),(R u15 Z633 15)⟩,⟨Z1545,Z5020,Z1545,Z1545⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5661 u96 96),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3258 127),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,Z7013,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4420,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1856 104),(R (R Z5314 u22 22) u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),Z5832,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z269,Z3721,(R (R Z7227 u18 18) u82 82),Z269⟩,⟨Z1265,Z4712,Z1265,Z1265⟩,⟨(R u104 Z2064 104),(R (R Z5391 u22 22) u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2978,(R Z6159 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z460,Z3885,(R Z7676 u118 118),Z460⟩,⟨Z1413,Z4907,Z1413,Z1413⟩,⟨(R u108 Z2293 108),(R Z5539 u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3153 127),(R Z6564 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z678,Z4168,Z678,Z678⟩,⟨(R Z1628 u24 24),(R (R Z5073 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R Z5717 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z6835 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R (R (R (R Z7049 u18 18) u74 74) u82 82) u110 110),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4476,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1893,(R (R Z5332 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u63 Z2811 63),Z5871,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3762,(R (R Z7248 u18 18) u82 82),(R Z299 u86 86)⟩,⟨Z1295,Z4767,Z1295,Z1295⟩,⟨(R u104 Z2080 104),(R (R Z5414 u22 22) u86 86),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u106 Z3008 106),(R (R Z6198 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4006 u96 96),(R Z7729 u110 110),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z4946 u22 22) u86 86),Z1470,Z1470⟩,⟨(R Z2345 u110 110),Z5576,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,(R Z6667 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1734 u42 42),Z5098,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2569 113),(R Z5742 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z6861 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3639,(R (R (R Z7168 u74 74) u110 110) u118 118),(R Z167 u20 20)⟩,⟨(R Z1071 u86 86),Z4560,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1924,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1924,Z1924⟩,⟨Z2859,Z6007,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3814,(R (R Z7280 u18 18) u82 82),Z353⟩,⟨Z1341,(R Z4815 u96 96),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5461 u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4058 u22 22) u86 86),(R Z7768 u118 118),(R Z587 u44 44)⟩,⟨Z1499,Z4982,Z1499,Z1499⟩,⟨(R Z2374 u42 42),Z5615,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3237 63),(R Z6729 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4299 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R Z5143 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2633 113),Z5759,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R (R Z6905 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z6989,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4376,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5181,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u84 Z2686 84),Z5807,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R (R (R Z7200 u18 18) u82 82) u118 118),(R u65 Z226 65)⟩,⟨Z1181,Z4648,Z1181,Z1181⟩,⟨(R u104 Z2006 104),(R (R Z5377 u22 22) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3864,Z7634,(R u1 Z408 1)⟩,⟨Z1392,Z4871,Z1392,Z1392⟩,⟨(R u108 Z2276 108),Z5518,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3114 108),Z6482,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4116,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5027,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2514 49),Z5671,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6781,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,(R (R Z7032 u110 110) u118 118),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4432,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R (R Z5318 u22 22) u86 86),Z1860,Z1860⟩,⟨(R u113 Z2744 113),Z5856,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3735,(R (R Z7232 u18 18) u82 82),(R Z273 u22 22)⟩,⟨Z1274,Z4724,Z1274,Z1274⟩,⟨(R u104 Z2068 104),(R (R Z5396 u22 22) u86 86),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2991 u42 42),(R (R Z6170 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z473,Z3942,Z7689,Z473⟩,⟨(R u84 Z1428 84),Z4916,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2304,Z5547,Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6586 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4184,Z690,Z690⟩,⟨Z1659,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z5722 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),Z6840,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7056 u74 74),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4500,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1899,(R (R Z5337 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u63 Z2826 63),Z5955,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u15 Z315 15)⟩,⟨Z1304,(R (R Z4787 u22 22) u86 86),Z1304,Z1304⟩,⟨Z2095,Z5419,Z2095,Z2095⟩,⟨Z3013,(R (R Z6203 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z545 79),Z4018,Z7735,(R u79 Z545 79)⟩,⟨Z1480,(R (R Z4950 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2352,Z5583,Z2352,Z2352⟩,⟨Z3201,(R Z6690 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4273 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1749 106),Z5106,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2594,(R Z5746 u96 96),Z2594,Z2594⟩,⟨Z3353,(R Z6878 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3647,(R (R Z7177 u18 18) u82 82),(R u84 Z183 84)⟩,⟨Z1129,Z4578,Z1129,Z1129⟩,⟨Z1932,(R (R Z5359 u22 22) u86 86),Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R Z6024 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3826,(R (R (R (R Z7288 u18 18) u82 82) u110 110) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R Z4827 u96 96),Z1356,Z1356⟩,⟨Z2189,Z5465,Z2189,Z2189⟩,⟨Z3068,(R (R Z6230 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),Z4076,(R Z7791 u110 110),(R u108 Z601 108)⟩,⟨Z1504,Z4989,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5624,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6739 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4306 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5148,Z1791,Z1791⟩,⟨Z2645,Z5779,Z2645,Z2645⟩,⟨Z3413,(R (R Z6909 u18 18) u82 82),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R (R Z6916 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4320,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,Z5156,Z1813,Z1813⟩,⟨Z2664,Z5784,Z2664,Z2664⟩⟩,⟨⟨Z194,Z3656,(R (R (R Z7184 u18 18) u82 82) u110 110),Z194⟩,⟨(R Z1151 u24 24),Z4600,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1943,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1943,Z1943⟩,⟨(R u104 Z2891 104),(R (R Z6036 u18 18) u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3831,Z7320,(R u104 Z383 104)⟩,⟨Z1370,(R Z4850 u96 96),Z1370,Z1370⟩,⟨(R u108 Z2223 108),Z5484,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),Z6283,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,Z4086,(R Z7812 u110 110),Z618⟩,⟨Z1513,(R Z5008 u96 96),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5647,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R Z6997 u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4392,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,Z5186,Z1848,Z1848⟩,⟨Z2694,Z5813,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R (R Z7218 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4688,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2057 104),(R (R Z5382 u22 22) u86 86),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u113 Z2953 113),(R Z6126 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R Z7648 u110 110),(R u1 Z426 1)⟩,⟨Z1398,Z4891,Z1398,Z1398⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5528,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3125 63),Z6530,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4128 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5046,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R Z5708 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6819,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R (R (R Z7040 u18 18) u74 74) u82 82),(R u1 Z89 1)⟩,⟨(R u84 Z951 84),Z4452,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1874,(R (R Z5325 u22 22) u86 86),Z1874,Z1874⟩,⟨Z2767,Z5863,Z2767,Z2767⟩⟩,⟨⟨Z288,Z3747,(R (R Z7238 u18 18) u82 82),Z288⟩,⟨Z1286,Z4737,Z1286,Z1286⟩,⟨(R u104 Z2073 104),(R (R Z5407 u22 22) u86 86),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3001 106),(R (R Z6186 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z3986 u22 22) u86 86),(R Z7701 u110 110),(R Z485 u42 42)⟩,⟨(R u84 Z1440 84),(R (R Z4938 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2338,Z5555,Z2338,Z2338⟩,⟨Z3182,Z6607,Z3182,Z3182⟩⟩,⟨⟨Z711,(R (R Z4258 u22 22) u86 86),Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5083 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z5729 u96 96),Z2541,Z2541⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z152,Z3618,(R (R Z7133 u74 74) u110 110),Z152⟩,⟨(R Z1045 u22 22),(R Z4537 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1911,(R (R Z5343 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R (R Z5964 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R (R Z7264 u18 18) u82 82),(R u79 Z335 79)⟩,⟨Z1321,(R (R Z4793 u22 22) u86 86),Z1321,Z1321⟩,⟨(R Z2107 u42 42),Z5435,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3030 63),(R (R (R Z6217 u18 18) u82 82) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4036,Z7745,(R u79 Z557 79)⟩,⟨Z1491,Z4969,Z1491,Z1491⟩,⟨Z2363,(R Z5603 u96 96),Z2363,Z2363⟩,⟨(R Z3226 u110 110),(R (R Z6714 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4284 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1758 106),Z5118,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2609 49),(R Z5751 u96 96),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,(R (R (R Z6884 u18 18) u74 74) u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,Z6974,(R u1 Z15 1)⟩,⟨(R u15 Z761 15),Z4340,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,Z5161,Z1818,Z1818⟩,⟨(R Z2671 u20 20),Z5790,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,(R (R Z7189 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z4620,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1957,Z1957⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6072,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3848,(R Z7368 u118 118),(R u88 Z391 88)⟩,⟨Z1381,(R Z4856 u96 96),Z1381,Z1381⟩,⟨Z2241,Z5505,Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z6426,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4098,(R Z7837 u110 110),(R u15 Z622 15)⟩,⟨Z1532,Z5012,Z1532,Z1532⟩,⟨(R Z2477 u44 44),(R Z5654 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7005 u110 110),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4408,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1852 108),Z5191,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2707 49),Z5824,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z249,Z3706,(R (R Z7224 u18 18) u82 82),Z249⟩,⟨Z1260,Z4704,Z1260,Z1260⟩,⟨(R u104 Z2061 104),(R (R Z5387 u22 22) u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2961,(R Z6140 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3881,Z7657,(R u65 Z450 65)⟩,⟨Z1406,Z4899,Z1406,Z1406⟩,⟨(R u108 Z2285 108),(R Z5536 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3140 63),Z6548,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5052,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z5714 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z6827 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R (R (R Z7044 u18 18) u74 74) u82 82),(R u65 Z115 65)⟩,⟨Z962,Z4464,Z962,Z962⟩,⟨Z1886,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1886,Z1886⟩,⟨(R Z2778 u22 22),Z5868,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z296 u86 86),Z3759,(R (R Z7245 u18 18) u82 82),(R Z296 u86 86)⟩,⟨Z1291,(R (R Z4752 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u104 Z2077 104),(R (R Z5411 u22 22) u86 86),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u106 Z3005 106),(R (R Z6194 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3998,Z7711,(R u15 Z518 15)⟩,⟨Z1455,(R (R Z4942 u22 22) u86 86),Z1455,Z1455⟩,⟨(R Z2342 u110 110),Z5563,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,(R Z6659 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4264 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1712,(R (R Z5087 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2546 49),(R Z5739 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6855,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,(R (R Z7150 u74 74) u118 118),(R Z164 u20 20)⟩,⟨Z1064,(R Z4548 u96 96),Z1064,Z1064⟩,⟨Z1920,(R (R Z5349 u22 22) u86 86),Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z5991,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R (R (R Z7270 u18 18) u82 82) u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z4797 u22 22) u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u106 Z2115 106),(R Z5456 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),(R (R Z6222 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z568,Z4044,(R (R Z7764 u110 110) u118 118),Z568⟩,⟨Z1495,Z4977,Z1495,Z1495⟩,⟨(R Z2370 u42 42),(R Z5607 u96 96),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3233 63),Z6722,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4296 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1773,(R Z5139 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2623 113),Z5756,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R (R Z6899 u74 74) u118 118),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z6982,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4364,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,Z5178,Z1834,Z1834⟩,⟨(R u84 Z2680 84),Z5803,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R (R Z7196 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),Z4638,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2001 u40 40),(R (R Z5373 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6095 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3861,Z7567,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,Z4862,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5512,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3109 108),Z6464,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4108,(R Z7852 u118 118),(R u15 Z634 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5023,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5662 u96 96),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3259 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R Z7014 u118 118),(R u1 Z40 1)⟩,⟨Z917,Z4424,Z917,Z917⟩,⟨(R u104 Z1857 104),(R (R Z5315 u22 22) u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2738 113),Z5833,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3722,(R (R Z7228 u18 18) u82 82),(R Z270 u22 22)⟩,⟨Z1267,Z4716,Z1267,Z1267⟩,⟨(R u104 Z2065 104),(R (R Z5393 u22 22) u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2986 u42 42),(R (R Z6163 u74 74) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z462,Z3886,(R Z7682 u110 110),Z462⟩,⟨(R u84 Z1422 84),Z4908,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,(R Z5540 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6578,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4172,Z682,Z682⟩,⟨Z1629,(R (R Z5074 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z5719 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6836,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R (R Z7050 u18 18) u74 74) u82 82),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4484,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1894,(R (R Z5334 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z5878,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3763,(R (R Z7249 u18 18) u82 82),Z300⟩,⟨Z1298,(R (R Z4784 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u104 Z2081 104),(R (R Z5415 u22 22) u86 86),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3009,(R (R Z6199 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z539 79),Z4010,(R Z7730 u118 118),(R u79 Z539 79)⟩,⟨Z1471,(R (R Z4947 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2347,Z5577,Z2347,Z2347⟩,⟨Z3198,(R Z6668 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1735,Z5101,Z1735,Z1735⟩,⟨(R u113 Z2570 113),(R Z5743 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R Z6870 u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3641,(R (R Z7173 u18 18) u82 82),(R u84 Z175 84)⟩,⟨(R Z1072 u86 86),Z4568,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,(R (R Z5353 u22 22) u86 86),Z1929,Z1929⟩,⟨Z2860,Z6008,Z2860,Z2860⟩⟩,⟨⟨Z354,Z3817,(R (R (R Z7281 u18 18) u82 82) u118 118),Z354⟩,⟨Z1343,Z4816,Z1343,Z1343⟩,⟨(R u106 Z2170 106),(R Z5462 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4060 u22 22) u86 86),(R Z7772 u110 110),(R Z588 u44 44)⟩,⟨Z1500,Z4983,Z1500,Z1500⟩,⟨Z2401,Z5619,Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4300 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R Z5144 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2634 113),Z5760,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R (R Z6906 u18 18) u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z6990 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R Z4378 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5182,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u84 Z2688 84),Z5809,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R (R Z7201 u18 18) u82 82),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4676,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z5378 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3866,(R Z7639 u110 110),(R u1 Z411 1)⟩,⟨Z1393,Z4872,Z1393,Z1393⟩,⟨(R u108 Z2277 108),Z5519,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3116 108),(R Z6488 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4120,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5028,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z5678,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6783,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7034 u118 118),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z4436,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5319 u22 22) u86 86),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2745 113),Z5857,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3739,(R (R (R Z7234 u18 18) u82 82) u110 110),Z275⟩,⟨Z1277,Z4728,Z1277,Z1277⟩,⟨(R u104 Z2069 104),(R (R Z5403 u22 22) u86 86),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2992,(R (R Z6172 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z481 u42 42),Z3958,(R Z7693 u110 110),(R Z481 u42 42)⟩,⟨(R u84 Z1429 84),Z4917,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2312,Z5550,Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R Z6587 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4188,Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5078 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5723 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R Z6844 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7107 u74 74),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4504,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1900,(R (R Z5338 u22 22) u86 86),Z1900,Z1900⟩,⟨Z2829,Z5956,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R (R Z7256 u18 18) u82 82),(R u15 Z318 15)⟩,⟨Z1307,(R (R (R Z4788 u22 22) u86 86) u96 96),Z1307,Z1307⟩,⟨Z2096,(R Z5420 u96 96),Z2096,Z2096⟩,⟨Z3018,(R (R Z6204 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4020,(R Z7737 u110 110),(R u79 Z550 79)⟩,⟨Z1481,(R (R Z4951 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2356,(R Z5598 u96 96),Z2356,Z2356⟩,⟨Z3210,(R Z6691 u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4274 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),Z5111,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2595 49),(R Z5747 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,(R (R Z6879 u110 110) u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3649,(R (R Z7178 u18 18) u82 82),(R u84 Z184 84)⟩,⟨Z1141,Z4580,Z1141,Z1141⟩,⟨Z1933,(R (R Z5360 u22 22) u86 86),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),Z6028,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3827,(R (R (R Z7289 u18 18) u82 82) u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,Z4828,Z1364,Z1364⟩,⟨Z2203,Z5469,Z2203,Z2203⟩,⟨Z3071,(R (R Z6231 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z609 108),(R Z4078 u96 96),(R (R Z7792 u110 110) u118 118),(R u108 Z609 108)⟩,⟨Z1506,(R Z5002 u96 96),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5628,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6744 u74 74) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4308 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z5152,Z1797,Z1797⟩,⟨Z2647,Z5780,Z2647,Z2647⟩,⟨Z3415,(R (R Z6911 u18 18) u82 82),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,Z6971,(R u1 Z8 1)⟩,⟨Z758,Z4324,Z758,Z758⟩,⟨Z1814,Z5157,Z1814,Z1814⟩,⟨Z2668,Z5785,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z195 1),Z3658,(R (R Z7185 u18 18) u82 82),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),Z4604,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1944,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6063,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z385 88),Z3832,Z7342,(R u88 Z385 88)⟩,⟨Z1371,(R Z4853 u96 96),Z1371,Z1371⟩,⟨(R u108 Z2224 108),Z5495,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6287 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4088,(R (R Z7813 u110 110) u118 118),(R u15 Z619 15)⟩,⟨Z1516,(R Z5009 u96 96),Z1516,Z1516⟩,⟨Z2454,Z5648,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z6998,(R u65 Z30 65)⟩,⟨(R Z810 u96 96),Z4400,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5187,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2700,Z5814,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R (R Z7219 u18 18) u82 82),(R u65 Z239 65)⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨(R u104 Z2058 104),(R (R Z5384 u22 22) u86 86),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u113 Z2955 113),(R Z6134 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,Z7649,(R u65 Z446 65)⟩,⟨Z1400,Z4893,Z1400,Z1400⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5532 u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3126 63),Z6534,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4132,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5047,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z5709 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6820,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R (R (R Z7041 u18 18) u74 74) u82 82),(R u1 Z91 1)⟩,⟨(R u84 Z952 84),Z4456,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R (R Z5326 u22 22) u86 86),Z1879,Z1879⟩,⟨Z2774,Z5864,Z2774,Z2774⟩⟩,⟨⟨Z291,Z3749,(R (R Z7239 u18 18) u82 82),Z291⟩,⟨Z1287,(R Z4740 u96 96),Z1287,Z1287⟩,⟨(R u104 Z2074 104),(R (R Z5408 u22 22) u86 86),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3002,(R (R Z6188 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z512,(R (R Z3988 u22 22) u86 86),Z7702,Z512⟩,⟨(R Z1443 u96 96),(R (R Z4939 u22 22) u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2339,Z5556,Z2339,Z2339⟩,⟨Z3183,(R Z6615 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4259 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5084 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5730 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6850,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z156,Z3619,(R Z7134 u74 74),Z156⟩,⟨(R Z1046 u22 22),(R Z4538 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1912,(R (R Z5344 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z5972,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R (R Z7266 u18 18) u82 82),(R u79 Z340 79)⟩,⟨Z1327,(R (R Z4794 u22 22) u86 86),Z1327,Z1327⟩,⟨(R Z2108 u42 42),Z5439,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3031 63),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z562,Z4038,(R Z7746 u118 118),Z562⟩,⟨Z1492,Z4970,Z1492,Z1492⟩,⟨Z2364,(R Z5604 u96 96),Z2364,Z2364⟩,⟨(R (R Z3227 u110 110) u118 118),Z6719,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4290 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1761,Z5125,Z1761,Z1761⟩,⟨(R u49 Z2610 49),(R Z5752 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z6889 u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R Z6978 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4348,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,Z5162,Z1821,Z1821⟩,⟨(R Z2672 u20 20),Z5791,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,(R (R Z7190 u18 18) u82 82),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),Z4628,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z1963 104),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2912,Z6079,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z392 104),Z3854,Z7444,(R u104 Z392 104)⟩,⟨Z1382,(R Z4857 u96 96),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5509,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3100 108),Z6450,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4100,(R (R Z7838 u110 110) u118 118),(R u15 Z630 15)⟩,⟨Z1533,Z5017,Z1533,Z1533⟩,⟨(R Z2478 u40 40),(R Z5657 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,Z7006,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4410,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1853 108),Z5192,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2713 49),Z5828,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z262,Z3716,(R (R (R Z7225 u18 18) u82 82) u118 118),Z262⟩,⟨Z1262,Z4708,Z1262,Z1262⟩,⟨(R u104 Z2062 104),(R (R Z5388 u22 22) u86 86),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2965,(R Z6148 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R Z7663 u110 110),(R u65 Z452 65)⟩,⟨Z1407,Z4900,Z1407,Z1407⟩,⟨(R u108 Z2286 108),(R Z5537 u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3151 127),(R Z6555 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z4156,Z676,Z676⟩,⟨Z1618,Z5053,Z1618,Z1618⟩,⟨(R u113 Z2529 113),(R Z5715 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z6829,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R (R Z7045 u18 18) u74 74) u82 82),(R u65 Z116 65)⟩,⟨Z969,Z4468,Z969,Z969⟩,⟨Z1891,(R (R Z5330 u22 22) u86 86),Z1891,Z1891⟩,⟨Z2806,Z5869,Z2806,Z2806⟩⟩,⟨⟨(R Z297 u86 86),Z3760,(R (R (R Z7246 u18 18) u82 82) u118 118),(R Z297 u86 86)⟩,⟨Z1292,(R Z4757 u96 96),Z1292,Z1292⟩,⟨(R u104 Z2078 104),(R (R Z5412 u22 22) u86 86),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3006,(R (R Z6195 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z519 15),Z4000,(R Z7727 u110 110),(R u15 Z519 15)⟩,⟨Z1456,(R (R Z4943 u22 22) u86 86),Z1456,Z1456⟩,⟨(R Z2343 u110 110),Z5573,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,Z6662,Z3195,Z3195⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R Z4266 u22 22) u86 86),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨Z1724,(R Z5091 u96 96),Z1724,Z1724⟩,⟨(R u49 Z2547 49),(R Z5740 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6859 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3635,(R (R Z7161 u74 74) u118 118),(R Z165 u20 20)⟩,⟨Z1069,Z4556,Z1069,Z1069⟩,⟨Z1922,(R (R Z5350 u22 22) u86 86),Z1922,Z1922⟩,⟨(R u127 Z2852 127),Z5994,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R (R Z7271 u18 18) u82 82),(R u79 Z346 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z4798 u22 22) u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2135,(R Z5458 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R (R Z6223 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z576,Z4048,(R Z7766 u118 118),Z576⟩,⟨Z1496,(R Z4980 u96 96),Z1496,Z1496⟩,⟨(R Z2371 u42 42),Z5608,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3234 63),(R Z6727 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4297 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1774,(R Z5140 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2624 113),Z5757,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R (R Z6901 u18 18) u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z6984,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4368,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5179,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u84 Z2682 84),Z5805,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R (R (R Z7198 u18 18) u82 82) u110 110),(R u65 Z221 65)⟩,⟨Z1168,Z4640,Z1168,Z1168⟩,⟨(R Z2002 u40 40),(R (R Z5374 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6096 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3862,(R (R Z7628 u110 110) u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,Z4864,Z1389,Z1389⟩,⟨(R u108 Z2274 108),Z5515,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3111 108),Z6470,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z643,Z4110,Z643,Z643⟩,⟨(R (R Z1548 u86 86) u96 96),Z5024,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2509 49),Z5663,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7015,(R u1 Z42 1)⟩,⟨Z935,(R Z4428 u96 96),Z935,Z935⟩,⟨(R u108 Z1858 108),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2739 113),Z5834,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3724,(R (R Z7229 u18 18) u82 82),(R Z271 u22 22)⟩,⟨Z1268,Z4720,Z1268,Z1268⟩,⟨(R u104 Z2066 104),(R (R Z5394 u22 22) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u42 42),(R (R Z6164 u74 74) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z470,Z3918,(R (R Z7683 u110 110) u118 118),Z470⟩,⟨Z1423,(R Z4910 u96 96),Z1423,Z1423⟩,⟨Z2300,(R Z5541 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4176,Z688,Z688⟩,⟨(R Z1630 u24 24),(R (R Z5075 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z5720 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z6838,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R u65 Z127 65)⟩,⟨(R u84 Z1004 84),Z4492,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1896,(R (R Z5335 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R (R Z5886 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u15 Z308 15)⟩,⟨Z1300,(R (R Z4785 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u104 Z2082 104),(R (R Z5416 u22 22) u86 86),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u106 Z3010 106),(R (R Z6200 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4012,Z7731,(R u79 Z543 79)⟩,⟨Z1478,(R (R Z4948 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2350,Z5580,Z2350,Z2350⟩,⟨Z3199,Z6670,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u42 42),(R Z5104 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2575 113),(R Z5744 u96 96),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3642,(R (R Z7175 u18 18) u82 82),(R u84 Z177 84)⟩,⟨(R Z1074 u86 86),Z4572,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1930,(R (R Z5354 u22 22) u86 86),Z1930,Z1930⟩,⟨Z2870,(R Z6015 u110 110),Z2870,Z2870⟩⟩,⟨⟨Z364,Z3820,(R (R Z7282 u18 18) u82 82),Z364⟩,⟨Z1344,Z4820,Z1344,Z1344⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5463 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4068,Z7773,(R Z590 u44 44)⟩,⟨Z1501,Z4987,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5621,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6737 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4302 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R Z5146 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z5762,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R (R Z6907 u18 18) u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z6991,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4380 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1845 104),Z5183,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2689 84),Z5810,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R (R Z7215 u18 18) u82 82),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4680,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2009 104),(R (R Z5379 u22 22) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),(R Z6107 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z7641 u118 118),(R u1 Z414 1)⟩,⟨Z1394,Z4874,Z1394,Z1394⟩,⟨(R u108 Z2278 108),Z5520,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3117 108),Z6490,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4125 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z5032,Z1553,Z1553⟩,⟨(R u49 Z2517 49),Z5703,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),Z6784,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z7036 u118 118),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4438,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5321 u22 22) u86 86),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2750 u118 118),Z5858,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z277,Z3742,(R (R Z7235 u18 18) u82 82),Z277⟩,⟨Z1282,Z4732,Z1282,Z1282⟩,⟨(R u104 Z2070 104),(R (R Z5404 u22 22) u86 86),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u106 Z2994 106),(R (R Z6174 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z482 u42 42),Z3974,Z7694,(R Z482 u42 42)⟩,⟨(R u84 Z1434 84),Z4919,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2313,Z5551,Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6591,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R (R Z4254 u22 22) u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5079 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5724 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u96 96),Z6845,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R Z7114 u74 74) u110 110),Z139⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4508,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1901,(R (R Z5339 u22 22) u86 86),Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R Z5959 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R (R (R Z7261 u18 18) u82 82) u110 110),(R u15 Z320 15)⟩,⟨(R Z1310 u18 18),(R (R Z4789 u22 22) u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2099,Z5422,Z2099,Z2099⟩,⟨(R u63 Z3019 63),(R (R Z6210 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4026,(R Z7739 u118 118),(R u79 Z551 79)⟩,⟨Z1482,(R Z4955 u96 96),Z1482,Z1482⟩,⟨Z2357,(R Z5599 u96 96),Z2357,Z2357⟩,⟨Z3216,(R (R Z6695 u110 110) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4276 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1755 106),Z5114,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2596 49),(R Z5748 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R Z6881 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3651,(R (R Z7179 u18 18) u82 82),(R u84 Z186 84)⟩,⟨Z1142,Z4584,Z1142,Z1142⟩,⟨Z1934,(R (R Z5361 u22 22) u86 86),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6031 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,(R (R (R Z7290 u18 18) u82 82) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,Z4836,Z1366,Z1366⟩,⟨(R Z2212 u44 44),Z5475,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3080,(R (R Z6232 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u108 Z610 108),(R Z4080 u96 96),(R Z7794 u118 118),(R u108 Z610 108)⟩,⟨Z1507,(R Z5003 u96 96),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5630,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6745 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4310 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5153,Z1808,Z1808⟩,⟨Z2652,Z5781,Z2652,Z2652⟩,⟨Z3417,(R (R (R Z6913 u18 18) u82 82) u110 110),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35329 ok35329)
