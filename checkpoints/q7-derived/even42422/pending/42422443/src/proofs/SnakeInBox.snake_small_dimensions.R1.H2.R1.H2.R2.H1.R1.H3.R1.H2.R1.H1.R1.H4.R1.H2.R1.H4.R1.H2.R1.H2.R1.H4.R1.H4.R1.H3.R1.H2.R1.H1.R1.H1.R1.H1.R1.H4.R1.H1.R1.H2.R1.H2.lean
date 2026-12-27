import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s28161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 8117513256112264724548) (lf 57349)) (node (lf 129204361732267) (lf 94565516541976) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 927851479636213832) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131093) (lf 134149814779916) (lf 8121131093) (lf 8121131093))) (node (node (lf 9597722763) (lf 94562496643100) (lf 9597722763) (lf 9597722763)) (node (lf 7852236821) (lf 819749693805658140) (lf 7852236821) (lf 7852236821)) (node (lf 53332555817037) (lf 9298276029010826690656) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 9003074038853966594068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 1008919579315667022) (lf 5570207763) (lf 5570207763)) (node (lf 97926681115943859833552900) (lf 138546787516444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 15838576735) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 882806686598234160) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 9150368766067990708240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053955576127045770) (lf 8264979110216524578862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 6272640659568023879692) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 7453367412465659838520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3539325) (lf 990906280519106630) (lf 1089541)) (node (lf 33538393350157) (lf 900819985864507416) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510330785941) (lf 9298167929425630068808) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 882786895388868628) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 107213927055404) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136281) (lf 95665028186140) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 1062926485121916940) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 990883183661121574) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677893637) (lf 1135030264486920288) (lf 1677893637) (lf 1677893637)) (node (lf 98531217785703672605851654) (lf 8264961094718503436332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 13153894448) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 9150422809263519252496) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 9298113871936450363438) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 882782497342357516) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293515) (lf 129754720993336) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1613957) (lf 981891930814890000) (lf 9003074068540780544074) (lf 1613957)) (node (lf 96218677297294) (lf 1008916274136809496) (lf 96218677297294) (lf 96218677297294)) (node (lf 47834326425623) (lf 119854284357708) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 114359141892116) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301723143) (lf 1116999921649516590) (lf 5301723143) (lf 5301723143)) (node (lf 4094124061) (lf 1116994970222805020) (lf 4094124061) (lf 4094124061)) (node (lf 1843423) (lf 778288) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 93462515286058) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 79172353589264) (lf 14429642899) (lf 14429642899)) (node (lf 1646665) (lf 1116987273641558060) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9127297032) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 16375513136) (lf 3522847) (lf 3522847))) (node (node (lf 1843361) (lf 9298113855443775946768) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 9298059833138968330294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 882782497342455820) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 13556596796) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 107214866432024) (lf 9003074072938827055186) (lf 40133852274697)) (node (lf 133602945163411) (lf 1008922871206674456) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 1117005965339525198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 8707773011286746021908) (lf 2056315) (lf 2056315))) (node (node (lf 10035244958226898321416) (lf 107214866874426) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 17181376672) (lf 1008919572671741980) (lf 17181376672) (lf 17181376672)) (node (lf 843877) (lf 1062957271447494724) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 8117477213021594533930) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 6862963493724590800912) (lf 3959660571) (lf 3959660571)) (node (lf 936859236700815496) (lf 9298167914032467279916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712016073) (lf 1062963870396416008) (lf 16712016073) (lf 16712016073)) (node (lf 3244337) (lf 108863597101106) (lf 3244337) (lf 3244337))) (node (node (lf 1035927981531652230) (lf 116553869918232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222141603906) (lf 900822185156345914) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 108861046964236) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 1062970465587003452) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 837765199746654346) (lf 837765192095219736) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995624981) (lf 1008916274136842312) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 9003056020057410568204) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476787339) (lf 13086851100) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 954857684640038940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 882780300131205128) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 91263492030502) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 954873085387358340) (lf 783720898263105580) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 1062977062656868447) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1062950674377408560) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 819734302119346192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928551710789) (lf 900815588086579246) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 765688905688498188) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 108863999754296) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 127556637229126) (lf 1409392645)) (node (lf 11611234445) (lf 100063074762776) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206597) (lf 954876376337989708) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 1062930883168043028) (lf 16712130803) (lf 16712130803))) (node (node (lf 95117487743109) (lf 1008900880973979692) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622839) (lf 900819985864507420) (lf 16711622839) (lf 16711622839)) (node (lf 123709890978005) (lf 990873288258060308) (lf 123709890978005) (lf 123709890978005)) (node (lf 1139548161054703836) (lf 8707745999584586399782) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10000416900) (lf 79166716444688) (lf 10000416900) (lf 10000416900)) (node (lf 127007486189767) (lf 837764093791649836) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 801715503818473480) (lf 1876165) (lf 1876165)) (node (lf 3424537) (lf 13288128560) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 8265042144118633463824) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 9298167915131978907694) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598572) (lf 990868890009862156) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440975) (lf 909834881834975292) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764803079) (lf 1135014318145765392) (lf 15839395948) (lf 4764803079)) (node (lf 26941189365777) (lf 116553870311448) (lf 26941189365777) (lf 26941189365777)) (node (lf 118211661586583) (lf 1117015860944044108) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 1098959680723976212) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745239183) (lf 954870335600754742) (lf 11745239183) (lf 11745239183)) (node (lf 4094009373) (lf 981894675969933340) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 12348809272) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 828755793951522858) (lf 2105567) (lf 2105567))) (node (node (lf 963870385950048390) (lf 783705503086903312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259970569) (lf 9150512896649229615148) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 7305793433487435923464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 1099005860212703280) (lf 3309863) (lf 3309863))) (node (node (lf 1417349) (lf 9150593946049359642640) (lf 1417349) (lf 1417349)) (node (lf 123709085524113) (lf 100063074943030) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695729) (lf 9395732492) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277149) (lf 1703996) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9740205143287027277828) (lf 13086851096) (lf 129757942218856) (lf 9740205143287027277828)) (node (lf 133053122240658) (lf 117655261069336) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733439131) (lf 9298167936022699835476) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 1098992668220751892) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724190736521) (lf 927851487487967304) (lf 79724190736521) (lf 79724190736521)) (node (lf 614467) (lf 1117009263874179100) (lf 614467) (lf 614467)) (node (lf 942183) (lf 13556768842) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 129753781469226) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957988797898440714) (lf 7822194185559232315408) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1663051) (lf 6863008546213539004462) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 134149546344456) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 1062963873214988338) (lf 3359031) (lf 3359031))) (node (node (lf 12416508041) (lf 7516422168) (lf 12416508041) (lf 12416508041)) (node (lf 102158438020456222074355730) (lf 9298059835337991585850) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 8707773006888699510796) (lf 16577880275) (lf 16577880275)) (node (lf 3228009) (lf 1099008059235991612) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 9003002007648207601732) (lf 1597573)) (node (lf 1053944579064422538) (lf 954858784151683096) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045637) (lf 8265069196502723313736) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 8707610881700160389140) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624500363) (lf 119859854393372) (lf 13624500363) (lf 13624500363)) (node (lf 828762948696850582) (lf 1116987273641295900) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767885) (lf 990866691188293640) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792886373586534460) (lf 97867675353126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 117660831318102) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 9297942734051098345516) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 76974940848136) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 111055640952880) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 8264961079325340647440) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 9298059828740921819182) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 7305676342096147333132) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3227975) (lf 8707773031077955321912) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 878296495001272336) (lf 990906280787542090) (lf 10000343173)) (node (lf 129753983303820) (lf 102259682131992) (lf 129753983303820) (lf 129753983303820)) (node (lf 1098999269653364932) (lf 981901273039798348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 936846588960456724) (lf 16577880279) (lf 16577880279))) (node (node (lf 94567664820362) (lf 107213927350316) (lf 94567664820362) (lf 94567664820362)) (node (lf 67623924949019) (lf 100063074762780) (lf 67623924949019) (lf 67623924949019)) (node (lf 123160135155924) (lf 11140849702) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056879) (lf 13960003622) (lf 1056879) (lf 1056879))) (node (node (lf 116558232961156) (lf 837748699420622864) (lf 116558232961156) (lf 116558232961156)) (node (lf 127008023109831) (lf 900814488574951468) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1098953083654111240) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1703984) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 954842291477512208) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300559) (lf 7379535399074901999670) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 828739301277106188) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 1062957271447273532) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355835527) (lf 94560953065496) (lf 1098999269317050460) (lf 13355835527)) (node (lf 1369121227842879504) (lf 136347495530520) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108007568553853078) (lf 1135043453861691468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 107762072190996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745222791) (lf 1135014320695902262) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 1135017065582231580) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 891820484734795844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 114360618287146) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 954842291477118992) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 110514274869385) (lf 9298113870836938735660) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 936857583271591944) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 101167015591986) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 9298275985030361579536) (lf 1368103) (lf 1368103)) (node (lf 1008921229322158224) (lf 954863184077553718) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577380161132323242032) (lf 1098955282677465100) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3440993) (lf 134154378182716) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490069641) (lf 119859854393368) (lf 9003074078436385194076) (lf 13490069641)) (node (lf 3825623061) (lf 1117012562409111576) (lf 3825623061) (lf 3825623061)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 120956211920916) (lf 16980599003) (lf 16980599003))) (node (node (lf 114909770817677) (lf 113262784528460) (lf 114909770817677) (lf 114909770817677)) (node (lf 1663171) (lf 1008926169741606940) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1704031) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 9003074050948594499626) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 774698308261478416) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 7896026214343152943150) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 9003074032256896827400) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 134152364916786) (lf 3522871) (lf 3522871))) (node (node (lf 1908873) (lf 819749693805658136) (lf 1908873) (lf 1908873)) (node (lf 133605361361107) (lf 102262098198586) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 990906276626792460) (lf 16309182643) (lf 16309182643)) (node (lf 3178861) (lf 111063828348996) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 936859786455629894) (lf 1204363)) (node (lf 59926672416811) (lf 95665028186136) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308438262509879316) (lf 963880278936961096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117027414004498644) (lf 8707628896098669903892) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 42333143932939) (lf 136352529055772) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107986125593821334) (lf 900815587817930780) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555702301) (lf 114358605045772) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719085) (lf 891803990382575654) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 1117012567442522202) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 7600878308063751618604) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 127550328635440) (lf 3440913) (lf 3440913))) (node (node (lf 778263) (lf 7379535378184181071888) (lf 778263) (lf 778263)) (node (lf 59929625468941) (lf 9298086850338686091310) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824868412175078228012) (lf 8707628891700623392780) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375433) (lf 1098992670636671032) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1155205) (lf 900827137522073616) (lf 127556905664586) (lf 1155205)) (node (lf 91277957943850287122137102) (lf 102262098051096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 1135023662652096588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 828743699323617300) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973575) (lf 927848737299611694) (lf 1140973575) (lf 1140973575)) (node (lf 102816283967642) (lf 102259682131996) (lf 102816283967642) (lf 102816283967642)) (node (lf 794719) (lf 107758515421232) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 129753513033766) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 954842291477086224) (lf 5838675991) (lf 5838675991)) (node (lf 7896134315035445444742) (lf 954857684640301100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 101164197019656) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 14093533232) (lf 3359007) (lf 3359007))) (node (node (lf 6509830169) (lf 79172354015248) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 900819986133090358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 101164465455116) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 13288128572) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 95662008287256) (lf 127557442535506) (lf 1122313)) (node (lf 1466419) (lf 1117005965339246616) (lf 1466419) (lf 1466419)) (node (lf 67626206978075) (lf 8265123242996786741326) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153058410315284664) (lf 9002893894868871446548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 26939175854093) (lf 954870335869190202) (lf 26939175854093) (lf 26939175854093)) (node (lf 1507488) (lf 123151745384476) (lf 1507488) (lf 1507488)) (node (lf 1153045214564942032) (lf 13153894463) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067569) (lf 1062942977796046890) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345582600) (lf 1116971880478375952) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 114912455598217) (lf 981879284283686956) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860028488) (lf 8707773004689676255240) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457327) (lf 990889780730888242) (lf 3457327) (lf 3457327))) (node (node (lf 11745419399) (lf 102258473926680) (lf 11745419399) (lf 11745419399)) (node (lf 47834460741651) (lf 9150593966940080570422) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 8117450174931155845132) (lf 7852679251) (lf 7852679251)) (node (lf 3539297) (lf 15570108476) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033271307) (lf 13087146008) (lf 5033271307) (lf 5033271307)) (node (lf 7852154901) (lf 136347495825432) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029609626) (lf 9298167939321234718810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 8560280123490093989908) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155217544) (lf 136352529055820) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 97926681115943860034904130) (lf 123152819290140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1044950569250971730) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 114361155076144) (lf 3252619) (lf 3252619))) (node (node (lf 51129237020685) (lf 6862972500923845558288) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314800843) (lf 9150404811357684154414) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 7453151215494289850380) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 114361557811256) (lf 3506491) (lf 3506491))) (node (node (lf 90068884478223274941366282) (lf 954857684640038936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361344659) (lf 1008908578629353530) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389566579) (lf 115458116829196) (lf 8389566579) (lf 8389566579)) (node (lf 3285391) (lf 13960249412) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 9002956971651933814852) (lf 90117)) (node (lf 102815948431499) (lf 1116987273641295896) (lf 102815948431499) (lf 102815948431499)) (node (lf 1744981) (lf 954873077803089992) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 8707854071681992327180) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403029131) (lf 107214597963804) (lf 10403029131) (lf 10403029131)) (node (lf 1387172460663029780) (lf 900814488306286620) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 68725987057755) (lf 1135043453861691504) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 765703200144965670) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 113262784806990) (lf 5570453523) (lf 5570453523)) (node (lf 125908377215173) (lf 1135043453861691420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 16375513183) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 909828284765110320) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 9297942718657935556624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173196812426) (lf 837765195719196718) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 747674507984289804) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 936856486981173304) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1044949476047650886) (lf 872488965)) (node (lf 59927477755949) (lf 100060658843672) (lf 59927477755949) (lf 59927477755949)) (node (lf 134704470319301) (lf 1117002666804641864) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 909808493555744788) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 927848737165393964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639513) (lf 1116988373152940060) (lf 8120639513) (lf 8120639513)) (node (lf 68725718491165) (lf 81370236190740) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975724) (lf 1062940778772791334) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5704458261) (lf 136352529055856) (lf 5704458261) (lf 5704458261)) (node (lf 98531217821732469624815622) (lf 819749697698054188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 765686707470549000) (lf 1941733) (lf 1941733)) (node (lf 3277077) (lf 990899676335603760) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 900799095412162576) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 9150566940944269787182) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 909804095509233676) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342667) (lf 134152767569976) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 1008913528579162128) (lf 14094565458) (lf 1105927)) (node (lf 130853629149350) (lf 109958679560216) (lf 130853629149350) (lf 130853629149350)) (node (lf 12618104422856248672278) (lf 1117012562409111628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 9932603412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 878304194132918326) (lf 5301985295) (lf 5301985295)) (node (lf 8389107771) (lf 109956263641116) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 120952655151152) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 11408900138) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 1116971880478343184) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 1135001672419475500) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 990866690986704904) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 1044956066809086000) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 9150548910053085855760) (lf 319523) (lf 319523)) (node (lf 123709085573321) (lf 954863182198439990) (lf 123709085573321) (lf 123709085573321)) (node (lf 1076488969238724782) (lf 891789696731414540) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3391835) (lf 990902974870536252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 109964249595928) (lf 127558113624156) (lf 9740205138888510980100)) (node (lf 133603213598867) (lf 116555749425176) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 8265105231896812109908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 13959856148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035244966473436872716) (lf 1116999922454822970) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1597507) (lf 981901273039798300) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 13288333382) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 13960036394) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 7379472327789397770256) (lf 6107144219) (lf 6107144219)) (node (lf 1044945627757707400) (lf 1116987273641852972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 120955406614536) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309873) (lf 8707773027779420438578) (lf 3309873) (lf 3309873))) (node (node (lf 1515687) (lf 117653515763736) (lf 1515687) (lf 1515687)) (node (lf 102157552558725185994768402) (lf 8265042167208377647162) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 936859782563315724) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 1098999263142838332) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 134153572876356) (lf 1106053)) (node (lf 1053944579064430763) (lf 900815587817930776) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327135158341) (lf 109958679593032) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 9003074034455920082956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624270987) (lf 113262784528412) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 963864884028997660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 891787499385962504) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 11140464678) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161191059) (lf 1117009268907638868) (lf 14161191059) (lf 14161191059)) (node (lf 1026930679425286276) (lf 8264925065921484406828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 6272523563778688778248) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 1098979471933243440) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 7600878292670588829712) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 7822320302841473335342) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 6789167508031340363788) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 936859785516105784) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 129755660517446) (lf 4630618117)) (node (lf 15906218155) (lf 1116992771199516696) (lf 15906218155) (lf 15906218155)) (node (lf 121510330671253) (lf 963883575726948428) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 1098959680723877908) (lf 16712130791) (lf 16712130791))) (node (node (lf 774698310208405636) (lf 1008913530458210348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039993) (lf 100060658843676) (lf 2039993) (lf 2039993)) (node (lf 139103322218715) (lf 1062930883168428052) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609204256988) (lf 108862791794726) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 116558232961156) (lf 774698303697911824) (lf 116558232961156) (lf 116558232961156)) (node (lf 113812943986823) (lf 7822257251347178405932) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 74770817613832) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 13556596784) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 900799097828081680) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 1116988373153480750) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554371768492) (lf 1062926485121531916) (lf 138554371768492) (lf 138554371768492)) (node (lf 3457359) (lf 114362363183164) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 2349039640) (lf 16376266868) (lf 4765048839)) (node (lf 62125695688749) (lf 117653516156952) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951430) (lf 1135030259721961548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710125199416) (lf 7453367392674450538516) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892722831) (lf 963877534855512118) (lf 13892722831) (lf 13892722831)) (node (lf 8389107757) (lf 1008916274136809500) (lf 8389107757) (lf 8389107757)) (node (lf 1585337444088922204) (lf 107758515421244) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 101166478721066) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301641) (lf 819734300642738192) (lf 31337759301641) (lf 31337759301641)) (node (lf 1477237857281687560) (lf 8265096202707324796972) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500755017) (lf 936856483759947784) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326247) (lf 1099008059235991600) (lf 3326247) (lf 3326247))) (node (node (lf 1876141) (lf 9298167898639304491024) (lf 1876141) (lf 1876141)) (node (lf 123159329751240) (lf 1116992771199696950) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926084186161) (lf 990868890009960460) (lf 70926084186161) (lf 70926084186161)) (node (lf 3318163) (lf 120960238452796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 113262784528408) (lf 134155988795496) (lf 9731907719)) (node (lf 133053390676114) (lf 1117010363385823256) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003542139083) (lf 1117009263874408532) (lf 138003542139083) (lf 138003542139083)) (node (lf 114248065300118170422165562) (lf 115458653700116) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 114908697059469) (lf 981894683016511560) (lf 114908697059469) (lf 114908697059469)) (node (lf 680003) (lf 1135023662652096540) (lf 680003) (lf 680003)) (node (lf 942187) (lf 990902975072010314) (lf 942187) (lf 942187)) (node (lf 2105593) (lf 134151828045866) (lf 2105593) (lf 2105593))) (node (node (lf 12550627475) (lf 7895981161854204739600) (lf 12550627475) (lf 12550627475)) (node (lf 50033081294923) (lf 7379517380278345973806) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 8707854069482969071624) (lf 8255266891) (lf 8255266891)) (node (lf 3408183) (lf 1098992670234017842) (lf 3408183) (lf 3408183))) (node (node (lf 15637733513) (lf 136347495137304) (lf 15637733513) (lf 15637733513)) (node (lf 120410953392339) (lf 954865381221695546) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 9002920912068589207564) (lf 16577880243) (lf 16577880243)) (node (lf 3260777) (lf 936857587298123844) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 8707908145663846449220) (lf 1138823)) (node (lf 1417261) (lf 963865983540641816) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 9150539933640156676168) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 765693303735009300) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7453250302387237781643) (lf 123151745048604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986675685277862) (lf 1135001672419213340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057749) (lf 1044909887320743944) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 8707664934791293583398) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 6863008545114027376684) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 8707493781512778776584) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 13959135280) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 819734304535265296) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 1008901980485681198) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630956) (lf 936842190377009164) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260743) (lf 13960151096) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122437) (lf 878297594512916496) (lf 1062963874825601098) (lf 1122437)) (node (lf 1433647) (lf 927843783054671896) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 1008922871206674508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 97866467393556) (lf 16577880247) (lf 16577880247))) (node (node (lf 94567463469188) (lf 1116999921515298860) (lf 94567463469188) (lf 94567463469188)) (node (lf 94902964506261946789871642) (lf 1116992771199516700) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138553499295962) (lf 882798991828877354) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056863) (lf 1062963872409681958) (lf 1056863) (lf 1056863))) (node (node (lf 14228299908) (lf 900799095143333904) (lf 14228299908) (lf 14228299908)) (node (lf 118211393151111) (lf 8265042159511796252716) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 97865662087176) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 120960238452784) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 963849490866470928) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 837769591349788726) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 7231952416195958210572) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 1098986069003108412) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 94562496643096) (lf 1062977069367787624) (lf 13355901063)) (node (lf 1369155862660497452) (lf 138546787221528) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798001593970114710) (lf 8265096221399022469198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 8117450179329202356244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706439) (lf 900827140340645946) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 116553870311452) (lf 516151) (lf 516151)) (node (lf 1585337444088922144) (lf 909834883244310596) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153058960071049438) (lf 11408998442) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10330428900450345598996) (lf 981863889643995152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 128107132035271) (lf 8265105209906579554348) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 108860778528776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309867) (lf 9002839868166017318962) (lf 3309867) (lf 3309867))) (node (node (lf 10847144907794593103878) (lf 94560953008152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159329702032) (lf 963870383332311094) (lf 123159329702032) (lf 123159329702032)) (node (lf 13577380161132323209264) (lf 7453367388276404027404) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3473761) (lf 14093533244) (lf 3473761) (lf 3473761)))) (node (node (node (lf 900799099506311300) (lf 123158389325848) (lf 9003074085033454960744) (lf 900799099506311300)) (node (lf 7852204083) (lf 123152819290136) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675210) (lf 1117010363386036310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 127553281785876) (lf 16980598971) (lf 16980598971))) (node (node (lf 114909770817673) (lf 117660831105100) (lf 114909770817673) (lf 114909770817673)) (node (lf 1728707) (lf 119854284357660) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 129756331606111) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 828760191729549360) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 9150359758868735950864) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 8043600166933097791534) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 666609713886167052) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 8707854092572713254962) (lf 3359035) (lf 3359035))) (node (node (lf 15637880969) (lf 900814488306286616) (lf 15637880969) (lf 15637880969)) (node (lf 120410819158163) (lf 1116994970222952506) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 1044949472155336716) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3195245) (lf 8117477227315245695044) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 111063962566726) (lf 1597579)) (node (lf 33538124898317) (lf 1116988373152940056) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262509764628) (lf 8265123239698251857992) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980628) (lf 801722100888240148) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 24740957921293) (lf 138551552344092) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 95662612267036) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 9395757068) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 909818389160493094) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946329107) (lf 1135026965952036954) (lf 1946329107) (lf 1946329107)) (node (lf 47834057990151) (lf 7822239236948668891180) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 129749620326448) (lf 3457297) (lf 3457297))) (node (node (lf 778255) (lf 7822257235954015617040) (lf 778255) (lf 778255)) (node (lf 12249052438445024641036) (lf 8265096203806836424750) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824881924623227781164) (lf 801717702841729036) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3490121) (lf 115461069619256) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 107212048007184) (lf 129755928952906) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 1116994970222805016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653250196) (lf 1008923970718318668) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 101165002326036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 963877534318641198) (lf 3154255887) (lf 3154255887)) (node (lf 137451504287914) (lf 954865381221548060) (lf 137451504287914) (lf 137451504287914)) (node (lf 778331) (lf 111057050353712) (lf 778331) (lf 778331)) (node (lf 974959) (lf 134151559610406) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 963849490866044944) (lf 3691175955) (lf 3691175955)) (node (lf 8486430125394151096454) (lf 981879282807177260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 9002839845076273135624) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 14764703792) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 1116971880478769168) (lf 6509830161) (lf 6509830161)) (node (lf 8191291231262545068174) (lf 8265042165009354391606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 8117396131735627300876) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 990900775847247932) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13745036271623) (lf 100059182293016) (lf 129756465823826) (lf 13745036271623)) (node (lf 3959873587) (lf 1135020364117164056) (lf 3959873587) (lf 3959873587)) (node (lf 67626072694859) (lf 1008919573745631310) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531563521933496) (lf 108861583835156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 26939175854089) (lf 963877535123947578) (lf 26939175854089) (lf 26939175854089)) (node (lf 2097336) (lf 7516815388) (lf 2097336) (lf 2097336)) (node (lf 1013431976714698912) (lf 13154115652) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067553) (lf 107763548586026) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 1134986279256293392) (lf 1269787) (lf 1269787)) (node (lf 128106595131529) (lf 9150566939844758159404) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 13959757832) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 1098976173398392882) (lf 3506479) (lf 3506479))) (node (node (lf 15503581351) (lf 109955994845208) (lf 15503581351) (lf 15503581351)) (node (lf 63228026200147) (lf 1116992771199991862) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 8707745985290935238668) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 15838576700) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2885902347) (lf 136352529055768) (lf 2885902347) (lf 2885902347)) (node (lf 4094107669) (lf 138546787516440) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956382669815962) (lf 9298276025712291807322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8707854076080038838292) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 138546787221539) (lf 1204243) (lf 1204243)) (node (lf 97926090784102505085681668) (lf 1117015860944044060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1062964968028889170) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 11945787440) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 783705505100316688) (lf 51131384569877) (lf 51131384569877)) (node (lf 129206509461643) (lf 9297978763947629002798) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 936830095748923404) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 12348522552) (lf 3522875) (lf 3522875))) (node (node (lf 90068884532266470469812234) (lf 963864884028997656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8043744303020015894674) (lf 9298167921729048674362) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 120955675049996) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408241) (lf 1044949475913433156) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 120959433146436) (lf 155653)) (node (lf 129205167038635) (lf 1135001672419213336) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995625029) (lf 963880277192048712) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 9003001976861882023948) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476770955) (lf 107214866432028) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 94563100622876) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 8707628905994274553894) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 1117005970372755534) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853765) (lf 6715398563727063498796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1062970465587003455) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 12348489776) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 6863008529720864587792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478159274122) (lf 9150422825756193669166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478797) (lf 91268860657676) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 107764488110136) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 115462009143366) (lf 1409359877)) (node (lf 59926672416781) (lf 954863182198259736) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 1135017065582559304) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 9932505108) (lf 7986896951) (lf 7986896951))) (node (node (lf 81000834017453136196747268) (lf 981891932693938220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515703) (lf 1135002771930857500) (lf 1515703) (lf 1515703)) (node (lf 105181121531399715726983244) (lf 882786897200971796) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606975708) (lf 936856485773213734) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5704491029) (lf 138551552344176) (lf 5704491029) (lf 5704491029)) (node (lf 98531217821735768159698950) (lf 9150404810258172526636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 93467615510536) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 1062957271447273520) (lf 3375385) (lf 3375385))) (node (node (lf 1826977) (lf 7600959357463881646096) (lf 1826977) (lf 1826977)) (node (lf 43435743043599) (lf 1008901981559586862) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307833233580) (lf 114358604922892) (lf 130307833233580) (lf 130307833233580)) (node (lf 3391821) (lf 8707854095871248138296) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006706695) (lf 107212048302096) (lf 14765654108) (lf 1006706695)) (node (lf 130853629149326) (lf 1117002666804314136) (lf 130853629149326) (lf 130853629149326)) (node (lf 12618104422856248573974) (lf 1135026961187029068) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 990873288056471572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956875) (lf 107214598144054) (lf 9731956875) (lf 9731956875)) (node (lf 33539064438813) (lf 927851479636181020) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 11946156082) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 97867943788586) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 8265069181109560524844) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1044909887320457224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 1062970465587003440) (lf 3211559) (lf 3211559))) (node (node (lf 352291) (lf 8265123208911926280208) (lf 352291) (lf 352291)) (node (lf 114912858284177) (lf 981884780365316150) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946281) (lf 909804095509331980) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178845) (lf 1062960569982206012) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205143286557491204) (lf 5100560408) (lf 129757136912476) (lf 9740205143286557491204)) (node (lf 102266796662930) (lf 1117009263874179096) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439179) (lf 8265123246295321624660) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 990906277163663380) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035244966473436872712) (lf 1135014320964337722) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 565315) (lf 1008922871206674460) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1062958370959122502) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 1062963872678117418) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959644179) (lf 774698305845559312) (lf 3959644179) (lf 3959644179)) (node (lf 1044949476249747592) (lf 1135001672419770412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 13960101938) (lf 3326257) (lf 3326257))) (node (node (lf 1368201) (lf 119852807454744) (lf 1368201) (lf 1368201)) (node (lf 102158438002440724053245970) (lf 900822187572265018) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 111060070252556) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 1062977062656868412) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 8560280149878373056580) (lf 1138821)) (node (lf 1053937981860438154) (lf 95662612267032) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 46734814781461) (lf 1117002666804346952) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 7231871355800711905300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 116561319460892) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1008900880973791260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 945830694914506760) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658288700) (lf 990883183661023270) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 1135023667417153620) (lf 12013723795) (lf 12013723795)) (node (lf 8412670170696942895236) (lf 783720900679024684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 630578718649188360) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 107756703416368) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 7822239221555506102288) (lf 270359) (lf 270359)) (node (lf 59929625469003) (lf 8265042160611307880494) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 765688906493804556) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 111063023042616) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 107212047581200) (lf 134153707094086) (lf 4630683653)) (node (lf 130303739125901) (lf 1135007169977434136) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007206549) (lf 981897974504865868) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 6789203541226405904404) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174300680324) (lf 94565516541987) (lf 79174300680324) (lf 79174300680324)) (node (lf 1531963) (lf 954863182198259740) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 882796792805621798) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 936859784308146214) (lf 1056891) (lf 1056891))) (node (node (lf 14228299922) (lf 783705503086870544) (lf 14228299922) (lf 14228299922)) (node (lf 127008023060679) (lf 8264979109117012951084) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 9127198728) (lf 7047274567) (lf 7047274567)) (node (lf 3244315) (lf 990902974870536240) (lf 3244315) (lf 3244315))) (node (node (lf 999887088542466190) (lf 9150485859658302554128) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 114912858300615) (lf 1135002771931398190) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1098955282677366796) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 13153894460) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 4496523288) (lf 1044956073788506204) (lf 11208302727)) (node (lf 62125695688721) (lf 123151745384472) (lf 62125695688721) (lf 62125695688721)) (node (lf 999917328870719638) (lf 136347495825484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 936856484565254164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222795) (lf 107214598438966) (lf 11745222795) (lf 11745222795)) (node (lf 8389107741) (lf 109958679560220) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348640) (lf 778300) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 882798990016872490) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 900799095143366672) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912455614661) (lf 954857686519414828) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 107761266884616) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162411) (lf 828760191998033970) (lf 3162411) (lf 3162411))) (node (node (lf 1876101) (lf 1116971880479064080) (lf 1876101) (lf 1876101)) (node (lf 114912791167120) (lf 1135007169977614390) (lf 114912791167120) (lf 114912791167120)) (node (lf 13577380161132323242088) (lf 1044912086343712780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375457) (lf 127557308317756) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004103) (lf 116561319460888) (lf 134156257230956) (lf 13490004103)) (node (lf 1089973376620322962) (lf 1135024762163740696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733373595) (lf 1135023662652325972) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8117513229723985657876) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697059465) (lf 109964249923656) (lf 114908697059465) (lf 114908697059465)) (node (lf 1614019) (lf 1008923970718318620) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1062960569982378058) (lf 942147) (lf 942147)) (node (lf 2105569) (lf 8707854088174666743850) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 8043555114444149587984) (lf 14698111123) (lf 14698111123)) (node (lf 58829174317131) (lf 819750794793762862) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 9003001974662858768392) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 120958225186866) (lf 3424567) (lf 3424567))) (node (node (lf 1515657) (lf 138546786828312) (lf 1515657) (lf 1515657)) (node (lf 133605092925651) (lf 981886979388571706) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 945870280353005580) (lf 16846315731) (lf 16846315731)) (node (lf 3309929) (lf 108864805060676) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 9003056050843736145988) (lf 1204359)) (node (lf 33538393350187) (lf 981880382318559256) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045589) (lf 9298113886230101524552) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 7231889370199221420052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 123158389325852) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277846) (lf 819750793317302300) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555767837) (lf 1062924286098661384) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 101166210285606) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 1008926176385433690) (lf 14161436819) (lf 14161436819)) (node (lf 56630151028807) (lf 7379517379178834346028) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564549) (lf 6124985639985762959368) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 491568) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 9150404794865009737744) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 1116988373153185838) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016382146554406048989228) (lf 93467883945996) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293511) (lf 990906279579582520) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 878301992559493136) (lf 115462277578826) (lf 13221568645)) (node (lf 26941189349415) (lf 954865381221548056) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653364884) (lf 116555749425228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 8117369114535909539860) (lf 16577781975) (lf 16577781975))) (node (node (lf 94567664820356) (lf 1135014320024813612) (lf 94567664820356) (lf 94567664820356)) (node (lf 94905178124558541550665754) (lf 1135007169977434140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944788) (lf 945849386612178986) (lf 138553297944788) (lf 138553297944788)) (node (lf 1007735) (lf 120957419880486) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 79169937670160) (lf 1237015) (lf 1237015)) (node (lf 127007486173319) (lf 900814490990870572) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577798375) (lf 8707664918298619166728) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 127557308317744) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 981863889644388368) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 837769593765707830) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 7453313345080875483148) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 909835981346619452) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 107213926793240) (lf 1099008065410072684) (lf 13356032135)) (node (lf 11216124826914795126800) (lf 1008919572671741976) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 9150539936938691559502) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 8560172037099036901396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892968591) (lf 107214866579514) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 117653516156956) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 114362363404356) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105473) (lf 990885382684377130) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 1008885487810871312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 114912455614601) (lf 963864885774172204) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 936859782294880264) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326251) (lf 114361155158066) (lf 3326251) (lf 3326251))) (node (node (lf 10847144912192639614982) (lf 95660598853656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 9150548930943806783542) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188991536) (lf 936856484028383244) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3490145) (lf 990907372917112892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 7516479512) (lf 1138699) (lf 1138699)) (node (lf 4094058517) (lf 1117015860944044056) (lf 4094058517) (lf 4094058517)) (node (lf 8191345281055680184474) (lf 1008926170815397978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 129752305074196) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 123158389325900) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1613893) (lf 1117012562409111580) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 14093639762) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 97860561813552) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 9297933711458680799248) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 8264961095818015064110) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 666609714691473420) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 882806686598266936) (lf 3391803) (lf 3391803))) (node (node (lf 127555698213000) (lf 94563100622872) (lf 127555698213000) (lf 127555698213000)) (node (lf 133605361377491) (lf 1135009369000869946) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 1062963870664851468) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 8707773037675025088580) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 945870284245319750) (lf 1597587)) (node (lf 59927477723179) (lf 1135002771930857496) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785989) (lf 1008916275210747976) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982748884) (lf 828743699055116308) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 42333143965709) (lf 878301994438541356) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 954858784151683100) (lf 3825655833) (lf 3825655833)) (node (lf 68725718556749) (lf 9396019212) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224653533) (lf 114360349851686) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946361877) (lf 123158389456992) (lf 1946361877) (lf 1946361877)) (node (lf 98531217821735768226848834) (lf 7896026213243641315372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908965) (lf 8117233999950018412552) (lf 1908965) (lf 1908965)) (node (lf 3490065) (lf 134148203708464) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 8264979093723850162192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285601153036) (lf 954858786031042606) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 828739301008605196) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162443) (lf 120958627840056) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1220741) (lf 927848735286345744) (lf 134153975529546) (lf 1220741)) (node (lf 96218744414351) (lf 1135009369000722456) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1117010363385823308) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9002839851673342902292) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 1008913530592428078) (lf 5301739535) (lf 5301739535)) (node (lf 137451504287898) (lf 1008908577555300380) (lf 137451504287898) (lf 137451504287898)) (node (lf 778327) (lf 115455096930352) (lf 778327) (lf 778327)) (node (lf 974943) (lf 8707854085975643488294) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 981863889643962384) (lf 5838921751) (lf 5838921751)) (node (lf 8486466154191170060422) (lf 1008900880974053420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 909801896486076424) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 15570108464) (lf 3440927) (lf 3440927))) (node (node (lf 1319057) (lf 1134986279256686608) (lf 1319057) (lf 1319057)) (node (lf 8781650092566125297806) (lf 900819988549009462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 8707691942095406694412) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1062958370958917692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271621) (lf 100060054863896) (lf 134154512400466) (lf 13745036271621)) (node (lf 3691405331) (lf 963886874261880856) (lf 3691405331) (lf 3691405331)) (node (lf 67626072629275) (lf 9150593980134220103758) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410315186360) (lf 936859783100186644) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 26939175837705) (lf 981891933633462330) (lf 26939175837705) (lf 26939175837705)) (node (lf 17181376672) (lf 136347495530524) (lf 17181376672) (lf 17181376672)) (node (lf 1153045214564941984) (lf 990899676537126980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 8707746001783609655338) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 6420241635954756255760) (lf 1946378259) (lf 1946378259)) (node (lf 128107132035209) (lf 1008900882047959084) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 990906276358357000) (lf 15638257865) (lf 15638257865)) (node (lf 3178801) (lf 107764085456946) (lf 3178801) (lf 3178801))) (node (node (lf 12282290311) (lf 5100503064) (lf 12282290311) (lf 12282290311)) (node (lf 50033483997203) (lf 1135007169977909302) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332403) (lf 9002893890470824935436) (lf 8255332403) (lf 8255332403)) (node (lf 3195235) (lf 16375513148) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5033385995) (lf 138551552344088) (lf 5033385995) (lf 5033385995)) (node (lf 7852236857) (lf 1135043453861691416) (lf 7852236857) (lf 7852236857)) (node (lf 1810525) (lf 1117015860944175200) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 9003001981259928535060) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812111379) (lf 138551552344140) (lf 1812111379) (lf 1812111379)) (node (lf 97926681079912863791333380) (lf 1135030259721961500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 14764728412) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1044932977064558640) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 8264925050528321617936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173398212802) (lf 7896044228741662457902) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 81373255860236) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 1062950674377441336) (lf 3350935) (lf 3350935))) (node (node (lf 102816082665643) (lf 981879282806915096) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929188018558074372242) (lf 1116994970223247418) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389599349) (lf 127552744914956) (lf 8389599349) (lf 8389599349)) (node (lf 3441009) (lf 1062963874422947908) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 127556503011396) (lf 90119)) (node (lf 129204227498123) (lf 819750793317302296) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045651) (lf 981894675969966152) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 8707908114877520871436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624254603) (lf 109964249595932) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 927836086473162780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294605) (lf 74773166424072) (lf 51133398294605) (lf 51133398294605)) (node (lf 68726792364093) (lf 801731996492890150) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 1135020368882270286) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276696404162) (lf 7379481350381815316524) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1089999768121016514) (lf 1062970465587028060) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3211529) (lf 990893079265738800) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 7379517363785671557136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 51132458688581) (lf 9297996778346138517550) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662989) (lf 8707610877302113878028) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260741) (lf 8707746009480191049784) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 120959567364166) (lf 4630585349)) (node (lf 59927477723149) (lf 1008906378532012056) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319253) (lf 9298276015816687157320) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 990873288056373268) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743115) (lf 1008900880973791267) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622839) (lf 837769590141796380) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983196) (lf 9932890132) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153060609606910172) (lf 107763280150566) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 83418980732527781374738436) (lf 1135043458626453624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 118211393167559) (lf 9297978762848117375020) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 8707628889501600137224) (lf 2007269) (lf 2007269)) (node (lf 3408153) (lf 1098986069003108400) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 7822320286348798918672) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339946054) (lf 9150593962542034059310) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 138554371817644) (lf 9395634188) (lf 138554371817644) (lf 138554371817644)) (node (lf 3359055) (lf 9003056044246666379320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 1116999919636250640) (lf 15570960488) (lf 2617319431)) (node (lf 130853629116558) (lf 1135017065582231576) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164807) (lf 123152819290188) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 1062930883168141332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956871) (lf 927848737836482614) (lf 9731956871) (lf 9731956871)) (node (lf 68723570860061) (lf 963880277192015900) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 882806688410271800) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 8707664936990316838954) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 774698303697944592) (lf 14429905047) (lf 14429905047)) (node (lf 57729259986953) (lf 927836088755142700) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1062924286098374664) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 1098999263142838320) (lf 3227943) (lf 3227943))) (node (node (lf 417827) (lf 1008885488885170192) (lf 417827) (lf 417827)) (node (lf 123709085573265) (lf 1008906378532192310) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946225) (lf 114358605021196) (lf 62129856946225) (lf 62129856946225)) (node (lf 3244381) (lf 1098989367538040892) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9740205143287027277830) (lf 5100822552) (lf 134155183489116) (lf 9740205143287027277830)) (node (lf 133053390700723) (lf 1135023662652096536) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003542139091) (lf 1008922872280514644) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 1062963871201722388) (lf 8255332443) (lf 8255332443))) (node (node (lf 10035244966473436856328) (lf 109964249628744) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 581699) (lf 116555749425180) (lf 581699) (lf 581699)) (node (lf 876647) (lf 945866978798223434) (lf 876647) (lf 876647)) (node (lf 2105597) (lf 120957688315946) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 7600833256674315042832) (lf 6107389979) (lf 6107389979)) (node (lf 1044949476249731208) (lf 9298276000423524368428) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742795) (lf 129751499767816) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 990906279176929330) (lf 3424565) (lf 3424565))) (node (node (lf 1908903) (lf 123151744991256) (lf 1908903) (lf 1908903)) (node (lf 102158438020455122562727954) (lf 9150485882748046737466) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 8117477196528920117260) (lf 16443662515) (lf 16443662515)) (node (lf 3211625) (lf 1099005860212703292) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8707854102468317904964) (lf 1204357)) (node (lf 1053944578930204810) (lf 927837185984806936) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327135158293) (lf 1135017065582264392) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 91269397528596) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624369291) (lf 117660831105052) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730988573316399126) (lf 94565516541980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 9127583752) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 1098969576328527910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276495052932) (lf 9150368781461153497132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 936825697433911304) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 108856349261872) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 7896026197850478526480) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 9150485876150976970798) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 7231889365801174908940) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 8117477220718175928376) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 107212047613968) (lf 13960298570) (lf 9463472261)) (node (lf 15906218125) (lf 900822184887795736) (lf 15906218125) (lf 15906218125)) (node (lf 134704470204565) (lf 1008919572671742028) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 801722101559345172) (lf 16712130743) (lf 16712130743))) (node (node (lf 774698310208405636) (lf 94565516730412) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33539064487979) (lf 1008906378532012060) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218709) (lf 945847187588923430) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056887) (lf 8707773021182350671910) (lf 1056887) (lf 1056887))) (node (node (lf 116558232961156) (lf 819734300642705424) (lf 116558232961156) (lf 116558232961156)) (node (lf 118210990497927) (lf 837764096207568940) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 990866690986606600) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 1062960569982206000) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 9298059812248247402512) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 9298276001523035996206) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211051) (lf 8707664920497642422284) (lf 7584211051) (lf 7584211051)) (node (lf 3539279) (lf 990899676335603772) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 13086457880) (lf 1062970472298020956) (lf 13355786375)) (node (lf 62125695672337) (lf 7516815384) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951382) (lf 138546787516492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 7748515297854340235284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 1116999922186387510) (lf 13892706443) (lf 13892706443)) (node (lf 68723570745373) (lf 1117002666804314140) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 120952655151164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 909820588183748650) (lf 2023663) (lf 2023663))) (node (node (lf 84626873552489231146975240) (lf 79169937702928) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 128106595147973) (lf 9150539918246993887276) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 8707745983091911983112) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 936849889508655154) (lf 3195179) (lf 3195179))) (node (node (lf 15302230148) (lf 1134986279256981520) (lf 15302230148) (lf 15302230148)) (node (lf 123159329751184) (lf 8265069186607118663734) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577312605488510992432) (lf 1062926485121630220) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408225) (lf 129756331606076) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 117660831105048) (lf 9003056064037875679324) (lf 9731907717)) (node (lf 4094107699) (lf 119854284357656) (lf 4094107699) (lf 4094107699)) (node (lf 138003407855819) (lf 9298276022413756923988) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019))) (node (node (lf 114908697043081) (lf 1135017070347386952) (lf 114908697043081) (lf 114908697043081)) (node (lf 1630403) (lf 117655261069340) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 115462680338514) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 8707908131370195288106) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 8264916043329066860560) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 7822239238048180518958) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 9003056017858387312648) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 127555295051826) (lf 3506487) (lf 3506487))) (node (node (lf 1908921) (lf 783720896249823256) (lf 1908921) (lf 1908921)) (node (lf 118211795902611) (lf 1008908577555447866) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 13959790604) (lf 16846315699) (lf 16846315699)) (node (lf 3342697) (lf 936859786321412164) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597575) (lf 3244411) (lf 9003074065242245660740) (lf 1597575)) (node (lf 26941055131661) (lf 1008901980485435416) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135043605) (lf 8265105225299742343240) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 93468420816916) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 42332338626571) (lf 13087146012) (lf 42332338626571) (lf 42332338626571)) (node (lf 1107986675685179542) (lf 837765192095219740) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057741) (lf 882782499154460684) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 882796790993616934) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7748434236364146507923) (lf 119859854573658) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 43435608825863) (lf 819749695282135084) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906709733) (lf 6272559592575707807752) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 120952453562416) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 9297978747454954586128) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 1135002771931103278) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630434348) (lf 8560054939110678544396) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3342663) (lf 1062963873617641528) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 878304191582781456) (lf 120959835799626) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1008908577555300376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098995421161226388) (lf 1117009263874179148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973579) (lf 900827139535339566) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550600218) (lf 900822184887795740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295956) (lf 11409285162) (lf 138553499295956) (lf 138553499295956)) (node (lf 1007727) (lf 127554489745446) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 927820693310210064) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489772093634) (lf 9150485875051465343020) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 828737102253850632) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 134154378182704) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 1008885487811264528) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 9150422830154240180278) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 936849886958518284) (lf 7449731119) (lf 7449731119)) (node (lf 3391829) (lf 114362497417276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7305658333200028598407) (lf 95660598911000) (lf 120960372670546) (lf 7305658333200028598407)) (node (lf 1369155862660481040) (lf 113257214492696) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 51133398278219) (lf 8265105228598277226574) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 8707745989688981749780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187857) (lf 927848738104918074) (lf 1187857) (lf 1187857)) (node (lf 17248493729) (lf 119852807847964) (lf 17248493729) (lf 17248493729)) (node (lf 123709890896033) (lf 945863680263340100) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658067577) (lf 1044928579018129450) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598984) (lf 79172353622032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 128107132035269) (lf 9150548925446248644652) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860044872) (lf 111059801817096) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 11945869362) (lf 3359023) (lf 3359023))) (node (node (lf 12282355879) (lf 100059182235672) (lf 12282355879) (lf 12282355879)) (node (lf 50033618231379) (lf 1008906379606097974) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 107761535320076) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 14764703804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885787659) (lf 7516741656) (lf 2885787659) (lf 2885787659)) (node (lf 7852236851) (lf 1135030259721961496) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029675162) (lf 9150593986731289870426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 134150351650836) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233928) (lf 13087146060) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 46734412161093) (lf 1135026961187029020) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 990907373118521426) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 882803388063301680) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 6715398548333900709904) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385788735498) (lf 819750797209681966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 909828284765143096) (lf 3440955) (lf 3440955))) (node (node (lf 1400875) (lf 927836086473162776) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 9298113878533520130106) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131123) (lf 1098992667683880972) (lf 8121131123) (lf 8121131123)) (node (lf 3342701) (lf 9002920942854914785348) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 873778601320824964) (lf 3506557) (lf 13960265798) (lf 873778601320824964)) (node (lf 59926403964941) (lf 837769590141796376) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 9150593976835685220424) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 81367887380500) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 878304193461829676) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 1008901980485435420) (lf 8120639543) (lf 8120639543)) (node (lf 51132995575837) (lf 990868890211549196) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 11140562982) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46731190542357) (lf 1117015865977405536) (lf 46731190542357) (lf 46731190542357)) (node (lf 98530627489893313900199942) (lf 8043600165833586163756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 8707529810309797806088) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 909834881834975280) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 837748703044780048) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601103884) (lf 9150539919346505515054) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 76969840869388) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244363) (lf 127555697705016) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 963877532305375248) (lf 8707854105766852788298) (lf 13221666949)) (node (lf 131403384971407) (lf 109956263641112) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 1008926169741606988) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 882786895388966932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723147) (lf 107214061568046) (lf 5301723147) (lf 5301723147)) (node (lf 137451504222362) (lf 102262098051100) (lf 137451504222362) (lf 137451504222362)) (node (lf 778319) (lf 516144) (lf 778319) (lf 778319)) (node (lf 909407) (lf 9003074048749571244070) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 1008885487810838544) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 94565516804140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 114358336585736) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 15838576688) (lf 3490079) (lf 3490079))) (node (node (lf 15100813457) (lf 9150539902853831098384) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125265038) (lf 9150485880549023481910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 9002839847275296391180) (lf 16040911023) (lf 16040911023)) (node (lf 3473751) (lf 114362765885500) (lf 3473751) (lf 3473751)))) (node (node (node (lf 40133852209157) (lf 107214597963800) (lf 9003002015344788996178) (lf 40133852209157)) (node (lf 102816619585683) (lf 981901273039798296) (lf 102816619585683) (lf 102816619585683)) (node (lf 104575551798932480008470554) (lf 9298167932724164952142) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 111060607123476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10035172900632860393480) (lf 1008913531397734458) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 2097312) (lf 138546787221532) (lf 2097312) (lf 2097312)) (node (lf 1153045214564843680) (lf 1044942872669577284) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034785) (lf 108863060230186) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378251) (lf 6715389541134645952528) (lf 1946378251) (lf 1946378251)) (node (lf 1044949476249747652) (lf 9150593961442522431532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712016101) (lf 1044949471886901256) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 8707746006181656166450) (lf 3211569) (lf 3211569))) (node (node (lf 15503646887) (lf 113254932381720) (lf 15503646887) (lf 15503646887)) (node (lf 63228026183699) (lf 9298276005921082507318) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 936857583540027404) (lf 7718199347) (lf 7718199347)) (node (lf 3228003) (lf 1044956066809086012) (lf 3228003) (lf 3228003)))) (node (node (node (lf 5033517067) (lf 94560953065500) (lf 5033517067) (lf 5033517067)) (node (lf 7852204053) (lf 783720896249823260) (lf 7852204053) (lf 7852204053)) (node (lf 53332555817045) (lf 1135030259722092640) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 9003056024455457079316) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 954876383787122766) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115941660810297348) (lf 136347495825436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 15570108511) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 101159096746032) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 783705507516235792) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 981897982089117834) (lf 8043618181331607306286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1098979471933276216) (lf 3547567) (lf 3547567))) (node (node (lf 96218878664843) (lf 1008900880973791256) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206032956583854226) (lf 9298276008120105762874) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131109) (lf 129751768203276) (lf 8121131109) (lf 8121131109)) (node (lf 3457393) (lf 115461874925636) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p28161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe841d68f8906860bfc18e90e7a13a1e0286dd0db0712437a86dc3e5219e36e40428ecb0a4e3e8c28490c50fe21e04378874d09df148c275c5271f461e742ed8f5109de13ac1f2807500323e8487690d189ee4342867c5271f461e7427684eb07ca0e2c8628523219e3e82868c1fb055a09aa867c02b220643fa863c395070e439a860c4f909ee100c20590da8f3b437c1f280750a4e3e8c28485291f0a0b9487490c50fe21e043c286f10df21f6c3ce87151f1a02440438ecb1b7207142b4802b043e028c27880d70a5a433c7c483551f251fc617282f90806431a3cecf930ace0f942948f8521d20b9403a80130a4e3e8c284879d0fb60dcc1d090a51f1214b41a184f10fe207147658f7b0d0602142cc82271b71429627c84f306aa0cea3f8c2e500ea006428484f909ee1fc43fa86f10df21e743c2837505f21154201840b21a11ec627887f110261f6a271c5670b290f9e1c58f8c87cb42942938fa309f2148c0198fa1003e0f94866821301f614a47c282e50a463e8428484f909ea138c6dc82291ef63b2c34185690b261fc43fa86f10df21ec43c290c107120e4c7c68f9d070611542328f9b081617641f350c185ca430471d827702123d42271c213072e00ac87c87850df21fd487e84e287cb429427c8033003e148c7d085291f0a149c7d1850909ea43dc6dc8397005644041f280d721f21e0c37a875f03ca3a54782822504aa08cc11a820d1d9543e617290c1060238ec205810b1f350f962948f850056148c7d0839701f60b942938fa30a1243ec71d810902163d447cd85db08160c043c087830de21bd43d887e707ca10f487c84f909e60d041a1833d1f1143ee2948f850a463e841cb82e50066149c7d1850921821e0c37a87e721f643e2880c523219a3e8287bc03321ed43ee1a08072a1f307942a9852f1d2942962918fa11ef614242938fa30086013474a804f1f1214b487c90a51d9614a47c2802b1b7243ec00590f6a14b43e40278f890016149c7d184f50a52148c7c28fa1068600ac6dc8229041a08cc85280aaa1f3013c7c4800b0a4e3e8c27a85291f0a0d0c2918fa121f23b2c8808db9045208341198f7b2156429606b90a51e0944062948f850a463e840278f89068614b417380430a120e5c17e87810de21e3419083a12202440e1128f04a203148c7d083970a4e3e8c27c84f521fe159c1c08f8ca1ff14242918fa121ea43f63418f7aa1f3013474a85231f42013c7c4852d0086149c7d1850921f243ee109856903863dec78286830b9208d42c981d321121fc287cc5291f0a148c7d08569009e3e241a182e70016149c7d185091ef6087434190f5072e36e487bcf9301de02ba87ac2fd21e71664878c78521df20243fa50ed84323c12875c5291f0943161a090c4a1d30e241cb90e79f1a021c6dc50e587420eb47c4852d00920c82870cf9d08ca3e6a0e3c1c70a12176c278852f21c23a52871c639028e0a52870c1e51a723c1406e82250145434e10f90dea18b43148698f8ca18b431486ec51d1f3d431686e90c50f021bc43ce82e509e601d400d801306863e2419d83a106e6159c86fc5231f414376015802721b9431686285271f45431617285090602100c86250dd9f2634e48648db8a1b73e6c23283fea1b30eb47c950d58f3a204c3c050cf8a3a3e7c2948f8509e6006c00990cf06863e4c7c4833b075a00342948f8505ca149c7d180191f1a435418090c1080604c471d50cf8a463e842b485291f0a0b9428e8f9f05fa1e1437c87f5219d435e69c80dd1e0943563c086f10f3a01d42b6837307420f347c950d389e6006c0098f930a3a3e7c1a18f89075a0cea868c3ff1f35433e2ca90cd8b923c12865c013001a01ca864c013001a03bc03950c785ca43168608e3b21870064006812aa18314540168417060142fe31c8147089d42f60da819d099e1ce441287cc8e471fe439150bb8f3a204c38850b98c9a194436950b780760c2a85ac64921671cac3eb8810a163068c0d082470d9e0a5a857c2d3026e188c14686490ed2209440541338ce211da096c133001e04b2855c0850155166e26084de8b2f0bc485544e38b36138c2cb50ada13204a2855c57d01220e02854cf7d03c63a8a853c67b057542962e4850b04461a0c12a875f0ec21bd437c87f30fd2164c2738552a133041c08281ac8e8742643a143bd8b820ef2355c4c70b820f02354c6a90d861aaa851c053003d1d2e26383bc8e071c0c3a550a18e921e563e58794a12342443a6509f90261e7284ec6f10f19426e3c6909990261f923d0c2ed0f411ed6409874c8dfb1bf43da50978dea1f9a847c51b211d1e3e37a878ea12b14a40e750938b321e74848c8130fe11d1640a8744a11f0bb41ab830a8f431494217830e8e031c043d0508d8e8a20543a7508b8dba1912844c8130e85421e4048750a10b039c841c7d31f33200438d45ab8282051400f45a78b5613d42d34143828604fc00f461d821209a2037c06b00de007a0ffc1ff0489185e30e84f70c2d3e1e11282171db13e067c38f91072e3e027c3c39107163e1a7bcc3971f513d3e7bc90831e9e09dc7cc508384fa09bc7b54f799eaa3de41398fd0a1030d0c1a48d52a0ff1b0c10182bea0fb1b24361817308ed41ee01d830ea0f300dc0985077844e088c10e8d88a0eb41d46ff839520c941d61cb83931bf5) (ReplayFast.packedGroup 6 0x1cb639e819c8dff1ce40ce41698e5a05a2004c6ff00111bee37d80088def1bdc00446f38de60022377c6ef001113460da84b909a21f3c40d873102c2060c40c86650d1a1f34412877304f20ad28adc03f08560c3a159c2d105650ad616882b4856f0b4415b446189761182221c4bd0885111625e8444874f12fc1d343ab897e0eaa1b8c2e906e10dd6174837486df0ba41b751598972133a265c4b90995133625c84cca28b0bb48a251438986450a099c4c3026541ee176907aa24b0bb4892454185e615028abc1bb21d944062b69100a19f0bc486750db8be2436a3f3c2f10fcd429602790a48df30b4437c4fef85e23fba277c2e709dd42de17690b68fab130c3ea43c1898e0f02186c2ed06190c2e176830a88e7130c239430985da0c22187c2ed061d0c1e1768306870b0bc41c2437f85e20dfa1bec2f106f90eee26383ba8773131c1dc43bf898e0efa200c2f308010fee17983fa867b0bbc19e4453898a114a228c4c508a1113e262844e867f0bbc19f433b85de0cea19bc2ef066d0ce6177833887030bc41c0438385e20e0a1ffc2f307fd112e262844a889b131422644dd8982137223dc4c308f511de261847688eb130c23a4479898611e226dc4c109b5136626084d8a2830bbc8a050bf898a42fa847c03b211d1e8601f87a0a2ab146430a5153837a0b828a8c153229f1f44394c80f0e5145360858130a29717c414c473b8e7606728a4c02d05fd451e27e86148edb203c3b651458a420c3a8a1c17102650136026805506c5450602a8543067d44fe06880cd003d0bfe17282fea27b12bc26e513b9c4e3c5c0bb8da8a0ff05bc83f4e6b9cd6103c2058e509cd739ac20b8ffea003103c80051398dbe125482f9137836a1f640c187378efe1cda687cd0f0301134e25c84d2a26b383c74f81771b0944ce3e8880d901e203282fc4b9036a12542674deb87120e5c6f550119cfa4044206905ea2630bcc1768436a25f131431a832d08a144b68968afb09222b72896c495093e3122895c36306ce0eb419f512994a202744a1512785e215f428347558efa1d52892c041061d150608583fe8a7b150429e86d287fb0bcc08583fca24719cc15e42dd8dce0b72890c2f307f9447e29680490aaa01943f6c7ed0e1b1f2c386511d817608e288dc673057d41de2be8091041d366636b85fd0d19363629381ce9b1336246cc8d8d0432373a6ccd077042a36626c4cd891b3e08746d54f8784423e1a88cc50f0aa9445e12191158b7e16ec28342fb85ca0bea889c36706c60ecc19f5111a222401c1a38feca2230d241a290289bcf36e40a68d7c9bb30a7c5284dd39ba6379c6ec83891c05379e6e98de7070e376a887c3490a1e0bfa886c1e3052a07826f3c38d1ba737a46f383931ba5442e01e8128a2131b2c361865ca20f0e3c1c5900ea20b00ac87f51038bc6179c15d5101838a01fc0fd50ff8a260c023c4c7cb0f1143f629386148eaf00e40e74751824a060a37ac6ed0de91c6e37386a68c4b06ec37084b90b6a0b5405d82ad0f9a1f4c41288010e721d5c411871b0ffe08dc11c80e301ca17442e981f70a5e011c03b80230ad2142c0fd87530ea21f2c40486ff0fbe1d1c00484f103aa04ec312819d0d82056c33082bea1f71bb487cc1c105bd08de2da82d5049a02ec11b50f78dce0b7a876c4b90dc21342875c1bd05bd43a633686e30da543960df80b489bf1bb426f50e180fe07e286fd0df0b16163462550df967a16245b044df8982070426f50dd8a0e181c2d050db822a1002145c2d3051543662768782a1a7009c17e4261803e050c1308294a1a33fe41cb8deea19f021c1bf50cd904a1d5a863c4b909a20604862c7cf0cdf206c398466d8cde19b428350c1837a02d606480f6816302c400680b49fdf021c1c047f1a1823ff43f88feea18343041c583891be9430681983971bc53d466a58d559ac20e246aa4d0f832a038a07cc1bd01f11fd60b184628fe30e441c48dd4877b131c06a83bc8fcf021c1c147d58cea0fc423b479d9a9635841cb8d0e8f1b145c3a6c5730b491c1e3eb87d48df319a40b382b48deb070417046f18be20454134465f8192196e0de80f48b231784283862b0c3113be298804b064513b640a870689d700dc094407580ea43721f2c1bf0dda0f242cd41c78cbe1b1432d40758a463e842938fa307ca34e42948f850692071c03a8f8d0712159c174850905fa1e0c37a87e70f0a1be43fa90cd0a1215642fe8590838f009c875407580ea13e427a81c705ce3e2486c8380838f071c87544e98f76209439241c78a4e3e8c03a83e51a720d240e387810de21e3427c84f5070243947c941c78a1213e427a82ff0822102c870838280eb0f9469c85271f46142400c80871b72008c2948f8505ca0d2403a87f105fe431c8608f9c80eb437c3c286f90e2a1e0437887db0e9a0f9469c85291f0a0b940438db90046024476590d3038a01d400c85271f4643a42b490d1038e3d421f2d0eb0a4e3e8c3ce84ed07ca14242748f9d0822431c86282f90f021bc43a684eb1b7202142778eca89d71e7427685271f4613a47ce84110a120f9486390c505f21e04378874d219e148c7c684eb01223b2a274c5271f461e742ec8f9b07ca006427c84f721b63e3404390c108ca36e4200802b087a3e4c2938fa30bb23e6c23284ed09d2142427c84f506fa)) (q (ReplayFast.packedGroup 6 0x3fcc1cb903e821f044c08781aca4970fcc2595249a07637fc1c59008a48f16342c48b6695ef125c24c848115ed49161f5844aa0eb41d48025243892e12642488aeaa4831b7c8ccc1b9233148fe00580130165473e03091cea3cf08342dc91e6a47b170406a83bea40f04f4903523b810a48da91cc07101ed48de2ba820ca2eb19a48ba52358bce1862919c0bd036646a4918d08301c541f6361907ca32306ec8c880e4a45f0fac22750bd897204e485e84d281b7058416881b301b605fc06c80dd0e5a1ca40a740db8e661cbc39486ff01b6053a90dd21b02da0992916c51f0c29075602381d4a4131704904521b8de2486c133522b8dda1372914c1830326053a913c11d0362060a912c1b52351488e331868ea44309342e8521f8e561dba8bcd179031147fe8ff8182a43b487457d84a31891487624d849715b9486e2f78476827f04fc14852198752485e3d587d2a42b096c37c51b1849a46c2909c14708a1484687f868ca20f1b6c883520fa27e091a906c2f305e211d2905c25b1de9482606a8246a40f189c1455205802a04a2901c603024a39f2393c72702fd201636c81b30b16026c402519fa33e1ea2900c2a505c21b1436391f8a3ff1cd43bc51fd8b6a07443fa482182c219944108184a20b056438c80de904f162c12786db22ae44143e986b7104d134624d84d0a3f7425c3a051a383ae090c12086cf234547e60eb8247234706ac14b507d82e6468c83e51f787d642fa8fac1fd223b035488e415d81461c5c3c5411b823605728f9c29d233547c684b8782a3df01640e8854703e947b687f9158a3d706a407b51e9806a0c228f3c57d0e9547260da811f2392417a8f2c2f71ff1478e084812ea3c313d4280861884bf080c12f51df8066148c0e751dd8f7a1f428edc42702651f0e3e187cea34b02f4071517ba2f607f416f819f034646928ecc1a305bd475e0d182d8a3ab1eec8e9c7cd09a5097e12f801ea3a31c1c8ac42b782c20b1c15b51cf826e055a8e6c1bd21ed472e26991c9a29e05628ddc5b501761f343e990cd1f321fe411b91bb01c5471e36286cb0d4d471638b87f6a3870e2c79251c18c621b4a8dfc36b0b6f16dc1d451bd8cee0af42f5c5eb0da546ee10f85d0a37300f40e751b78d8e091a8dac57b042146ce33d82bea36316d43e687d3219a1fe411b85d103ee160411851af8ce212ac35351ad817616d440251ab845a02c28d4c49b234f1b6c8ac517b83fa1b0c36382bf035245ea312c24d0c4946968bd86cd057d0ade33282b6a3471bc415e51a18f361f7a8cfc7bd0889467603080e48e27425c389515fa2be17428cdc1bb00c24666269914f02ad4416370910522ad1fce84b87f2a32f090412385bb041d1c663948718a32b06148c9c66f0f9e13328c8d08309a5463e334836b08c546360a182968e3f1c7c071518b8cfa11ea0aec15d030546260da824f0136455c8b487d3032a3e6407151878152029c00f518588f611e41f584b6a3070c4c8c0c627027a11128bfc00f04d145f601b80aca2f707f412251798e661ca40a9473b8cde1cea410c68f0e6f1cdc410517782ce19a415b517582ce118a8b9c543067945a60da9168a2e305cc33e84788bab1b3c22845cf8baa1ac42e7516f836a45628b6c70709a545ae0648244a2d3455c8628184a2cf05840c25165830a43148ac516380961bbc3c047278cde1c9a8b0c3c9037e166a8afd12b09a54576189834aa27b4564895c7071005447e38f80e4a23b1704122510f8dfa1e1a883d159220b1a3c87fc7e30f9d43d68ab90e1a106039286ec7890e71434e3aa873ca18f02ec07250bd8dfe1f32842c1bb013e42148ac400980121ce2857c19d0fbd201607185d10e3f1c7c402482b864e1142414c0cd0481209e3fc85d08ef71dec3ec4825822a17c4135482385e244aa40dc51f21b9206625c90bc902f0b9487a4815868e447a409c1b5218d133e36f84ce901f0a848574809898244f2403c391220d20061cb91048fff009c88747f585aa44723ebc2e521fd1f2e17290d28f5b15b4870477f89761fd20fdc1c503f507e60e281f886ef0ba41bb431d85ce0c72191c2e706450a36169828c83ab070c0ea41d38386074a11cc2d504710dce1748372851f0b4c147428985a60a22143c2d3050d08ee16a823a85fb0b9417e42f985ca0be2180c2e506010c7e173831e86430b9c190432585ce0c921f0c2eb07c10fa617583e887c70bac1f1445f8976117a231c4bb08c50ea625f83a88e631dfc398477b8efe1dea3b8c77f0ee11c7e3bf871e833b1f5c0ce47358fae1cd23cdc7d70f591c763eb871c8efb1f5c3cd472b8fae1caa3b2c77d0ec91c5e3be87168e1f1df438740098f9600223fcc8010ffd1eae40087aa8eb320043ac47b9901e1ee23b3c80f0ecd1ef640787bc8fc7206c40c47c390361f0a3dbc81b0f6d1e9640d87a48eeb206c3ba47db904a1f6a37fc8250dfd1f0641287c08f7720943dd47a7904a1e9a3b9c8250ee51da641287688fc31fe440347c98ff21f22335c8090cd505a640481688f8f20243e3479f90121e7a3b0c8090ec11c5640487148ebf20543af473f90261cfa377c8130ddd1b0641486c08fbf20ac36047dd904e1b023edc8230d8119ae40b866a89e31f7c27847418fba13c239fc7db09e11cf63f184f08e731f84278419d8e7e0672398c7410339) (ReplayFast.packedGroup 6 0x3ef41d990a4a71f159c40b538d859a2a3a9c5c02706924cec96ec0470f021e2c3c190890e1e425c96e5389a712088c1108df4a713371c1128fcea70f4e1c11182151dc94e1e7e782191da1080688a8200a39706e48e550bd837242f28d6c24d235946ee12791ba84c3141413048178a26205a197c631065d18162888604a69f00b49a752af8a164aba929c6d924a5473e0db91cea407128490144d1858613429b8c53326e14db60da936ca46306ec9185361890a4d8298fc02b263d4d6e287935aa37f030c8df518f82ce463a267c4b9099d4e1610f93848bdf18c42f75273858e49ca404c6e51011200617288008fff0b943ff47ad838a1eb291dc22d247515062138540a677143c99d538580ee15a40fc538388ca0e0a8cbd19704110cbe28285ab003e0cbc2285099a13204c2909c6392425146e29985350da50d6e28d835aa703188c145537f83fa4c329bec085010209129bdd159242e0eaa9bcc6e10b12498c91253778032003c07880aca6eb13fc27c8562a6e7014c19c53718ade145c28350238a760cea7f5c051035935467988d5b01ba37ba6a5c411082e39e26a4cd491a96408c1a38ffa9a9735446a54d499fd635446a44feba0463faa9b7c52f03a5408e1a48345204535466af83431aa1131e26380cb03594db6242915890df21bc2834fa99f520e4c1c48fc29f533ebc1c68fa895d327ac0918ae8a6d706dc0dc89c8a6d316e42835231849a02ec9189156a6cf02f42d983aaa4570704915420f810a083a9b2c6e30ca94d8e2409156a6c3058c9ae535f836a060a9aec1b50309499636f924ea3ab1b7c0dc91d524c94d6e1a19148a6b3115c1c78ad6a6af08b405753558bca10029a9c5e70c294d4692787bb10154ace01292b2a69f103498f472189da1c829a6d0890e094d2e0e28215046a1eb29a4c08504194d1e3878796a68b148485b5343a5aa442a2a8d1fb0aa131ee2408c7aa683035c1e746058d02181299fc60118d94b8e11a92e2a67b00640945125821204a2364c5292249069636481a505bd4cee1a487caa67314bc02381d2a2330d2488c53378aea083a1efc6ef07be1cfa99acadd090a31228c8c0bd2321451601f9144a66715d42d15331855e4402997c10904d54cb61158d8ca657149c994c033039d4c9e34f84b2a64b012c29883208df71bf437d5323a2661922962c4f325894c86290915aa63f0e2c180444186b24a6a1c2c0910afa0e1221fc5e704d50306220843f074a0e8c85740bf817e0304377531d8a4e1d5a98dc29704cd363601e8d8c94bb131452e53198dc2455c895d12b0ba54c5e11a81d2a62b1f843f553138212442a86dc2f321b54b762a992dd00c54c4629191b8a61f15cc1be530d8cfa05cc15f517380aa45ca985d1330c8947c68f88552a613012c0e953078eea0ad2982c53706754c0e95583e0a60319c423952ff8aea169297ec57307014bee2be8382a5f301e41c880a2a5db01e42b392eca5ef14b41a3804906414bd633986a2a5e714bc0ea473d8e061cf2978c52d068e1552977c3c706751d163a286f2a5db0e441b952eb872e0bf2974c08f01220afa928c63924a14b9e27a84f3075a0cec972c0130701424e03c85670722424c1b952e383a609543b0c7610e8d4b8600c80b2a5bf1a7c28f861aa5bb09340e952db86a6158a96cd08903a54b5e2b48594a54f00bc95352d5801e006405652d38a2e158a129c23504a54b4603187ed0aa54b3e3f28552a59b14b42a952cb804e0bfc86c8062a5931e5439c5119804e1e2c3c1870f212e01941509118a58f008c95c52c589f616a2961c76d0e594b0627d85a0a57f04e492792bda166054a95dc5731fdd4ae606e8062a56f140430a52b58bca042c2139120a56701240a68064a56315f40488210a55f17242a952ad8ada0dca8b6c4fb07011dbe8b6876ea5571bf43c952a98a8601540f052a780e64a9600980aca5470eb42cb431d8a5a0c72950c4650fcd4a7e292842920f54a762b985a0a53700d418552998a1617242ca52978bce099a94ac523045e1d5a949c42d02590c8e1a3852d00920c8a948c3430a5a4462947c53706794a36213914c86b700d41ad830aa51700d418745418bca1502910c5b524414a2616886650fb517be1fb84528bd717bc2f542898c46096c14f8288a50f199434741ff803e44fc0ff52858c16184c88a4201848a091c10081db0a0d4a0e0d1874aa50315d42d045b7818616da93fc621027211128d4c4830cc61b6c0da91a9059a484290cc1bb017a486426946b1817a1efc3dd87ab0f9a0eac358926aa14706b408790a2a4fb06e493dc1530e521f44269527982e619f423b52778dc6183c32c46e98dd2196293ac1b900c2472a0afc0c5018e007a04cc09902be0612939c1610cca0ad2938c1c109b549be240836b206149b60d987cd0fa61bfc7cc817501bd46960dd91a4a4d706ec26952698c4e04f41465267837a49861559260a4cb04e431084428eef1db43bb482189462082931d0ff0d21498637582e090430b1c410525f8fa21f4c40687f90c921aec2e6477189a6495c3b887d8a4bb16ac228525b810a02ca92cc6230542190a92ad25521be2d7281fc2a1207d495e15081370c460a3292ad0df18fe163c62352538b161a42928c14708a5493e3108644a49b0c4c8145241826e04e458e503f826e49027f9cdd3100e))) (q (q (ReplayFast.packedGroup 6 0x489486287d10f9e0374394866f24514e4e0c98182a18b126c91290c503114e462e48642a71b17f408e8e4889a31b6c26840d186760344120538b80020bf29c4d33f049e4cba037c16b00dd4e1e5d5824913994cfe99f82a3053e24ba99fc995053a250a997d32f05460a7c514532f97b60a7453c52f3895248aa974c087015d00d601a8072a1b3436403450b58c4642d48e747438a5e4ce43a185528d431b3436386a0a5131804840c1231ced1bde09c813717a505a62fe930b09a503f62fe933e80fb35948408d4c80b717f436b80bd097e06dc322881110161cac3cd819d25121f6c0a98157075203f403e8663023a048402d81690ded4b3e8bc8ab0a4b32be4633920318fd47ee4c99179837245e28f3c13723e545e631181370dbe134c3e8915d8e521db4406938102a609e432250afa08e172482450a98dc2153c69e4e7f9caa352c73f4e818246180473f85c91d0106fe0df83caa14b1b5c2fe8644a10f188c09b90aea0ef1b7c82ac1b909a541061e280f69ffb202409647958e921e54277476183a61d841284fe7925609344f74fc7960a09344af47998626457422287bb0f313d8e36f8d3c9ebf41ac73982791edd3b3e08e927a9d7f134c09191509d5f054c0c9817e9d530a8c5004e93835603d2704c7ed00c51a8625786a09b8b17041e74daf8c7e41b26b7c9731ab30934587466b8ad613c633584f09a9f2d442fe8b4e9a8b011c9654829836245e21dbc6c70d9e19520e6c6c7076e20a40e682da9a7b4c8c26947fd828e1dbe0eb82968b97048c54441cd8a4e07322a8c6230c91083e0138550839b13dc27a851d039a089411182191b9a3b5c04287fd041d154603190d90f95073636686c70d460a6c0e6938d0b9615443418277055643ec16f82a516ce28145b081af164e04dc3b793808aa3172c3638551055643ec16f82a516ce28145b081af164e4964588d13309a515460f6851d1ade073436382df037a02c470480dd0aa107360e681ed03c614743638fe71a8a0aac16f81a3037a2c445b285fd16c52c466a78975049a03745888dcd1a7a09026a7c58912ca03740588dcc9a7b13d475f820e90530edc28e90688ffb1b3436382df054a067c0de80ab22fe0af23a3c6dd0c461cf62e68649101a1ff22c2c0c90481154616689468a131f4c3fc85cc876f1b1c16d8747076e088c11284f50d9a14a40f181ed039a15442848585273e3afc2fccdc5071237022c2d3ad271114263a383b70a52078c0f681cd0aa2088c11285091d7e4e622a8c2190446089427a85511a9e20a42c283891b8a083c767458589ea15442849399041e348c9c58e828aa33b341078dc0876f172445688af167e13d428486cd0d8e14a429381e303da4e343518b650b0a154469e85f925d24e7c1c0873d0b820edc8f345f98a12172459f88af115a1b3436386a316ca16142a88d3d105235622a8cfb31d2e17e42fe852f0aa134f62c283891d3634f47e3852f069217e48fd92ae9ab313d4284873d041e41dc3f8473d8b0a172445688af1a7e3a747e88ed1008e14bc2fc82350e7a4dba3a3c5270e8e1b3436386a3053613d4284852903c607b40e68d591b5e4e7c75f8e9304424e5c6c38ddb1a26093c12593a09d273ec484393949bd30e2c6e74daf8a523f3c9cb824f04963ff46b093a11d6535660f681e30a520a6c27a8d4f1ab2088410a9397049e092c6d7820f1b0e376c9d08d129b5f3a1476e93a11a4d356629484f50a123ec485493951a8e4e8c852852f1db208d496793909a9f4e1c10793888e8f13d436686c70a52149c0f181ed039a1a8c3a38e931d523abc9cf8ebf1b5e353c6b88d591a260e2c9d44daf839a14a429381e303da1d1c9c68e931d521b3436386a31d5e3afc27a939f1b5e405c13b82811ebe4c4c72b4daf808e13dc9c983491d8e09dc1408de9071636bc6bf861d02120a14979812f0e92100c3c487fe9bd313dc2848de91ec6398406e861d25960aa4301860116cd3bc60cf81a901e93b1e80b90410716382a75fc6cd27593abe27a850920aa35847fe804706923abc6fa80f901ba4e9c4ba4eafa74a4eaa754c6cd0d8e1a8c27b8ea91d5e20a475f8ef11d8e4e741c5901704ee0a047af932f1cad4e767058277050236bc9978d7e9de335c413b82811a6a4cbc68f482989ea13cc1d790770b8620a41c04ec789ee13d4107939d1d7e4ebc778827705023b1c9978e18a75f08d49a5908d26713afe820827705023d8c9978e609d5f415413b82811ed24cbc7334ea996860b0c5944e938d9a1b1c35184f709ea3acc75f8ea927523a4c9cf8eaf0716361c9d6d25b27570afc0b780b29d2709dc1408e93265e38429d4cb430bfa0aac5a04747839a07b4294829b0a123ec485493951a8e1d1c7e753a78c064b2a3a3c4f50e8e3b649d1939f1f8a0e2c6e793a5810a0834057823301ae4e829d1c20f20ee421e6e7838b1f891d1e11a939127421d1c06b80dd210e373c3d680af010e3f12967d3a12112093c96753a1804e0d240239339269a018a9cfc6cd075e4ba41c0539d875e3fba852c349068642946a3539b89ce4a629cccdc11b064e2c686539785960b2458053959f6242a49c58d46a3e347c417e538d8d9a1b1c29386a327194e2e297938aa71b4e345b25393808e009c1a4933b0f021e2c844870f267209340315391a6724dbc6a3804b214b) (ReplayFast.packedGroup 6 0x1ff414d91790dc206e4920927b09a61f444068b1d249e0a042ee47fd854a48040eb90b0856317042df81cd0d9e0ac493082ab034216143eac4510f5f0cec00581ce8b0b1b1c36784598ac21972158c2b10d9e1ff436381cd0b0a280c5af8b250dc2511409b829d169e06e475f42b18c7a1b3c3fe86c70b8222cc22c89ff168a2c84a0382b10c9743ac4b742b18c4604dc16984bf0dba1b342d680bd036e4d9c3d487af0f561db439886c12702056c15882592851116645981cd0b0a1b3c3fe86c70b8243ac25c86dd0b5a1b3c32583ed089e04d40d38b1913ee27c449582d30c4606ec05e936726f61ebc3d5847d0e621b043ea845913f9192e36e8b1913ee27e449593f10c952c6636e81b909a61f443e6880d0f4e2c648e582a124af1dc481f91ef0aa1472e58c829b22f12c664af9367163122ce36e81cd0b0a1b3c3fe843d04660c443ca88b313fe2c84a0394410c46495c5a5876910164f32459c43d04661e5418881cd0b0a1b3ca2086dd0d9e1ff421e86c70b8208cc2d688b301ae454c128829b0eba427484491cb13ee27c44fc86012875472e3b881b9283a2c6c3e88601024620343238323239522ce36787fd0d8e0b6c36e829b116627c44fc86230c96180498548b38dba1dc44af8b1b282a2a022c2c6cf0ffa10f436385bb0b7e170411988ab28aa1b84459945728a606e40e88795283a1f343d393672886454c283801127721614038925b0cbd515e42a8506916722cc28354559146141a455c8ab0a0d514e88a88550ee222723fec2a50ff9512e313813d0d9a1b3c3de876d289545460dc811f22a2417a8eac13923aa493c207927a82cf19a40b38460a8a301641e590c08f7718843dd880b0c91513e3008646a2230c1c888544d867e0d8a2e5c5cb13f204944e9544b8886481c1ea82590be551262f286188c974f4c82f81b913a5191e32586af0c8d511e36386cf288b0fb422781a105bd510e4188506a8830fb4225543f839a1692a1ec3ed217d50e636d9438a84f1b7c3008491284d50ee36f86230c8a204440587070f361da4269818f031a0eac984828ca873125c26554378fa21f3c40687e30c8a1ad46cc54358732375aa19c0890419305661386011829487e3008c508517487c1455431a08e3fe41a1901ea85f06e409b9416a33f04f48cf542d8d1a1cdc0c151eda3da4a1aa15cb9522f22db28cfc3130c4e467aa14c2bd1659509e98584caa84b209421b52bda57a1912a10c2a3037245e44a594211311508e14d82a50c8a188c497542181421264a08541f8b1e128c0c387370d21431608e90c4a20b06dc04d811d2209507636f84d2a83743ec4ff541985360b6a8c9c19323260602a0bd1510999505624a81b705461b7ca08941381ba4722a08c11d05461b7c9ed927aa81f06dc08e809d2189503608e82cd244a126c3e887cf0e5219bc0a8819326bd431616690c4a4c71b7c2fe9262a817282c3a38a06a4c7126c91282cd24c52b9e08e812315cd172e08e85caa8132c8c81f8b62a80f2d7c1508b20a80b0a748bc5403a3f6262e36f917915620b240bf466b837216b44c545dda2f2257c540817f8372134c3e7866f023a49ec8e5819301ba05fa02dc11d017a12fc311813705a60a8c36e81530e7a016c39285490ed21e9c37f87db27020ea415881630bba19aaa00c6e10b5a262c4ac9401132944de89b915893171b848bc894b1316134c9e3811d05921f343e7927b23961e9c3378197032604e41d5817f00464ff2a00c1371d9d4ffe9c38b62a7ef4fdc5ae4aad95ca45e455653fd80920c8c9a3d34700c54fee36393f9854a0b6a9fbc9c704922e929fac5fd0d214fce08e91ca8e8f153c3a353f1a42e4d9a9f7c11d02a5073629181cca6d74dac4b98b5f164a2d2454884b90dc2134c1698137017a1f44936872902a135be6b793ed8496093c4c04fc79f8e092c1278976a7d74fac127824d16154fae4be824b12dd1e563ca9308a78b4f1459253e992e62d7c592806127894f9e08e8ae8a7cb1b6c2499158a7c7067c23b519fa33e0eaa0abc31327aa055c3df818f0f560eaa9f0c2592245055e09c93d509d2055a9e3c1b9278d4f7e7288e5b068639ca9eec54f208d4f5609c93d4a7b7064c4095167826e4e02379c06309db13b437942c5836a0b148b353d9893231329ebc6df0ee11c9e09b811d0e4d4f56189862108891dc60dc8770a7a71b8426953d1826e054a9e7c6e109951c9e0d8872702a51cf636e873ca79b1804322407da22201f2407c54f101d4f2e0248e0925994f2631182a10c914f1e370850909a54eb626987d10f9a1db43d383ab275a2d226b2cd650b92359a859d0b302ad4f1609b8f818dc246626d9cf811b7a36cc1c48db4a7871b1c8a953c1a03e0d147fc53bf8a620c929dec3890fad4eee0b9816b07fd4ee614d8b3324ce0a944f98b3722f22c529dbc6df276b055c8598644a76743ec5ae53b1828e0a5a6c8cd0b1b220d1c6cb53ada4ae2c629d5c6c705b54ea687d83d0a74f43ec1e9480f8dba203a9d2c25b12c14e8e58c8b1d06264d9a9cfc6cd0d8e1a9a9ceceef1a4e0d2476e5083a106037a984c53126114e668348dfd072e401a0dfc0f5037e03e29c8c10f07fd062636390ea830f061c0c5818882b317f436c87330e6a203440f8d990d221ad49c8415582b206340aa5397824a44e29cac1b30936)) (q (ReplayFast.packedGroup 6 0x23348bc88789633093c41a917910590c6623e8438808b0c64022496b89fa14042e1473783061cdc6cc4045a1f60112458c1370c464af2022c18900891ac636d811d0d611f760d580f68fab06e4a0e91330fb901163ea804516c522be16080da8fab1f540228b5c8fab1f549d547dd8dbe495a1f6c3ed089d1f563ea87dc915b067c16f47dd808a28023eac045151e0a6c36f811d054a1f540dc91590fa21f3c394866f02aa054c0c98137030203744af47d5808a1efe24c8b3e8f570374a0647a9894250b23ccc12d1c751d4636b87508ee3069c099476384b61f443e6876d0ee60a2411a82b28ea306d42a5474182c20b043a8472d825a390a022c18900891ba608f92bc8d63126c2dd46af8ade168a350d1330c8d17fe36686c7062d152e166854a8b7706c48ac87d10f9e1ca4337939302a5152e24d85fd286e4562299c1b9023a060c0c99416874f49cc163816123fd0db62998562862f1a8c12ac56f0b49055e1529152808b1b1c15890fb008a35bc3638fe727d602fea0293f91f8d016e2de9368808b0734119804500b6035c12a875d0ebe422405f9267116244542eb85c1168e16ec2df85ad0d9e2d8c0ab8b5d0efa2cd42d28b3f0d422d9436b831716aa280418988af115a1f549ea87630f7e15342a587ab0e820db41d3415794022d8c36f88b1222a06e40ab8b550ffa2c8c15086ae82af06e45b186df11624454119943d164604dc1508623233217fc3b840bf80b6499c022805b039a02fc5008b63169a2d542e08b470b7e16b43588b5d0faa1df459a8563066e44440ab46b1827218840dc86df0ffa2c8c150864a817f01145008045169a07342dd85bf0d9e4ecc05f8b628bff4ce469e40bf8dbe06e405f8b23026e0a84311864a80b701140e6805b0bfe2802357c4d30e561f422ffc971116244542e08b470b7e1b1c36786af16ba17fc5b18609163a1ba432a8b550552151c2b0813916462cd431380610f3117fe3578b5d12e206dc2e08b47017a12fc45891150b7616b43ea85ff16aa04e43108a8f0b4a2cfc05886a1013a326c5b286d70ffa128c5918dfb0e5612a43d4872d0fba2d6422e83a88bff17045a384bf0d8e16b436785ff07da113c591844b03420b4c311831109ba20242548b6516b20eac36b866323411abe4b881b7116244542e08b470b7e1b1c2d686cf12d6182458e8b5502721abc58c8b348d5f02f418986b1075611143d386af23a52c7630486c70d9e0c5c58cc5610ca925ae4b881b7116244545b186df283a1f444b58b550ffa2c8c150872a92d717045a38971017a16b40db8b63283a1f343d383ab062222c488a86cf2881016e87d805a8f2b2044405879b0ed20eac3ca828c8fab0a6c37a405b808a2d340e6896b0b82016c59a83d10faa2cfa4fbc495023e13348a7815092d72d745a688b1222a28042e08b4712e202f42d68b6303761b7c26987cd0f4e0eac3e8880d0d9e25ac5aa8ea923a925ae5b186df12e208cc21e85ff164650243b880610f2922ce7e28de91f6122a6008801b0165229e7288e5b068a346a3eac30723c91eee73a85c91ce51ebe0e09260808b43ec02246a1a50a1a823bec3c900e243923b1c7bb27a91d867d08f85072e36e2395c80d289617d4927464b8246180495e45ff83ae051c8a590be8b0b04dc0dc829d1d9d02fe0eb80be869717d4322431787da0976227844b028a0cea128c2f305de112a05fc147053242fc02fc2f30be2141a022c5bf0b8207342d686cf0ffa01141a08317168a2c8402f926724c225bc0d080bd0f5e11448cf8b5280bf27fc5908137114e22a41198b5f280e153c36e880f0aa22044405872b0efa1e6c3b491cf270209443ae9089261209741d5834b00be02fa18bc04506821ff42df85c1039a16b418b926724c206843d7858513ee27c449580bd0baa467c4fd4585a4c206bc93386e109a61f443e687bd0f4e16142ff896712be460c4b545ffa4821b848cd829d2745161693081a10ba90c6e14e895e862f01141a086c70b7e17040e68563062e0cdc18d89f7140627ec2a7924c86370d043fe92410636454c1e89047203e153c1a3936a86371b841a0829b23363e04a288584862f16fc0e6804506821b843fe86c70b8208cc2d686cf0bba0a6c18d89f7140627c42a786230aa234f4408880b031e06340dd879b0ed20eac1468317062a1d822eec2e103421f5218dc3410ac61ff414d831b21d616164b9917912bd0c6e14d834101ae01841e893e90a9e07b46af4045808a0c6636382b185560b6a02dc2ab0b09011615885c10ffa1b1c02289ff168a2c845a98b5f280e490432589ff0b5a06dc36e88a711522a3408e92bf02a617fc395805b102217242a84045856217043fe86c7046616b425c86e1008a2d5c5018b49164a04e40dc82d30c4e134c3e887cd0f7a1db43ed8443088a0f5418d83190bba25cc3b09153053649a22eec4b90d9a16b405e92190dfe0da422e815b08f62d6a022c6e1056217043fe86c70b7616fc11981cd0b5a177406b915304a20a6c3ae876321121c3402289f713e2515c4fd943b0bea512c3e893d3036a274a022c1b92482466493d802500c6011402480472759177637082b10b821ff42ee84b90d9a16b44fb89f1125627ec169813d0c4606ec05e84d324321f443e683690f7a1f6c37f844308ba056c1ea847b13f9177615886c705b6) (ReplayFast.packedGroup 6 0x4f3636686c7045e1a8a507c6c713aa1b3c24c91570f9a1e9c16f81a108a220ac1889367141d4f068bc81bb09922a54a0884991b094efe2c492628a9706e436f854b22f2265a9dcc59f0a0d4ede3f186888cd71b1c16d82a509924dac57f811d09924dac9ec81b9099a19aca0b5083a106456258ec6df16394eb61939212a75717f432353a3822a0ffa9cac04b277d4e4e2fe860113814dee23e871aa39f4c8c12691cea6474c8c54f536b849a2e9c5518b1916f13abe0d8811d1d5d4da612d9272a6472dd45a38ba8a6172e9c1268c7ca54b308c1268b8ea4f7272c49f8991168e255292ec6cd0d8e1a8a92dca79143609344a15257942e29cc126893e941724cc521824d1415493608584309b0b50ac5c94d25879e0d82690cd8501ba349411a8d209b0b361411a8d94a4830b0c55b520785461ac28ffc00b254947ee0be895aa3db179487e51eb86864b328f2c4d114750e9e12d83a6a3ab126c8f64fc784b6126c7e351d38a3e16828e7caf918fe2d1c5eb406f82de01ba8d0c1ed03ca0a5a21fc43f284931ee63d91a0a39706e49db51a1a43a320263dd21d18a2487463d519f9b923f048cdc38b1f59466608e8e42a3073f3c2e48fcca2cb0e2c72b4d61a2ca11ea6afcd5f0b923582858c5e704d10eee06583ba95d342c4574516588f20fcc25b515d818e015a8a8cfa10b923e7a8a5c52d255d44e601180251af9407e15187509ab7356c80f8347208d2bce24c848115e5444e25b84b3083a11ea888cfd91f5a0d246a05105898e0f2a872d3c11ab53dfe6ad8ff90692411a2ddc6e10b753d4e29d83369d2706847494f4d84ea3d4a71ccf7f1c7209e47a650b1a7ce04945324e5d8c0217f45334e4d9cba399c1c48e4ca0831b34363860b0d453f9e128925c97ab04e45ea47dd83421f727e3c11d074d3e1e889853b06c53afe0848ebe86db145c1b64ebf9d7e057a7c0c4a3091e30fa767c513041d3afe28282689d5315dc1c04de98bce43f26c4c083010206b26b7c051067534f612d920699371d8c2694c73811a06b25adc13d16b5318624c8a4e98b7067c8f540bf831202fa22ec2a108b917fe31f9066862f125c8ac40bf808a02fc18b82490496250218bc317017e24b4022824f143102fe05f83170bfe4ffa5fec495282d17fe87d85fe968f04740d886d70bfa22c23eac499131117fe5a380450bfe092405f8317239a1f525edc0cb00e241023ead3f70dbe255c0d881cd0d8e4fe43ea47378cc6123c0b18736968f2d1c05f83170d8e43ac9fb4b47968e17fc05f86c721d601141248956968f17fc0c48b4696b712140b1881896af02547784b47808a092405f86df0372273c151854a8bff02fc18b8ba5017e0c5c5508317017e2d1c9fd86df037207349978b77023a22c42fa85fe969312648b24b47854602fc18b8aa1174a1d445d649c78b1a39d205fc3170d8e43ac6b780bf21f64faa05fc6c7017d19ae3e781930cde06022eec2511221175e09c86210aa30a8c32543ab839a095218bc6c721d60c5c1d5855121f629ca2a8c3170756011412790fb127d0c5e1d583170aa243ec63e45518d8e43ac022824f062e0eac87d89c8862f1b1c875831688bb1b5c2a8431788ba0eac3fe85d721f60a8c2e08045039a1b34363891d15f2316c4e38bd7222a047416484bf026e036c5fc82df033e448c2f383168baf11741d590fb008a2be463f89c7023a0b2436b85fd0136507c62345518362047c2a6c5fb116113c6257922a88bb1b1c87580450ffa4e241d590fb0dba011412781cd132225540d8811d116217d42fe85ff13950eae36390eb168e01141d58a79049e250a1d5c66b0b822d1c0e684b90b7e1b1c2d686cf0dbe2d2443c8941148621dc52b8875222a06ec05e85d709a648643fe87d10f9a1f64514876d101a1e9c1698623233e0eac3ed8a6906220c542b585dd08a20a6c09a855127021914398854d04b617f422e84f096931704264866b07a22d1c0e6836d008a093c9ee8932968f2d1c3358b490d8e43ac2e08c61184607342df80450d8e16b436789cd0ffa018405e8bdb233e31cc2ee829b220a2bfa5a4c6c721d62d1c3fe8045049e1e525a3c189008a2d1c3fe938928052d1e022824f0ffa50825a2cf871b112c663708584932b45440c9811f227119ae0c4866a8fab264c150811d132a22c2335c66b27551cae15087d48cd72c6425c8045039a1b1c14d87fd0cd61cac4e68bdb14f204dc57f82c9023a036c9ca8bfd19060b7c0cf91230bce17fa395c66b0ffa0a6c39591fb128126562fa85fd0bfe273a4c5c1370c464572395c66b0ffa0a6c58c85c1131628a452b80bd0c461b7c2d686cf24d61f443e6880d0e561e9c3228a6907561804188944114c5262e022829b131519ae3fe8045049e19ac4a18795932a1b842c289588cd71b84022824f0ffa0a6c58c81cd0cd624bc14d86c70f2a24ec39587d109a606bc16f4795925e188c2e0893705360d0411985ad087a1e54a1185f50bfa17fc4a2479590221c1c269818f031a1e52335c341168a06e4370824f0b8250748bc87d1131e203431086490b9219aa5a2c341288e06e412785c1283a45e43e8898d101a180432385c928012c660c48b18963b50743109322963301140e687fd222a2c7458c8b45049e23341508878968b20d4150882c96332c640224b1d9246093c4234b199632)))) (q (q (q (ReplayFast.packedGroup 6 0x104467e44a5897612e4252510f88160bfc88784bb097a17641f05427810e007a340c4bb097a102c2ec94270fad129634084a4a84f443c1f052aba5561f12a12c52906150dbe25f84bb0ace0dba18ec4bf097a0c72a11c07906e10bee016840d05f6443c3e2c4bb097a04041f141fba13e1f120b2c049063d01ee3da807b03f6059437754218dce0b6a91bc22b246d0dd62b38374a83f008c03151198a5e011c3c091192112075284ac041212947769e991dd0889507634185110b25434e0e290d2a83306f45ed54158c3e1b3c14681d1048d4bee04892fa80ab0154a0a54179bae37841a18dfca82b150c19d540b8c6a114260ac5eb04cd304e60a86030bfa304a7a2cf45121a18044934f458c0617f44854f2d9cf6395c1c38e609b533d1479683911b5117a62f685e90da5502631886d30bda114aa03cc390bfa30daa01c521061503360668244a80306c40d98934a423178c2f086d28c571f9c33d857d057d13a636d84930c06199490884ca8887047c0a984e9088518a631586290a0d4ee62ce93b8a34708ac8d144d9895e13629ffd2f921764bb29b2c6eb22a549ae307936488931b8493543f98892014c19e40698c5a1142033c3f908f50006034800100cd4fee6968f3d06923c829fbc53f0da54fce28d8562a7c33d0413b8efaa6ab10ec9aa8432976b1b745da53a3a7460ee29e0d0e5276314dc2b14ff39fe63c826b7c4fd1add464e8c98f231e8e105c71353a3867a01443a553919e460d246975381807e0c229b5c57906f94d7e2b885a2a4170b049054c618dba318299ac09504614b4602485c90a1614b41a392d0a64705e40be8e1ea61714842d052e185de4b821f6c63107d9459e15091668bdf18e49d843df828217ba175c2eb07bd030625f80c0a1470bbc8514f87930a3e1a983c3b320454b8629d8506a59f40146fd838b206d4ab699a8c428aef15dc1be52659ff20e546f7525b9bde40bc1c58ff8a4af145c2d252178a424a6a8e7c1a708ed1f1e3e38784a32b123424c8c64a327464c71584111c41464e20a84131e4d434e2b690d30f5944f6370913d0ba145e620e86c8a20b03e47788e9322091426370850922b12ff60da811f17f9170e29d83b30b85457e0dc9416a25b01fc95650d9a2864bf2859c04b00113fd611a93a09fe73d0420b8e249eef00dc210914c9ea7003c9704e6d9e523c841a28d2c9ca712640da91949ba7020c0594dbf9a7e3f341a48faa9b0b1f2c01390d88be317c49d14d619e523c841a18f3c9a77485c2db4c9b890a30c2458c2a1116131be6fa8fcf04363b92630d3d30a9e44aa5dac54f0ba52d26367853b04ba3d4a368c6d127212c46736840b1ca5284e7828f3d0c7e3d02507c6e122bd17fe2ff9062930b0bbc176836290b30bbc1768360822b045421b4857821617ca3bdd2250ef60ada414d21d225a31ba403c16d1ac11f56259843a8f5734ec06e8dbe82d31b7c0b447958bfa1e2636f8b1124c9166e363859b09ba12ac3bcc577075e0df215ad38103260ad2335c1bb0cd51d9e700839120791d8e6e98ff3100e0e641ca8ff48e7343fc6cc466b813a2d220cec25b033a1de4939456b8c2a10da2a5c19f05c114ce0dc87ab21890d2e09c90b3249d05fe36393f902fd0a0e08e81370542096c0b088af22ce1ae4983876a82ff43ec0bf4259834213720bfc6c728320a0c12c81890d8e05fc92b82df036e067c39c417f850609640bf86c705be067c0dd86df017e1b341a5822b057e14cc50c89e9145228e40b082c10ec631848ac45338b0216b4126856b28150d2e0dd8533049a27a451486230dbe134c3a887d1069629ea299ca0713aa188c36f84d30ea21f4450e834b901a0d2c92e417f84b20a0c36382df033e1b7c05f86cd0a6608ac15f9179261609349678bb5058205fa299c1bb283a1f4439486cd22f24c2c12692cf023a1d440aa815317ba037438d847d23250a0e36382db053619aa12cc1890d8e4cfc3c4825924ae255416f81b1033e496a12cc6c7031202fc99f878905be067c0d786df0d9a09644978929125a0a0c11582bf126205841608c9a85071b1c16f81af05b6062436f84d30ea21f444a2880d24ba17d4a1142598d8e0b7c0cf81af0d9a50743e7866f04b208ac15f91791296261416087d50a65096636382df035e50743e7866f0fa21d9c394819f0d9a45e44a5811d0a96054c92e871b032617d423e935f05060b0412c912313091e260c487948e73495c3c4824d0e722be23c4ca9f264620a404e8d848e73473c7bb88288ad70d0436f84b90b0216b41268a0713aa0b4c3119263143a283404e8499284e455c3e887cd0f9e1f4c40687db0f4a1fe41cf839d0b9a143c2b585490e7249945078a128e73284442c88570dbe1b3436385f50bee1a9439c84ad0f12285417f8163005a204a985c6df27822a5406e93f2a4f7027424c9082a4b7264409b8955023a49ec0a987250ed2459c12c825b22462672335c18924b619ac3cad25b139a1e544e44f77813a311a335d30b0cd64dac57f809d18993dd67ba8f7d07123dda39bc2cd0e6d2fee1668bfa90534fdc57c8bd7023a04dc41481530d661c94457876917f24f848b353f78dba093454f8b75105304dc08e86cd0d8e22c40a985f50e4a1a943b4847d22ce09dc41453f18c2e39da9f4c1b1074f04741d353d98ade16829eac1bb2839) (ReplayFast.packedGroup 6 0x3e321fbc0cb018a0e02196c2ef065a050422783f70a0d47961149348a3831e0c3c2909721de4e6c2a9420ba66e082c0448246a3631a7c94e516d8d3e474a32ec62d0cb945a60648246a25300cc039430980820c22532c62d089d1f0e0b187c286474c0c191475f883e29923a7d2f721424ce2346c5c9044a1a343a7875f04a54246011946ea0fb0eb402a4b5ba5f644741bf4b5781160ec41bf4a7d89fa13dc2b1446b88d64daa538d2e7075a0c2c005800d22da0cea0e9c23503a5299e1d6833a94cb179423283fe94bf3f8c20b8fae94bb04dc961916694b30b349fa474785421d1a2ccc21d0b32424488047c3836a121487687c308c128d627a946a8d1f418c2e490648d1b08d49c2458f88521b22262c5170b41130e11a933883fb07f453c8943049e280c8bd89eb147643ec528912902c20b0453a849922d107f68e681fc861f0694908428f898a47020fed0fb03fa29f453a943914a107f64f587cf0fc61f343b987d10eda07f41878943019209140fb8a7d21f629d436d849b056e0b3451d917b1406130c911868f14e205cc346828e8987163c528428f83fa032412381d1037a1ad43318a71098606b409a828f240228aa346ca7d03fa0c3c4a180c9048a07dc3e68773056e28ec8bd8a03059a43ec53a849b0f9e19bc346818701422942346c7cf0fc609e49298a78861f29f487d8a750db606ec51a917b1476199418787cd0f9e1dcc33787e313d6126c163816124e6060c13c868c861f29f487d8a7514f20c3c8ab4a359406093c53c4a25880604b48c949e1893e1d0243dc4f70b410fce28f85a483fb07f487d8a7483fb21ec53e830f10f629f41f98a790dc216b44f0913d22b216042c587d314063e6443d8a7d07e6170452c86c721d627ac4a181fd266a46924f0c1b513d521ee4f589e110f6280c0da83f314f216b489e858d14a121ee53c81b50dc227848ac87cf0cde0fcc2d6913d0b0221ec8bd8a3b24ba4a143a08a6493c3126452843f38992278453e83f314a212644f549e193d602fc8bd91e483fb07dc0fe877b14750fce53a89eb017e29e48e6894322f628ec0b082c1225245a2159c16105650c3e24b8a50831f05b41f9847481cf10a4292830e81c303840c780e68f6f0b4c09b873088c7456420d87b70f9d0ac68ac87c308c50a361648d9e80df01bc531418d8dd60ac2037c06f21f62982037c18d13f22784037893903661b84a3f8a2521da02548d88a1122f628d44f082c10dc20a32512c06f127206344fc89e1036651fc87692310f9e2844337917b146a0584160935c831b06345328a250f5e2982512c06f127227845128a48831b2924037893914c606344fc89e121f62984512c4990592462240ec6df16b506360c68a3522f629240378939142243ec53089e1013a12649188a628d2319cc38d418da1f6298436f806f127227840b082c103190a364f0816121f629840378939031b19ac524406f80de06f40acc2a505b101be03791cd14cd01be0de89e114c601bc4fc8159058e0b7c51a86eb031905669338a6300de27e40ac94870db2063451a92870b1229220c6d0fb14c229944f0818d0f9a48920c6d0fb14c212e48bd8a110b6a06f416f8a250c461b6433f82d30fb6198c52f84b720f905664f0881f0e0e43ec9128a6080df521c53186d9144a06f44f0886d04260b3c2c594850496284493380c914ca02fc311829f056a17f41238a3503a20564348881d0eda0a340c6819314ba06140378b56a90f278423e849b24562982a42c9e1059e19fc9338a650c2e17f478e5483808e520628783492595297609a813d14ba06b2413c2cb104d0ad616182b4a3a31b848e84c7384120224639547f93c212645245407854e18bc32e512b849a16d4370912b089146ee37091bb0891487ea038603243d21a6434801e9ff73fec1cb9052a8fb15cc1c1455f8ab6157c28350738a26143c28a9072a8f7143c28a906aa8f3412481783911bdd491e9238b630b1e320a812d0251fd951de28184f90b411d1627d84f50ac5074e3a281d2a8eb03740515473805205dc0525323a64635cc0bd8d9ea8e32b4c61c849b186550960209424a167070c859546f81ba4b420aec15d0f954096816840b20494296290929c856b0a7c12d86230cca0ad440590a4856b1da43b982b4a8db068417054598c5a112aa29c1230372054a91cc6110c12141a5e7c1bd24711ba629b83368d7b12fc25c8ae10ac212fc25c8c5318ba12f462b85f50d7a06440cc86b30dd20a6ca298bcf246a438a0b8c17128b1509e0179426a8a70a6c150945318ba18b4375865ca8a70a84a29546b8a02186aa34c1bd05b1519e2a78cfea8cb0a8c5a35463959604745205461823e329aa2fc1730cfa0af2a2eccfb081a3382945c35f25160d92a2dc525060d51660b6801ea8af50ec67e545599b6102c2088cf508ca33f2a29c56118b94cf6006933ca8a31bac2b150b5854242d226cc6e509b14a6e94d80f8a89719c423d518b82e6462aa23c6750cf2141a186c03f0619443e28a910e98bf17ec62f5445a55e32e2a21c03b2883021c0564003897e12ec001543da52a3272a1dc415194d50de015942321aa0bf23a6c74d19d10dde25f84bb00fe15b41bb542d84664aa2a15c4fb0b4907ee1b781fb09490dc610980b080071e4484e879f0f020dc400182fca84712fc25d9422a853)) (q (ReplayFast.packedGroup 6 0x748bd826b0ffa06247a3887c831305840d8811d1c6e096c46488d10cca1b5c3d44183910a226c15a8882827b06f416c80c9031204f4123414fa39a02aa09ec1e91152197a09ac4ab111502ae18980ab026a0b1444b8505003a13e4176801105e604f414d82ab1132213c09486230dba06dc09b94050c96225444684af0ad504f6162889708fa1bd444a86e122ae1f443b686f5112a04f49308899280a213a09ec6f5112a068c4278137053a50148f994151132221c3758458826b02ac3fe888281570c4c162847d29520bbc17981b3074602ac8bd813d029e06743fe88c7118612fc05e82c3023a0b440b0866503061cbc39a86ff103e04d409c8d991196233c3168452833b1ff4468414f827a02ac8bd82c529520074282828504da053c48388e5097e22420a7c137036611f417882f3033a235c25f80bd059a047414e83a702b6058c46e847b0cc2053c0c3809d11a9053e39987350e52207c0a78d9900b2018447186270ac226121d3c13705a61cec913419d836611f41d3413d858a52a409e80bd10d504f605582c5027a1ff442f413da95206748bd813d02c221820cec4bf10d504f68bd82d3036621f4430819d0a0a13e428184ff05de0bcc09a813d089a21ba055c2c5036652a428284f90a0613fc05588a3116a12fc05e87fd113a43ec45592250fb21fc43db88548fe30bc4179816302c222948c5889e8c4f0bc417988d3231623aa055c2c50136006c00880ab08fa52a427c85030b461ff4313824f1b56162c70d462781360bc41798903124a23341678627122e462c87d88e1123a1994919910704321dea313c2d3017a12fc0d98163030a1cbc37f813710f10e8e450801b002202b418986e705be067c8bd90fb058a11f4a5482ed05de0bc417983cf0c4e02743f88dc71bbe32646ea8de31bda160434f86971bee11ec2ec840b07460b0446b43a3813a06cc05e836b0746245c48a88dd10e21b84841850902c242f419146278366007400b801b00220bbc17988f711e223d446a88690dc212fc05e915705a2058485e87d911e61edc92888c4858b0b1487d8842858b211441781b5295220f423e85b30dc245643e787070cde20ec423862710620b1441b82c905e60bc48c5884102c611f441642c588fa0b12313c6eb295220f425f82ef05e645ec41b82d1100a1f7c30f94a305be20d40d0862708a620fa41dc6e108fa20bc0da94a9107a456438385b3097e0bbc179883b106e0b4440287df0c46188441a9251107d201617882f30cc21994334884910821b9c456847a858b2014162483b905e45ec41882f305e2462c42081630dc211f40da91590f9e19bc23e82c9105b4d74402c0a110750c4e402818d062652a417682ef108e1ff441a922b1086349402c903f10590c4ea548313108e4dd491588451072153c1e89046862752a441e883905de0bc417994a7107e0c4c417920d24e2408480c901d1086115c24d884126022122906d22b07a1421e843891f0dc2248a843c6dd0dbe24727a3c2b510bd386e2c688fc900b006c00880ad10092d1e461886111c62d1c47248af8d860b7a445c2f105e64c02402c2ed05e2201444588af09f2140c2d248af900a22bc8bd82ed05e243eca3b8763046223f444488d511ea07dc3bd48afa9520bc437382df21f6067c906891d122e240ca5288f691171d8c47b48058ffa52a417682f1100a22848bd888b0ec623f4a1086e70e36078c16f86cd2421222e44594769123096c44d801d002221f40948137023a0a744578e1a91170bc4a1086e705560b7c87d81af033e0f3c906888b1122235446e88d724de237a448c01d002e006c00882d102c2224447888c510d223e425f80bd04b62972448c2ed058251fa445c2f11116222444a926f1121381637388ad2245228627c8011039d2016a5484f90a060bb4178867f1c0a168c3b188a111e2222412780bd0b662012702c6d90cfe1ff4a5482ed05e245eca3b876311aa23c444488c505a2058433284bf017a16cc0d98e05003a005c00d80110f5e21a484388f89c0b134447a4d6d9c0a35b406e8f468f53049430187a8a50f0b1c94354a98b820bbc17880d50781529e3168250a0af415c802840b20cd23fe17782f10b5a16cc1e088fe8d57035435554a5879e49baa51c2a705b51be60b081b50dbe4db43e887cd0f9e20343b9866f0df2060c1388279249d52862c4913ca93f128456c549da412408c123549b8d3a1a5c36952fd875a4bf2a4cc5e907fd525e7fc904b082e398aa4ac1b5090a44da571c481093212445715493a30a12ca883c49b036a441aa48c56f0ae21b4aa47d1cd0b4d523605f948ba4220b7a960c4f3258152262f2861aa90f2b9c09289e8a90b1b0c2f9547f9f963eac1ca8dc6a8df18bc93b546b8ade15d48b55385a4123aa49c252b789ea4ada9fac1a30d8e09129cdc3891f154e162cb82429b5f17941ff460d8c0e18342834c7d834609125fccdaf20d12f5e63e8bd718fe0ad45fc536f8dd60b6a9b5c6c505b54ce614e8b78a66f48242cb52f58dce4bd26fccdf90816380299ac20d04124c0e2bd82bca5cf08a410651c180560bf43c190970aa614bc75c8225238107e610c82350ad24dbc00381f89ff73fec6f952c3896e12cc2328436a497492c25b5273900e12ca929c247039a1aba105c5750415488e03c80a2a423068c12352018ae6) (ReplayFast.packedGroup 6 0x7c400b8011068201cc05582ed05de505c0779430858b0a6ca34418385da0bbc179902506864164205906a829712f425d83e8818749240618ff10722375a09ad2cf03063fc41c78dd681870e2418c40ab81860b8417782ed015601f487280c326ea04d43d783d2826b030c17782ed015601f49339374815702ac17680c302960b1441c83a71ff20dac47588ed079604d447794770b1240221d3c2ef05e252a406583c124ce05fa1b5c0c3058a20e417982ed01563ffc1788ff105de11541b5845711d240141dd83c7239a12ca162c2ed015635340a5801b0022035c06e80ad1bad060e1c383951bc902ae16281830186052c05588b7049a23b20c1c18301860b1441c8887239a0b3447742e1858a239a0c1c4f90022073c1098183058a030c17682f11a823f0401380490752018c384871505c237241d3922285c30bc41708fc0875335041788fc1058a052c06180dd1b920b8694a82e11fb50c661cb8de483070bbc178901b058a030c18c902b252a060c6f0431985de0bc480d82e18712239a162c2ef05da01f4061937503de4dba128c38b1b4d052e0a5814f803a442a0a5c0c305da0bbc7368e2510c60474443412b8136369a061c2ef05da0d8c0a5812b04a20b8405580c3049a43ec45e40c38156216417782ed06c6052c09582510ac2151c18c80c307860f2437a8847058a20f414d85b30e79030e17682f105e6421c42188bd029e16d448085cd0186200c3fd91cd0f361f8ca3b8921075246fc8048387122a462c44a928711bd0c66055834105de0bb41b1814b0256094417085610036140c178858706323fc41c88dd703ce07bc9738ea70dea3b6c11a88bc8633141427c82ef05e20bcc1c48d57206a406c02492cb0806102c30c903c85c313e428182ed05e23c84795831907163cfc6d3822f0b49094647a81ef0de904f637290f88257052c17782ed06c615842a386e1025623e409e825108b61f4440682e10c91116e9e981b5111109460a5812b05de0bb41b1856111f21b842a3801d002e006c008825120ee21a2128c8fd027a1f4440685fd0c8104f630f862104a223ca095c14b0dc20bbc17683630ac2151c095813d279e1f4c3fc845b0b9a13fc2c4892689ff0bbc17683630ac204ac0a58547027a4f3c3e987f90dc21f3c33782f105e613fc2b58919231612b4471890b113206d44f0456b827a4f3c3e687a70156230489591bf108e053c482445b8b6a16cc22d44ff85da0bc481b900511160e2448c85cd06d616d422dc9052952230209ec47d092e1204493888b123104ae0a5812b10221c1c9e99077036a213a095c14b0dc20bbc17683630a8e04ac30f86bb0c42094409e890909224f3c3e987f90b9a1624489944f05c30a6ca10413d8256187c12886210d6a052c37082ef05da0d8c2a382f3027a191c2fa91310862046423e93cf0f9a497c3e08589122612b4487888f02c61dfc1c88812827b187c12886210d76052c17782ed06c6151c28284f90a0613fc14d80ab117644ac43782c5278e454c2c486e7122504ae0a586e105de0bb41b1854705e61924320829b0bea04aca1c93d3279e06bc23e849105c210c4373890c82570bbc17683630a8e052c370864105e604f40958e6a874f466c6e4412b88060074008812a86330bb417883139e420e24795413d8fa61fe40a586e105de0bb41b185470c9219041898319074e052c17782ed06c6151c1a085cd0b6616c409e94771ace40ac8048049004e145419090e705fd04f609e888b095a06a447f43a785360bb400d801107120e446eb83a5a8d202b218cc2ef05da0d8c2a3814b0dc21904324829b06261f4c3fc87cd09720bcc18c8589071233647ff8f210b8e1f6c22d942112350c6617782ed06c6151c0a586e10c920a6c2e685ad0b6a16cc18c83a5029e02ac45c43a5815620ca18cc4c905de216417880d7079e475c1e0431385de0bb41a0801b00220bc46ab8ff120363cac02485152596035c06e80ad1bc9052e17782ed06c615842a3885906820bc417988f712460c641898845029e0f244819087123a052c48b848106d6132c6ab8ff1206a406c3e88049101a0e94320414b85e20bcc8c588e1112e0bbc176836310b2151c2b08313108a0f2448e9087029e240c491831911ee0d0417882f3036a134c3e887cf101a1f8c32486410296355c7f89035203601241d2c51508164b2a0a5c16109320b4417682ef074e3fb46a683a51032052c43c43a787124a1c8e6892486270c4c87d891c874702ac45f43198c3e18842ee431381ae248c47b82ef05e20bcc26481bb27aa0f3c3e994a91f3222fc05d831302fe0f040d181ab05b2113414d8b1d12210c4e17682f11e423cac1c580e2858b187c3108251107d09b604e8da6833b0bb41798e6b201639dc206905c83131b2c35141838716239a0a7c2ef05e20f141dd413d85e20bcca2540ab8156053c00e801105de0bcc0de813d22f604a487d82df05b21bac14d81891132213c44d8895030617f40dc92510f12223a0c4c1bd05be1b1c8b581f70a0a13e437586150daa43ec8bd819d0312248448f938d10e5067616682c111c906268bd818911ca238c9038860831306d428284f90c2a0bb417981610ef6249c43e8189023a0c6489b41899e8a141427c861522f60bbc179818911ca236443086d7024a0a8c0d892bf168e494446d41898a0a))) (q (q (ReplayFast.packedGroup 6 0x4ac212ec62d04b922de2f582688b3315a42cc48b58f1611e23d8c56705d214442ec87b109c522be412917121b522b608b815e82df05bc0b5801e915705346c248a99a820d147dc48a58846516a451d3450a424a6a450cd3b2449119e223846708d21b4c0299306913f08a498e406580920d1c0a6802500c9227628a9148913710b483c48999132226c73784111c9d226e20284071cb122665888e7c912f19cc352408d811a06b20d2c38106fe15e423b4053834a014a192c1a5064915ee0d2857a912b069460a4891834a5242447c1a5293122360d2949a911706946394889834a5022443c1a527e522160d28d888bd306942f44883834a426228dc1a50a3517ae0d285ea90fb0694851410f834a043a43cc1a523791cce0d2873290e7069485c4871834a42b2369c1a50da506b60d281ac90df047c458486d8c521962435c1a500a60cea424caf71091074e0b1949480ff040417481c300fe074a434c4fd0c31218e500940516451ffe1a492dd0ffd218600592048e431c84093485f92b6254c241895490b3446499d48558fa63e64418484f827249f2424c84715be120c56b4847890a126c6224845908a125464d484595ae11fc56948438a0213dc2d244c189821b943398324908306e408e849b245120fe29491b8907b10948a2481190220504226483b82e619f498682bd0afa20e6378918a906f1b642c49220906b18b432c448f82c6123a419c1b11f8d20c60dd80e2905f04746b9401d89320072416c3eb0899186e28c861a80a7014c7f5481f8dc245ba2bec0910afa083229ec1a50a79034e069801e903717949dd912290330fac91784ad0ee10ac60b181b50561205e0dd90f4810b02149ab48118896484c318826886434b241904805806e041c09447f78ce21a8a210c42107f9183625484dd034248ba2acc4972941155e0db8061223e2ed2097c03f02161094097453b8ab213842ab43258a764fda025c531009608d419290a126110046008860c8fe700449dc47f18022483a2afc0110abd1ea600892388f370044a13478b8022511a0b8c01102e118a600886288f0b00448c6425f8022097a02dc01100b51dfe00893708ef7004494241ff802207fa0afc01102bd080600882008e7b004488a473b8022461a39ac011222d1cce00890e88e5f004440d459180221642336c0110cd9050e00881428b5700442d5401f8022007a283c0110a0d15de9f69386819b165c5ad8577019915ee00890b90af648e2388c1b50e2105b61c5943680cf05b40334727869a29c238bc011227d1c561518aac85070b0414147118db64752384c1b113ed1bfe14f898a8df306d4a0646b1853a1c9a335c1b92821199636f89948c970b34358464983624312323c34727f9190624b937884c318cc1304627893e465230fc2351db11776065874a8ba31b948d7448f891e489a2e6c6c723b10a4614982910d8a51b22e3c2b9033e22bc15d45b3855618522b5c5c11d511426043917c8a0b012429892e28a070864971435186a2509227fd323227513e66e38fcb02f23902277c1b524f513b623d84750ce212da22dcda31e3e0e5c7974455829a34b21f4c51505fd0eee155942087531b3435243a7a11a44021d1c1b911610dd636586a486e73b1c6f58ff7072237721b5cfa91f8a3ec41c38fe0863313b403243158dba153c85a42f3849e1742178c34107a50bbe16084850df10bb636f936c85c7453c26742e18cd6027413d8812833b06ec8dd4183837643820a7d3b70f9d03068e8880281573c0478183891e11028e2d98508803b0274918401b8dd61584a0340179bf2375a008c01104262282008c0ab05da00440f68f85002e402c13e8fac802f02ac0f685050035004600882f11f820044055850505e2005c81e81ed00374dbca1090fc802f004417880ab03da09f47c640118182028c055801700360e2c015801d09f200440e781f103ca08ac0a78183221606720c1c38b00564c7c0c182fc829f0b8c17782f31e2a3f747e98fb91fb23a7c76985d90a5a08d486940c1829e005c27c8011039e08ac05581e503da028c00d838b00561414060819d263e100c9b78618833b01e404a87810f161ed438b80a528e644d470b934b1c49030603c802b05c60bbc1798fd31f72390c74f934f0202070c8b140a38156005c28281f103da51ec9b794212459005e05580170a26143c0ce40178156005c176801105de0b84060834103e207946b080a301ae01ca051c567003601e41c5802b05c60bbc17980a327fe1c4438b909f0f161fdc1ba931f253241648148eb707b60f7418a90b28183159c00d8079071600ac17e88170f021e2c3c2909d2112427c38b90ef06e60dd405180a509c6198c0b181b30db202ac17782f303e2079418c8f291e7232fc74580c109dd0c662e4824d20524c2475b42e1803601e41c5802b01560bbc81582e105fa1e043c590890e2e028c0f881e51e7e41a475c91c1049a4c22170c2ef205602ac1a1819d83e241a200dc0ab00360bb400881f103ca06746eb8f21200e3a9c17080af05da08bc11490091db6172411a83a285c30bb405580ef1ff106761708319015607b4282801d26de508487e910b033a44c443682a312150c6605581ed1b7202ac0f881ed1f3e143c1778f8905e23e3478284f90022073c94a82291f4245447658389259a1fcc96b42e18156) (ReplayFast.packedGroup 6 0x22ae2b886770a0d22a661088a9184d0a3e14786350a0d22a6523940517811d2615a8c1e8e1b25344d78933203e26b2357d3c322d518de19383628c6723dc6b3461f9b7a36d41c68dba8aef00e4855456f824613063018e768757043c8904371a2ca398219dcd771afe0e246bc424f9606124c57d424b882e10548024249864a0cea11fc52325fd089631b86330a0d088e0b8847884431b7436f8c1c8433105c20a900e810b00bc042420b8416090a10ac0190291073608b8716837f0c9c1e740bf95ce521c03740af91523eb2010c213015e06fc5a28021039a14740e7800d041a13ec0f780bf119d07361098021015e06fc5a280bf042a07340df80af0426425410c8905121d086611182211bb6344c1a48e06839b084c01080af037e2d1405f81cd042b00cc0f681cf09ea0834a3490ca839b06fc05781cd03c60854487821300422d142be909511e223bc47a80bf21f6508416c82db28d2068c36386eb0aee1abc1e883c1255245cc87193131bd241cc466822511fe22aa10ac021284251a412441cd837e02bc1099095122d06fe01080af0426148c0e7800d246e23cc05780210426148c0e7800d246e08541108d94804302bc1099095017e08cc0e6821911de06fc28e81f103ce07bc0e791b9121e482448488f5001600849828047121a0d1498487490e1a4acc03188ff1ae906fe0df823f03ca138211fc219015e06fc47a81f503ae197c48041bf843207340578213212a02fc0f181ed2412243c482823f019206fa10cc21903ce092c270421984260864125c1e3241207bc1098523039e00cc00581cd212a02fc470823f00fa36fc811833b07a2090c10584c1258908fe05f93a91d3a3f347d5824b1a7d07360e684e1039a02bc481823f03ce0734270423f839a084c10cc56f2842234a0e6c221044602bc109909503de078c0f681cd1bb6381c46883491a2507361098523039e002c0f681e303de088410a80af017e073410c92092046364411f83aa8433084c29181e325fe090a0e6c213212a02bc0f781e303da23f446d88f8815f0dc4a3482130eae13d405793490a3a4a5484a81e303da0734127891112160864125861e839b0854111939d122502be1098757039a00e49be80af04261d5c0e688e722d123ae4758d40921b3ef41128dc291df3ec41128dc08433187c48888ef06920862483d07325951abe0f280bf23061abc4d588ff1b8d241647782251b9a0d246e048ef9fca0d247d846af8e96015469f86af1f99234e16c88f918f91abe1a38fb68b7f241416f44e185b20b6c0d191b68433086476b420983da07bc1b340bf8d5e084c104851d03de1584a3482d905b602fc0cf81a103461b143618247052e1d5c0e7800d001e13849c488ee89c3465c10682bd042f140413442098d5e084c2708209042e07d416c82db0066068436286eb039e0a5c291938911e9085e10990950d5e0d0415282ab03da02fc48c88d311fa16fc483890d042e3b5c1258ecc91a7148c0e7800f0416234c47c49198d5e0d0448bc8d1121e242448682251fca092c7d84209842601c432f9469037a473477882a505be03d42d386c3018a2d14104820d057a245627a850122fe073a270c21309c202c2127ced704323f92124c24f122a09245d682cf154124564ab82cf139d138601c90fb0d5e0d0410980d700e251a40de91cd2832499c6e982a505be02fc84a8757252a1b0c8b484f5269202cc91f8f531fde22140a491850966244c485861f12220dac2704913842a088c7428eef1a4e092c76e461f9a8e086469144e1808e1384767861e92233b3410c8fb0921f351c1128d0c921b37341258dc091fb08541108d811b2e342c1258d8e91c723f46e348d1844608846898e071b0e376c125c8e304962342485ce8304323a8a484cd83044a3a8a479c8f31da516fe74182171b0515be2df856e920f348c10b8d0c85d30b9c1748fb48d5f079c35749058d860af247ec0dd1a7d23e629193328d5f23e447381e303ca1abc47a890528420b6416d81a10d8a1bac2bb88fd121208946a38fe501ba18fc99f89071fd1242647c8dc891fb093c47e932f120f37a414a490591f2078c357890391ea239c0eb890185b61bac9c448ff844a03746a348fd8442088c13e8e0a8d5f078c1098523039e002c007942105b20b6c35793330b464d7c962819f0342068c3628501057e0914135910c91eb23d411182211b7923364668dcc91df23bc10a82211b1523e6473837091ef053473a424f849e092c4a482cf130523d66d882251ef923ce10b8dc891e322cc11285f891df36c410b8ec891db13b425848eb829a390a455c8ab1c8d23a637186a291b3148c46c48e783c651a2270c027008e1382470c0c928d62382472c02525a115be36786c7039a02fc2b786af0022195a382c34727950eae1d5824689c3018c107870509c24b62471c8d1049e4e82470d43f048d098e131850691b7236c37382ab2919237e34c830e91bb0f041e748db85b250840d1925291b351ac2d248d7861e141a46ac50f23e12346023852f004e143c46848d38dce22dc70248d18e86154c1248e08919f514416d48cd8c7e3742465d42b0ac52326084801e918f14942119488918b231409181251251231649c811d12a1230e0b884769183005420048bf840a15fa45ec78b08e522ee27d82108f63070c3d848b9a4f2)) (q (ReplayFast.packedGroup 6 0xa741518b249c132d0415189f49c0f1e2c23d4dd992de02745464dbf936e026c56c4db193ee527c6254d3781ba4ffa43cceff1a6e03746d8427184e209fc1398e2e84e339241388f5a867b21e46ec8338835b014c0d6886b019e007a046c01506790226044808c867321e46df4337866e0ce427d92e49bdb435c6dc4a5b9a7237b47c248d586922352519cfab1f7e0e247e749df93be28cc2688a5a921b02044864df993e20a7c5014df79aa2258a6bbc0911aed1d0e11a87429bdb0d147c44deb925625cc4b7872b12bd1ec629787b085fb43c417e4de584ee0a047164ad795ae3f6a6f1c1b3127d37860dd81b51251377e4ed88a909a228ba6eec03925d1376e30586130a0d221644280ac9bb308142834dd7a84a3e12189c3131e7d23fe04382070afd13b625888ff09d93756824902f071a41126e9d0491bde0e648224db7873236da63ecc7d1f0537466e880a1013e25426e8cad3013626c26e6cdd91445370602a8dc09b8f04341344dc39f0e36f41b1461b86a623722bdc57b0c35115678284551c4937062f7833726e614fc14b4dbfa366141a6dec6d3064a18ea399c3a12681173e2fa88b0818303042e7461b8ca21934399830f0c3536ee2928429060d36d608882be9b5704341354bffa4f21bc4a2f490585820b345ff44398966241421c46278c4e2b926d1c17113093686092812313b9117e0b1845e9b2f05c423d4d958f1611da6c9cf131e6e09dc77c48cf89e6451a466ce1f1e3a09e477a48999196169a1b8c8cd11321054467433b86760dc41c883971c95168e28f88910d26168a6a5d0b1021b044408681ac91a712cc9aa445b91a6116a32bc6e30cad344e73f8d4b1a2536461518f0492af1b9c4ab496b92d60c3a0aac11d02a90fee23283fa9a47348c016802b1ae5363e95b91d2946b28d48e9464f8c1e071a08ac109022918d6329864e8bab175431a4d8b9e7e3cac1c88da69b1337bc817838f2089361e24c8ad09a9739fc6a5841320dd36161aa88dc9b073f2c6f881771cc921b6371886c9aef4e146bb48d39b06470c6d54479a8be3814259409382e211e404988d29b070e241c88da09b033c846d383971e7d35e691e85969aef4beca2f92b09aeb188c09b91ca8be71b3c36685f300b53586925815e9a9b3c541138da69a77101482e43f187e222f2693d09b2521349602d83be9a4736840148e209a27405420a900c9197147c34c88ca9a1b13cca154785844a1e1243dc50110f5342e7ee8e43082a3f5a66ccf411df609e47124cbf9e2a2a167a082811c49193e32788910f5115b65a18b3d150a134459442519e56094479043218ada0c82437c1b110dd0ac624282b08a9b1b5c2a644438362110a129c02104a5326e0109084908f1264423481b883e206a12bc02104ad15de114857691f308ac47c48978dce225a52ec6df20bd19d61ac921680cf19d403346bd8a321af20aec02702b90b8624c82e08a9b0a842a642d385a6297203dc1c500f5110e09c84428a0b008428242f38dc20bca40ec2d31039296636b8a5889d30b0c27440458042011257bc9f715ee2b9264cd0d1209131f69cd8f9698e7007c131c16b04c5309e802900b082a394260ad30d21b5045e2f381168e6f06c439b4c0d82860a525ecc47b08f2107425b4bb998662924569864b1871233e20488cf200511a625b84b308d210da45aceeb1ad241ac8058ebb1fea3d023b3c76720d9108623d842111692ed623d841d11692d6e8488f04923b2474528491f94ea28dc48f8a76893b2bdc57e849d15c9098e13182be843f087c75944e3a5f247142714b47808e140e2978502968b0e447c74b11981a2f8460782b517712bde24f84a318d129c65388ace95c72bf455782b5157929864f38a772406298256bc3891f811fde35487f709612ade5d48b75174e0ad45c047498e923082131c20504c60af2556c5ab089d29c655b8ad1056a2aa2523cacf184e13445f34a2795ba31442688bf2919b40444669001113127de264924328e2124c24a8ade829f1b6c0a7915893c31cac58a428f851e1b4a388c2c70e21265624c84cc822f179408b498b8d261b4a4c2c08f06fd256e36f86010d42417a4abc6710da522de15f816b116e0aea244c845187e30cc2448ad8908b2b8c4224889891a121460446359112502c283432f8c6a15120a0c141065d254e27d833e843f3a941c48eac843b087c113821d1b25249602480471d31087e6e3821f1da117e649285f8924f1494185492587223de2491c5350c75248629490b6923f0ad4513491d94a628c415a8a229237143c2858f24923300847618f3f043e369a48bc22505291c3638689a892070a745ec43df87be0a8c99c43df9206286a197c3ef08990cb6197832d07bd244e448925691fb23f46044911837a4412478c91111e201ba488c123024a2752487c29f13ad243604383c0921714748dc45e9861e17a421b48cb9122169232ac517119518a63148654921322442d14905821e1002481c29f140d240644280b2842b004c10a4737823a1cda47fc5e922411d265f18749177523f65dc8a3f280a303247bd01f149d23d618790fc91e729ec53c8a39056a28a2478c11d153923be43e836291cf06943b148e1807a3afa46dc0f101d606b2469d273003d23467a984ea90231bc44084219843241c2467c4131131233644c84172021) (ReplayFast.packedGroup 6 0x78c0f781ed02120a94082809304a2212431488e2820b00fc89285210b4215d48538129020e20f469d93d9214a0414990922b068216041a683cf11ba11341d081a305be1b5419e82e91a82372406e8092867b176c04986290c6e348419e85fd16f6501450e437580ce4c84915883d0b3a0dd41d486e712ae0e0c16f81a311ba07b46a8902f208a36248218457136922be457843493870ca42de83b8935706a488949a7a4e607fa46ec8dd07a5263e6b48eeb1d761d3e11a874e888b188409c9351088913e64c784f883ff0d3473583ce83b307640ff48dd869a23720f0c1ff03c1176e78a8f2b1b4e3cec79c817d26b1105620a85da819f033c1df4715823a1c549f349a18c4604dc9da45c38b862bf20b8c1711c0d113e362844e8f374b543cd424387a63cc2033c1ed045e090c87d806706822442178c5c305862764a028aa681a3034495442438556090c03382f10a2e0d049e0499d848e068c87b4997886224cc20042f1a1f60bc2068d11d01a1090e87d824285e30bc403347358b8e0afc33b82688b9b4e447a140d18e6a015427980d08487019c1a083d31efd090612085cd0485237e625848d18f1024e04988df1391238e4718f12907320e413349918bd6419a127c4b7025a185c4fb8af7049e4a24530498f82f605f46bd406783de019a4a5d2b1012231ca443c6930d32221a499d24d0875249699b92b080cf43ec0334905915229c43a48ddf203e291a46fc95913a213444d048ab834e381a2e1c9ed280a2ad2049c0930b8650144a5901f132d21562f58fdd0def39dc13a8f70867b06ec9ea87890fa21f4c40687f909da188c19e4279924a39047e882791ea918de4828b0305862b02314cabd05822fea2cfc1b509a5093e127849509423202033c067239a21ec31a822f0456167c87586c31de20afc15281e304ce18da2cfc067045e3bc48e685230c6a00f4741812c80cf0aac033443983a24f5a033c59f10f64b0403382a50871019e03383d30b3e0a94588822f0a464a7492d45bba4e6442a2cfc6e705be067c2cf822b2235167e37382df033e019c1e9829b0c521a7c2dd859f086620947318fc904ea3d922cfc69f0b3e0f4c15586190bca04cc24390448c530a9431445bba68604641e98d511266268c4d58999129a26a493285ba8c5316742cf86e70dee019c31484370de208bc11581e30c6d18a631483d32686354449989ad130e50144d446f780ce0f4c096822f292e35444d3406780ce18d41b38067079e0d8c72c83b311be1fca033c06706cd034e0698e6c8c8b215426546378f7a38c42f5c5eb050209e47ab45eb9c6609dc72145e99c6a09dc73e4067879e18dc0334407880e35b472282771c6917564e485c39396264415a899c812724bc4a18931056a2512033c22f00ce024c1e744398456148c45585c704c609a2203cd6d05020eae13c8f5881274b0415282ab10f618ec14d83631cfe0eb41958523045607242d0857111220b5c0498871096610e41d58135080e2ee2033c06706cd09467998df101ba3572033c22f1c7e1b9c03386cf0d9a2fa2033c59f0b3a1b9c16f81a1079e019c19385d480cf0aac15280671c7e1b9c16f819f035e0a6c128433d93862f4a128c3cf0b3e16041b18e5915760c4495483ad0fe60cf423e85eb0bd208ac08c85c30c8a09443de8d210dee2e9a3ded3e11e291bde6908a9f17020a0c5ba4251942e293469082508c8b26dc4aa86451339170e26687d10fa61ef43b687f90b861bdc4c7915f285e2f524c7ca6b147634f451546f78dbe263ca02915f24fe1bdc4e1d22116e1263e4c78d2124420944527498f941a275450486458582467a2e1c5c322be191409c89c28c8b501493f898e8b8724bc8c0893a80cf38fc37382df033e019a2ddc2c10b7513b636f864480cf0d8c1e7859d0b860c9c1d6832915761fcc2768067096138fe1b383cf04564472718ce011ad2037445a4d6f887610c4085910a88d311a421d42b9806e13ac8928107057118d643d92c10c6a28d24b5c4eb11b74d0c082810711b521164b58618891345cc85f92a8890f211424384888e6b447402a87351ade0902084c03d03c60422492c9251c620a047b5492584ea09dc73445db882238fa190ce4908263eca174c2e91e3a3c646958ec11dea3a247878f110a1a24940e285db0a5e0c82741c129021610c469d84b2839b09040d481ab039939fe1b383b506c52fa65f4836690af3c5c7508d431f5e3b547fa8fde8213090c39a82410d9e1b3438b810910ad39be38b824497d339941b146358c6a48b2568cbe924822b425f4c2cd05822fa2736cadf05862ae2735c0cf07811f7e2da87de81a70b341608bf4819f033c0694e659122170c3694e599c6e0f4a1d4c6c70751305660a88249c9f1b1c2a243758d8a0dd2716d0d9261d0cbe198832e8a7b14f43f9444f9c5a113a725c06704c9223629a888c9a774b0494e8e06957738dc2cf866d0d49050e0a182988c4f2aec1618aea880f415c3138411080d189e69d900a89132114313848894bf1b1471645eda61a17c415d82b90bda4eea24fca5f1c89121e2448487093e2bc257bcaf728e138de1b3836306520f3a717c5f1261a2092070c09d01c12af657e82c3157938b636586cf051d101e2038ffe8b2b0c9428345798af23fba17ec2fd0b29386e5698c39186246a46194df99bf2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201a111c4871de203e41b98223239a1ec4a1291cd01f23bc41e48435037a498415282df0de21b0c15e83748f6314a402081e306160f241e2834d08f2165c118909484470dcc02080f91d263bc40de90fb239a0b7c07a84c7212a1b0c06382310b2e26ac111942508f70d340848dfb20ca418c6b19091204d116e0108fdf1fc63a847f08fc308b63f5223cc4b3083a25a45ec87ff0d9611ea22dc5c90f610dce243843b090e100c0f180d7086e0dcc5b882a521f6473437892c308f2116c069437383c60084460804522d20a9487d91cd10764b0c1b9856c9183121c0e490fb086e47346b0865a858f0b1c31b82cd05e11bce6a9902b1d5640a44718ede85cf0b9c02486f2916b0f14a26480791820cfa2fccd191c2a2ed472b44878d92121c033948e890f1b247498ef103c606f493082a50cbe43ec8e682df01ea131c36184870bf250cc48a888a8bf33bc406b8919057e13e455e86031169121e36186c9039208c40af84b70b2e201c2438a3a86e70dcc2fc82810675190e35a8642911750cc981888a9177517c45d8e0697ab3c8c80685c9201d29867a482771df91286250849509262a4a250cb6109422a32186c525061911ee23d86cd14c1023e047838097a7487c70d486989e621a210cc2191cf5114e52f8452976f41cc5db90150a22404a5dbc50b176d2ee67698fdb1a823a7c4718fd8976f143480b4b719a563a240238b70976b38344718e5496e33c3469594811e31140e1a485c91a2e140c68a4599871216624cbcf7f251e43924c2c15f0cb511b6236898490774bd441d84b2888f111c73248b38966265a2fcc5f911652d9e0d48d4a8b471b2c36185a2955b4b048528aac96a3371ca198268891b123463a45ab899216ac9564b4b9e4e09dc77b4b479d0e09dc7474b2d8362378a269c6db09a5087610e8c6e965750040df8ad8858f2a345b082c716592c6e6fa8e6702ee3f3a581cd2b1a6209dc6944aad917a042247fcfcb20a209dc7b3420791fe081c11843ef80320fbc5564811a426204257ecb41167a27d4a028b16809b07b402682089583147c560492383ae48222cac4470b29082e57a8972809b0444581851f009a0aac560404d8c6a2c0c305860f0d261a6428f82a509e20b7c0d081a3009a1b3c3bf877b17d10136026828f0ae6186c105404d8da62bf46de8923009a015a581c2ab02092bf64918dc295eb00846ac8b628417044410546898d6a1a22222c5fd08892b8e0d284748b2b22442ca4ac19086186255ecb1b169e2d4415a8b2a8417210c1054abb8212411255ad273086928d65db84d117bd1d3e25c84bd097e315a2cecabb1e29044631a94210c6a167451a80670d92376c30587a103c607bc0f6822b0d321a4c87d82a5064a04441b283cf07422ad478a8ed31d3e3ee47ec874f1a812ad655a8abb9c4a09d477d4ab5956a09d472d8e0f1ce6385c3a78d1a956b34cc7b78e911d8a1d3c7b048498032098c1084635946a18d49b78d8e8fff1b1472746358c6a28d2344c6d70d11122e28787fe821304244248ad915fa122c5784a6b94d63cea553c2771ed929ae6b180dd1bf50eae72283ab1fc5298636985450f15291e31b80d30c5212641784a3b997e40146b1906320ce39c475a947b082e1ffa51ac18d020928ae15581c6881f3f747e9840f1c85022e0458d2493b32bcc57c49cb8d3e28d24e4cf9d1b720e547c249b5a1864534099947c934f15840e3453d8c161a4c34c853c908f01dc03c8ee08fff009c3ff479ba3fe1e6a084c84702110cbe2de832e931f04b453044218f161082196c4f706592106166884092d31e2c5da48e38b922d1a3ffc52f0ffd235601388d4919b00842e1c06f169e2d2ca028b1a89f313e4502432b85920b2c2e18b02819f0cac06748b785b64fd416c487b85b60b6436392828e2f06fc267463b849a2d722ddc09b1b3913e65b38b27280a2d82134c2691b6a099a203c02114fe0934547437589fe233431b82f10c510ba627c8d82852b0f7c997824d267d09e604e896884170d9c1b183cf07660c9c6de41bf83723782088c26904ce044488d4105820a169c3738d0d1086148c84a91df04aa4bfc336824f116e50840f181ef041643ec0df424f8dce4fe20dfcbe906ce0d8c71b81bf0c75091638b873d048904d657d848d18ed041687d813500ce04141ba82a50a424294960887b27b216842b8857511c6171c0f6822f039209e40ff89a70126201c1748406826b0b640cf82db0d8608ac15f942103964a74117898f10f61b1c36281a3034243ec2dd824f04d6209409a9273086a1b22127c295136a09e209ad29d10f609ac08a9273049e04d40698fd6936b0f3c30d8d8507824aa40fa45bb85b2068c16d86c70d86508409693130b7635bc46e8f4e931f0b6c36382d9034608ac12245db86a60f022d5c49909022bd2227caad0b56113a22bc5db08ad09c61388e3884b31b1412c48e384d2098c13348df807a220a2f5ceff1e1609dc77945db8bb638ac13d8f1c8bb709f413f8e1e88af3bfc78582811c390dd6082806703c608ac0f681ef054a43dc0cf911b04821b9c65f817f112a09e41a683cf074232fc0bf88951ebe17ac4c7902c867b043413242e9909231ec57181099f02237a082c067007e041496a8128820b019c2909321245620f401f829b224a04a400c810706ea168469d8575214e) (ReplayFast.packedGroup 6 0x1a9c43485270cd9101e3e3830087531b3c1d488cb273d09e613c8b38820b1484a478105009a4e9a082c6f5020a523c1e941058a2e147ca4781c70209091e01e8870816702cc95641d58de249e490d413ba5160c1a03dc07b13a50296216922a80f702942238a9102760aa431791f900f504ee54081d51506111c548856121f62a3454781b9014a1bac155865d15164f4c3e8876d00f649840d1824703a20a74934407ba1f62a340dc8a8f08b6251c9e987d30ff23e643e690cd0fb2111c03d8a930db6220443f8a7f080e16d409d912a88b743ec546926708b511a631791f883ab075487d8a8d00f62a4c36d8a8f20aa1f4440692671522153c15193aa83ab43ec54681b9128e01ec54986db20aa1f4c7cc806108d2075221dc1b90f2901ee03d8447152101ee21d807b0c1e28aa223d0fb088e2a3221dc6e721f62a342a3843b08f22a4436f90770fa220349e48a8102ae1ff44a38a7f22562a3a23cd2670ac2090a21dd0fb151a10ec54892670ac2251c547840715061b84234c7fd23ce2a0221dc6e721f62a3421d940522a62a044a387fd080d116e2238a9080f747344a390fb151a220443f8a8f0dc211243e687d30fb243347cc87f908b62a043fe8a7f080e16d4910912b088e01ea22dd0fb151a47344a38a8908921f443948137053a514a0eaca7f080e431a072c0bb0b6a09342ab40a593a643ec54680e5014a2a3a09dc07b24410396546844713a50296052894701ca499c54840e58d8e10ec8a940a583721b8402285ad110221fc2248a0f0f9a1f4c3ec90cd0f4e3e643fc85d30a1601ec53f85c1150e464490c9367234a01741c8807925e21c4c052407b8a1606e425c82d501761fd411b883101ca011c2978569004601dc03085550fca4224377807b03aa04ec3984447888e10ec3958a810ffa101ca348946888f10ec6c889d288770a944e9940515010fce2b983f285c706e417181528803499c1fbc61700510fbe33a806687570a4c2f3850683e707cca34433d867a41d21bac29b26c90cf619e943520110dce95180c2867b0e541c98dfe865f14dc1a98a668657359469642c7821e1d7a134c4a907d6183426e86cb27c508fe115823e84af0cbc3c5406380c61fb4978408d8d8a521201fc6df04ad00a60f7808d01f200a401f9311007e023401490fb037a0a948e682df0cbe03d47788e930d860314065803d107e073c470910b09ea222c15e810b07ee24642b6927311cd044e25786a8807f00a4089813500ce4c8441e803f06160f2489291cd155a3f5c55390668227023401481e3039604b4885931321f64734118810b267a100c0898d771de2035c0de82df0cbe1b0c45d82bd24e604243b180d308b62dc2089c231122235dc8ad818f02123f5c875818f02120d3436187ff08f6098c6d480d2811b07bc01488d104d200a401b80a718b613ac892810b011a072c87d91cd283208248ad8ae3021223fa046c029025a100c01b912504d2078ca128229057247346c98113011909a64b5802983de00a212bc6e116c5088e54689ff16be519459042198d763d8a0e1c7ef0eca095a0b5c8a300cd04d6290806681ff491c628858b189903de1e492ee816716ac09a404393b22bcc246402980524a54021408d9f9a3eac74e848b1a7d010e014803903c6010c0de9261054a43ec8e682df0d861b1c8b4808d212a073c27a84f723ca2d442e3840301ae02cc07b8021038503de16384f88167100c06b8b7100422404059856d034e021c10a949306d502360de82df0d861b148e690fb24c200e40e58229011a316c3ee80f7098e03fc10c830b02be031c62d836507de0cfc0b584fd17b249cc1348109132108668e681bd05be1b0c62d82bf06ce044e7bf8ad081ff03fc789408d814e06f416f86c722d21b0c36286d5239a43ec07581131e2a023418583c5069a3f9c10c930d0b8e433c25988ae84330cf43de408d8806035c046833d03872d2c5308b4729062c0a089c0ff04320c2c1e2834d0386069c8ae873b1b46044c55a41c3812a035c15f80d3148e1bcc0e1836908f23ad46b18ee70d1e141210cc0a7011a11a4075821915a210dc43e807c843323bc21b41c38432247c0e189df14f627a44508a18843318dc314866b05e1070e48f89df09961f343e787a70f4a16dc1ce8589143905ae06380cb12a60fda07fc0d71771023698687d4808700a40f181bd24c20a940de82df0d8e45a436191cd21f600e43648043039e13d427b91e516a212dc2e391cd21f6035c046919316e20cac55e408d8042233425080ff0755010e36491cd21f6035c11484b7011a010c8c98f431e4634bc74685cd12363512021c0d721f6473425b808d10ae06f416f86c3012a03fc03781c3057e4c342e3816b17a609a439d850100861f9c38a85f91cf23cb428189071a39070e31386370cd618a207fcd1306e2086471785c9017e17a2046c4b713ee20a457b898f24b23a04512402983c6035c07c8ef1090e088c291808d0082500c1a083c9069a473447c929d26164b048d9847912d210d40848825005239c41409066805339146a18ea11b963d647dd80290386211c07f82e6811b088c03385a7090e10ec11180670a46121c07c86970d3a12bc25688d9108634342d282550ae602341e28372811b019c686884301f244141e581a3078210dc223808d08010dce21b8363088e)) (q (ReplayFast.packedGroup 6 0x2aaa0acc15921f64734529926714a22934162875082b3473493381bd02b2314487d8c490c960a6c16c4159a39a17ec0ac8c4f203e1cdc62392f3188105662fd90fb0dba06c48e68159189604742fe873705464afc61f8c3b23ee51945e34159a39a06f480f940502b22f32315c9f51682407c39b8b3d25e62cea2fdc62b24ce27745698add239a2b7c2fd812d0c2e4202315d1cd0c13499c2f0c12d0b66487c9f845b3823a368452445ab8a9e12322bdc12d1cc5151687f868a866f0eb419b452f856a2bfa00fc01f0406073a280c1352355004628b86510c9a156c44880111211136e28c869f22da4f642b888731b1d0ae695490bf2281097e12f81dd057107e63da908903f1130e28382110cee2122185c4111ced0ae610282030f0909e66e8827900f5057e16a87de81d300ec44240cb819600e40af81ab034606a4074811705330aac87b90fc81d303a401440cb81d2475c014803902be042c06580eb018a068c0d4929309b62b8c87b8aba84e70a6413942af9f321f4c22442ad8a5241ea0e6c62309d904be31f92f08153204460a407f825e01fc30586c880ff04bc2f285e30bc2179c280858f00fe07b40f18041212a0ab4364842f0c120ae411480a71e7e07340549425245650647f782ae85731b2421781ed00823bc4749811713090ab6185812f0bca178c2f3858f03c6425411882ad1aee11ca156c1ed0556163c156830b0cb648ac31582b8861704bc2f285e30bce163c03f81e3008242541149343039a063415290fb1e7e510c157c4731fb6042475e8eed055e3dca097c5290b6604bc2c7871a825f1b340f181ef0d9614a4097866d0a8a010435d830a825f14a42d9407f80fe14a40c6812f0852185c91a8e04825f01fc2bd8e751fb60a04836407f80fe130c097927921f6042483244c380821aa421791e30b56448a03fc69100fd0e9e211944880ff01fc32d83a7098614bc46392790c55196e3528e471afe05f473d462b9bfe1a9c31590648a5f196c352852e8cb738a46bf80dd0d0914be7ed82811c163d2c838852f01ba0f5493c862ba1f6217a297c2a504ea3dc43789060898707b468f81ed1a8e130c1408d70898707b46a382ab1bd21ab21d3c6910a0601fc0f686c9084610bc7498ef10082063432d8de911590ae60848d6a855b10bc30b407fa12a08a415c807f03de41a203fd0950452010403f82a5015a4b54041873480ff42540f181ed04524c3415682130a06509436484231e7e130c1d3862b1ace3ae4774903b20b60094023852f00fd18ae68f8e191c224ebc73044c3a19e18ac0cf8bda874f351c76c8ea31f8a0e9c26146bb869a4122356c2751a691a9e06e8f3e8a0b0374298934d0a09166628985988a63012429893168d4b1a940bd81771c051a966e781791fc1138e2e480dd09c51a868258f6504ee3f22125cc270496104c8334063868e012403146859afe391c73b8e7b0d521a148fd469d804651d234bc0250e0908e62da82388c871ab4321468f91b6226a317c62f20720e34831462f8c5e40e41c490068c5f18bc823467581de0d64953462fa0720e446fe803b0c5e10ac46d81308c5f40e473983911bfa4a7c2eed06b05023f62000c14d000115ee215812c865b140419643f189fa0fc2042c0ef010913de0cf8b66888b06d459643ff82461c52067c00b019d0fc627b83f087df14642bd416b855251ba045c38301160df209ac13507de01c4a47816b28d10fbe09a80f9218248ea09ac57507de47342d0813528d10fbe08292fe877304d42d042e9845a0b768e68110845b08b42d386e705b60a9415590fb11f908b61dc89a30b02302c22286f518120f4c0dd86e107de0b7404a822d235a22dc5c442dd88fa0ba4561847d0dea302424a849b1112300c6078c070dce0b74338819f23b61a921f7c6f518121b840dd90ed0f9e1f4c3f187f924422e248bd942117c22b0c9438c0e85d30ba456143b9837a523c87586ed28d205ac033813507de42dc8824335854a0aac58842218b7a0ee429b85dd138608842799329004213cc3ab90951efe37da110c5bd0e960ee4198833513860ffc18885430a6e07b41108445a84a019a1ffc9c30b7a17741dc85430a6e0cd489481f4844307d414d81a3215e50944cb8c1924c243dc26f8c23184a290c1108444821f4a84232850116ae0ffc9bb810e841f009c2e492d10e6618ba003c3490a1e001a0aec39705f9001e107800702b919761c482fc8c5f143c97b909b23d5189e29484408c1b00bc9744607875a4aea2fcc6f11072462c72545eb8ae611949c1877900320ffc44784f70d3a4a722f4c3911cbd176e2ed84a3092e2b2a2edcd8718411756198945884af095c147436d8a2e0db42b1888d25810a4e8a082928b9b0a8c48142739dea3c741398efe855f0abc11a8b8116d22e14a028a088b6f4cf498985ad854a4dac606430d956e2f5c12685d485fb009c17e42998bd609be137827d1ee1050e217830c8153050c14c80a91d2516ae0cf81a911bd15b628f88868abf05bc88d455794be112a2aac417113914160248345283d0c6e18d892a89cf0d5ca1242fd86921724285802111aa139c17e450383da00a2275cde51e9a38f226ec363075a0d9a250c5db0e9512363509076890f181c2af41898d8a062223dc6930a361cba23cc8690a4e235a22dcb09167e09344b244478d52) (ReplayFast.packedGroup 6 0x8d42b98104846b340c2f58cdb0a2a08d41a0816d19d117ae6788521046a01a43a68357069a0d046718521088212fc25e85eb063a0c7c0248c928bd714843c8879f06ee4bfc65b457582b232e211ad42519b64a5411a8c9d08a30e2c1fac159198108d66748cf10ae601a4082c1050b4901a694a823500d233c439385730a421104a128111078a0f24749874f14be1142034c2351a064a546788069284a08d2034c521088212fc25d84b902220f141a683c91d263bc462c874f225e381c4b4806907ea1fcc6298c5f18b901e603c942321761a7211ac23519e10db61c5942321aa4c7a11accc1287a0db40ac838b19d2019c664823519fe15cc68185eb06da08d4033863f0de6338c1d6837d038e12fc25c8c5525e631721b6cd0300ce331c13e8cca846b4a5466085eb0df650f411a815906da1bbc66d4235846a145c033886d0b4108d666082130ae615d43828cd319660ddc3d187550f5a08d40f38cac8e0b33040ac8573287a0e2c67446fb897e12ec25c811100e20f141a983c91d261d3c629882d18b11bce1a18d2706391bbe1ca8cfc8bd74a546818cc119b650a464e840b19e2100c0ac838b19d217ac67a46d586860fa4366d0e706391aee208841719511ac61a1831c8d5f1f1408086fa8d5b008469b46a78dfa1f12352c02b0d17144c9754685897e12f40248345063d0dbe1c4836e809712fc25e804a8cef0f14088422d80c208b438c81508caf169c44c86568cb718bc82943b188ea0ec4571464d82b23c52315c18d14222e7c87d8b9b0c5650845d0901f153918ae152940516dd0ffe3b1815887ef16cc56940c98ec20562035c06b019204d60f7946880d701ac9338b9f173a153c5c58071283251a420085030dce149c42240c9a39a01ac0379267173e0a8c30b8ba10a0618aa035c1bd019204d4930806a87731b644104135910600c401b80f480d701aca3480b5a39a1002035c7fd00de01ac0f686f507fd01ae0de806b00e202d41e491cd037a032407a80950c2e39dc0f4921f077245ec09a84b715ee39ec2c48bf718d22bac16081611ca50ee630b8e7703d2169c4e38d4e80d701aca3441e981fa31aa035d1cd0c2e01ac0f9802880d7473430b8e77182603241dc806b23d207a4a4e93de877347341fb4135a39a04d4a3583b90d5d18ae2fe8fa68b5300842c5913c88734bdc0249346866b48bc1f591ce8617104c185428d80422c1c4b1824d166902260448210845b06dc8ce42198aea04d408885a883af06c49e840b38dce43ac05941d5837206c456c415b98c2153c10c40b385560a9414d81d7016626245e58a2303aa2f1c0e080b11556026c404815a83ab41dc3e887cf0e5219bc555809b05923aba059c0b3126a0aac15281d702b22774095c0b10255056e0ac812d0b6635ca059c2a50556075c14d815902b626ec56e80b1013604746b9812d09e22b7408e82c91376026c626815918921b848c492751b4a213c23e80b311fa0f3c61e832707d61dc4416415b851a0a9415581d7045a26e419a8c470dbe1bfc3e8915908fa2b6c04d82c905da1ac4620815b02c207548918bf0866b08b44dc82a50556075c0ac81c101620cd404d811d1ffa35ca116c28d04590cd6146822d15b50a360db81b1129d08b636e8623026e0a9415581d70aa208b40e080b1101205645698dd1025a20ba116c2a50556075ca02815901622b646df828c83af2cfc58b89f51682259409b86230dba06dc2a88b3909e22bf20acc021045a05640eb8b17167e27d419a813705562d0403d86230dba06c4a028551167a13c459c4335804208b403d8335045a00845a1862b0bc10cd6155815883af0a940acc15924ce19320acc021045a27d402281591682193459f916903a2075c58b8439101e1df4598422d82b21ff48bd822d239a499c48e865b189e2fd46288bcd0dba501412d8c4b22ce1df437a8769066a202c2a793c88cb7499c8e686850bc2247433b8bb317e6407c32d8bee8cef499c33b8bcb27d243ec90e4677a03e0ad439b8677178d1a165558add15720ad456f4677a5e62f1232dc2b51572178439b92f317d908b60ac917b0ffa063487d865b126a29345118a3103fa06ec3118dcd123a27741608161272e01bc33b8111045a42a45274677a842078c33b465b82b245ec0c6865b0ffa26e45f88bc9189a0a0c56d465ba1f606340ac917b0ffa1a14326829b031a05648bd87fd03721b849e987d10f9e1ca4337865b280a161456e465b93122ecc555815582aa037432d4677933a1dec92e465b85823aba21cc159004201144fa8b17167a2d0421c91688c9b1bd40ac87fd0c9a45eca1082db0dd62474342867702b21ff437a864d22f60b6c3759421123a196c342cbc7136e2b64624828317dd19de5d98bcd09a22aaa32dc72b144d193637a81590ffa008459f89f5162e2cf42fdcb1900f5015602a81e71a9107660ec87f088b751a408841598bf6056462790fb188e2b6c47b818d189905662fd81591372116c87d9421031a311c5958a4f05360a9456d8c4d023a2f2436f9275050622c41748bf10bea4bd22fdc5fb0c9a2e5c87d9421031a2e4c50682a5172a50145b6464d8bf62a6c87d818d1726283480f8b948bf70564126894f031a26ec49a90fb136e407ca0289bd049e262222dc1590042116a0acc15924ce2b744ee946921f60a9456c82c5a80a))) (q (q (ReplayFast.packedGroup 6 0x26d2199c06919e215cc19a8331079a0ccc1dac67707e50cd628f86990b410cce0188cf100d20cc41e683af076a0ccc2b9851f066a1a4c1474333897a12e41998c16866b0cd403443cd8ae6147c71685a0876b15cc034851f23a61b9434985910da50cd62b991d2866712f425c8c3b05ee318a198d29300d10c8e1cb8d00863b12fc25c8c2e861300c464e8397072a341a183c4bb097231dca338c74843302744e2403199b600c41a0942482e314642b98301253a194423d41658a724b4c2b984870989050e361833480f31a7c31a403199b633c401880690a4a32742208079069a0d5c36484030846050c6428c8b191a4aac0a54143994e338c076c1650f261a9c67a407980d214946dd8307114a01e4653817919f901e60348dbb0a4a12fc25d84bd09722b145658ac715921bec1988727117900c603480ed193a00c403484bb097a12e403c8143085a08641d683b5007a149c1848c1b182e0ccc198914d02e10c2601e842d09ae220a10cc4bf0972304426a8c01158a027487589a48287327403c80690062050c66e84b9199605f487d8aca80f301a464e803102860c743798069028633741aa8c89193a0c24670821919a632e41c78078863b3274034814306aa322418e806919a610b401184bf06461a746704323939601a218ed2a300d2149c6c68231236201a2184c3990ae908661d680690a3e4bf494e930f22861a4c34c92b50bca16520a1c34d028500c603480310f423342018c069006203b63d08cd4806300c418480ed03e23222076c309004601240b287970e1e4ae465c40318612337c296831d213a1f94018944519c100c610c830919be0c743c987c90f2e1c3c0768cd30062322402492c7197103b603487910f3e0ddc9968cb2806315cc01880690a3e12ec25e84b9253a45b433f86930d323374665817d094e100c19180ed01e6220a191c3cd075e0a3c56342198612337c18e87910f3e01a410c8cd3064601c41f48ce102220fca1f4ccdf063a42743f2852d288a337a191c30906c5086603484bf28460ddc976838f1966338466e851f0d3e0862184c7a100d1052e18e81651925040e2ef810302950c062b9856d098907ee1a1816d8d9a4d6a077c57110e501a60b68c9d01de01a420186c880d303bc3648cf101de01a46818309083a0c046808cfd03f633a41918627191d0c8e67880ef0e4e338c29680691a0212fc97b8347213a1f949578cc0861303bc678908f061233fc0778cf11a0612ec25e8cf50bb20c8c671834d12410c2667880ef0cea323a180ccf101de423c67f4165897e12f40b241fb871a07ea077ccdb0816340ca1480ef081633f2077c0691a0603bc01683e881df03bc1848069268632ac1808ca287d3101c68040ef81de102c678816d07d2325c65280f181e203ac01b887087d3105c1f444078a2a101a20bccfd19820c061c9815881df03bc2058cdb06020fa41c98cfc8603009468181190d7601a46808d030a2a0c043c387c9094a33f2077c119081633c40348d03082e1aec016855501de321c28481588aab340c28a816d00d2328464f84078726101c252450999220e4c64a441799e205b464b80ef1911102e66d830919e2340c2f58c8f004e102c65384170a12443c2aa8cf50f02119484e90cf0d0a0eb4671450986820d141a48ce30d0233fa205cc8f004e01a46808cf11a061b541a083450692338c67f85371eee33d4205836d19d214241d680f10d051b56681910f1eee33d235cc027005a3212341c46d10d51a061d6832f08da0f2c26b8052882f01a46818d01194e33a4016841706d917ae1848d030bd6102c20b8cf51eee329a2f5c0691a0233c418480ef0bd6329c016836d0f3633a22f5c02f11b604a21b6c36f21aa4ef2184cc9d02db33c468183e902da00ac1cb86810dde340c1f4830902da00ac288839706021e1c3e485eb19fa340c1f4830902da1c14341802b0a220e5c18087870f9217ac1b686b902b232ea35cc4bb0972119411a8c3f075a135c62086b90daa338a35cc1590d7e1ae425d86b30ba61fec93087e31b32310a382c02b0a220e5c18087870f9217ac25d84b90e0a33f42328c31188a12bc61f47058a220db4674416d82da336a37dd2450d8a09a20b6c16d2849180e25f84b90e9e0fac6294411897612f425c8c3b07d630fa184c16d1a06100c20883092852515c9c08cdc86130fa40b68d030df6100c301830919b5180e2018417194e042c382839705ea144425f871309aa180c8498ce908ca1de444747138806144425f84bb097230fca2a8ce9212619fc25b4705844e333237dc6fb19b600ac67a83970d011bee20183088de7008465c46ef82b232f2356c4bd097230ea345c4bf097a4e52208cd0302da1044201943b2702336a0b6c06902da34021f4c0691a0105b60b6834d06ae0d641f445eb873212921f4cce30bd633fa0b6ccdb02da0d4c671834100561a2c3c0909d02da0d743428c8e82db33fc1a08cdb005605b41f4469d8d5a32e22f5cc8f212233021f4cce30d9a1a2a11ac4bf097612f46158c2d07d630a20b6c2350682340c28a816d07d201a468184bf097650a46808ce908ca0e5c1d68c2c87d3340c28a816d005601a425f84bb07d21e1c6808ce90f920e5c25283ad19fa119461642358682340c015910f19e904161a0831d0d0a33e41ae8c8c80d34a5464e806919e2) (ReplayFast.packedGroup 6 0x33f400284db00d100c60018cf107ea00c41c3839319d2181c68040038006338a002c04b19e23334664800504f6329a025c1ed191e00c494a8069113e078c03c8cff1962330465b804b1a0101e60348527000600c46718cf1006e336a025c50f069217243a14037869a42da017c5190a6e4b6a002c96b0061000e0028cf519e201a42f2804b005e01e4188807d01ee00dc042809708fa4b7c08180031a01025e01780f70d72012c03c831100fa052c84e8781012e143c17f8133194d025e0258cfe810b00bc07b86b9009601e4188807d029642743c0840305fe143c67f403780d200dc018402f810a00c4017800500d233d49468ca6810b03dc0258005006233d46788cff06861ac40fd87910806104c3cf810300060ddc6808085196d00de01b928c809701e4188803100d2025c02585e501da33cc077836100e2044405840ed80d2012c2f280ed020a03be3bf80ef09f614d49608335131503be3bf851925a603bc2834105812e3402076c0971a02012c0188105016201a425f84bb09720f14076410580d212fc25d84b9022219dc076c3c90e9e316452a83eb0d79012e04b8079000a00c466b8cef19f6012c64686850f221e7c076810519ce0ddc2808cb4820b00c403483b5257503b6002807919ae012c64686850f221e7c3cb8703006201a42808cbd196a14c41bb8caf02ca339a025c00519de00c404281eb196a32bc0258cbc812f33c404b81f300620d7495340978a8e01e4678810f19b6100c6788097000a144c08c839301da0be43c0909d020a10441e182348233100c04b800500d2046435c82ff0f0242743428c8d083e324208cc069085a109c67b410f81ee323c04b80030a261a1484e87810f960e4c0028cf5020700c467e810f19d103de03c8cda81db00c404a86bf097e06440cd86b3097230246008159078e302c4d1871f0ba5025e03c8cdb068a323a001c4bf097a144c1c4836f0006427c18f8781271501e60348525000a00c483d842319e90016018806907aa001494f852519e233f43d090b7194e11041a0840901da323a002ccdb006201a4002840d080a33c4653868f19f900160028781213a01e2002c4bb097a025c3e2810307c60f8400284e505fe0d041a2803119e2329c6478cc5006e4324052c8611191025e3d9878f00f31a1434586b1191e32c40f58cfe806301a464e803119e2029408c807919c6025c653840d0f8a07ec3d986fd19fe1e3c3c386850d1620046478cb11a020d740b2409780d233c408c816d012e135c0b88cf480f301a4678811902da025c26b817119ea01a4678809702320eb40b6846b09aa135c236805304920c9407b8079068202940188c9d194e34041cb82fa82e311945ab82c682db48ac04b4133882633f208ccce9193a11440184097806212ec25c809702e2306c12c84bb0972025c63284bb0972025c0b88c1b0062327461f8395023205b40994171897612e404b8af1097e31646788c9d078a086461f411999e212ec25c84bf012e31641d684bd18e201a41a08cfd083e51641838301023105b604b8069097612e461f9327045904ce08c8097812e029464e8ca702ee333204bc13319e200c464e80690d7e12fc25e84b915b22bb45708397012e25541e28af913ce2b2c17b8ae5083e47dc557874715f61844a2c8a650baa0eb44554097993a00c425c8ad9072e12fc5708893097a2bb409980a519e200ac17a82e500d2035c04b83d303320d0403c832708ca32ac67d8ce528ba1abc0b680491a120d7464a413382e2084c25f84b902fa30bc25c8171042605f46238ad900d204cc12b8c33082211cc98085a321be09a212bc4b9149a2b6401080a5023e328a099c4b902e2084c0be8cf1149a2b64052806906f20eb41f9826924aa04cca308c32826712f425c8c3b00d210443098133034e114a0bec069045a0fcc184417199e200c403484bd09720a3c18e83c502fa2b645768acb00f608b418482f706f20ebc0b8851f15ca0cd48e9853d04ad05f60528c9d02fa0c8c0ac8cc302f2328a191c031193a0e54667431d814a00c464e84bf09722b846178a55063a0e5408f8ca8851f0c8c6788c9d09720f4c1478111061209a456c4323993a00c425c839702b22b64191817919850c8e0ac80a5194505f60528c9d02ee05f4654431d814a00c417a84bf0972180c2198c52851f376459e4269814a327465581791a0d04660188c9d097612e41918c3e814b04b413480a5023201a425e84b9085a109c116847308ea1b2c0d3922f187509a6052811900d212ec25c8269085a08b461f426984d212ec25c80a5097e316408c8cf1078a066461f4269897612e40528c650062306c12cc2f7187d029603480a5025908b60188c9d07160e54675419980623274034838b072e0e54676807919d504660968331051e0c2408c8cf100d212ec25c8427033208b412c83ad0896113436581a708ee30fa12cccf106620a3c1848069084e04640cc831d045b12fc25d822d075a30b40a1c2690d8a050a116c44b04b211320ccccf1097e12f43568c2b07860f1c60289b3097a05640c88199033608b4525428f866201a4199842700d233c42b983350a3e00c417a84bb097a12e48e983f300ce1a4c71683af051e0f3437a8c70879b152c099433380d233c42b983350a3e0cc419985e507fa15042378471051e0ebc75493d9001a)) (q (ReplayFast.packedGroup 6 0xa8c3fe81b9028e088c9338b63161e16d42ac8e088447053c3fe81b9028e25744b885b50ab225920a7c0610df201ea0a3c021029e051c2fe82a3058a06340bb814500c209a20bbc2a3054a001a0a3c2c5029e0a8c2fe86d7004243ec4b781b700c226841a58b2116a618e40a381770c762c2a0bbc04b0edd053e0c68341004243ec0a78b250ffa2bd41458972829f00841a082850516053a0b4c5cb0335053e4b98b5f164a280c01f91e680970a94155829b051e008416e84f905e2012c4b98b5f05ce280a025c02105ee13e402589f1164206e424681690b921ad40bb814f058611f42418b1317fe2c7a025c02109f20a3c02580210445012e311802100964f5489984ec85ef2d744318b6285e3008427c85fd140600845af828f12e60b9e0ac940f00f50b7602286e703c6522a162c34105150a3e064865f054251a2145d469048f0a6c0de82c5239a0a2c11490fb24ce091c2818299054a440c4548a71051e1d22123c1ed00520b1414590fb03da509406581bd048e07bc9338229012a473414c8617054a1794881843322220b4e23e82c78c6e18a4178866b05820b3451e42c585160a8698e8502851706f40f690fb2209075e08e81370c46096c14581d6852743ec520428fa44a1f3c33787d10e52132447e828f0c92210404a805922090a3e52293bf148509a613493c516c509a66ba85ab1645097653e915484b350941ac8fc884af0564798424b9b6e3e5a098c10b0261075628e93b0813f027404f807a838b172c3cc4119a80a2f7207dc2a3000d03260f6946880ef185c26040758c4a1122024c27d04f639da005d46926de138414a40078016001c69c80752651002ea3486f5000e34e403a8f9308820f4c7c2845b1f4204643b083890f363e32003c00b03aa3c140ac800b0072001c7c283890389001e003824b1f3d002e7c980071f3e139c0038f9f00923e846dc8f8500ee08ac0f98f051d96079c74a85051f12056429b8f851b7227241c5800b1f1901de0038f9f00923e846dc8f050f1a0f9c0ac4049800e3e7c1258f050b020322003cf051f2603eca348077000e3e8402481c9069a3e1417e83890ec251047c640fb9f2603ec6eb80071f420bf478240fb800e3e8407d8f850ec20e2401c81c59f1a057604383a481f7001c7d08075216e36e41c882571f1901de03b80070a8e03ec1a48dd681f73c148a88021166901de7c980771f1a51a40038fa11e0a01243938f8502ba37746dc4077800e3e847c98f0500920d3432e8f848093001c7d0854700b23e241b1909104b236e2003cf9323de3a5402c825d1f0a009c1a482690426116c115822f1d9636e46f681c500ee001c1c589c91f1a41f47c480490c8e0b9ca40843d01f60f6420183fb1f3509a612e8f851e0a09a494a8db884d3008403a80dd000e0e2c90085a484bb01d4a12804108b6073a12ccf9f00ea42dc01b834128d23e242bb8ecb0ad2425428582131ef63c142e4914b0fd243bca0e85931f461a1c94f8f9c84af1c9c5ad8f888497139c7c941d5a52a3e82088c087022207520c5cf111e1a0e2478d41438952050a0bacae70e59037e0c58193032a018406f817502a1092679a865b02b108d68ff8d96845b510c239421983e642520fdd48f03e7116c0889267022201c401482dd1b1d07ae28d832506c5075663e8158835b1724317405f80be245a0cdc12d1ced00be08f8495005d06664198c248323438c19f853f052505f6286881482ef134c36d854482e31a5434d86d282db06c415193ee82af43ec0b891cd15be055c56a819113ba05b43108ad903aa05a20b8c94f032227740db815715aa05b431090fb15b205a4a028adf049e2aaa0b6c191054627720abc17d15560664561819102da253c56d817113ba05dc376815682db05f45558199158606444ee8adb01ca05b20bec19913ba2b0c0c882a102fa0644264817715b506664ee8adb032243ec56c8199129e41dc3e690cd058a056415287fd0bde47f454d419987ca2b640cc89dd0322055c162419993ba06440ac83e515b218f43738adf280a0a8c2fe8aab054a438c6f48f0a832306441558adc83234dbc56e417da1f62b620bbc15915b207540ad417195b62b0c14d86f502b22b644ee81d50542318455585b502db1ff454d4131807a04c20b2c0c302b1057e36386cf1225052e1b58158828b012c4af400b866e0cbc1d6800b002a05141e5846d09ae06b2099c97312be012c4b7411982b23c12087c5f11035041610987571231040e8238eb11dc641246f7868d1e61000e001815e81ef000c16940ef80061eda076c00324d9036e00180da819b000c360409780061f6a042ce211c460e247144079a23a0332034c41506410146613824b061639c2025c6df125606e409b82a10c46012c3e884cf08fa01444ba807b023a054c95e87250bea1da444b93a522cd0146267847d050a120c4b68bff056a2582025c6df03721bfa018c63d099237aa017c6e127b62ff2002cdf30b9237d2001c079009634040188cfd19e2000c0028069005e0144201842d083e329c042802d075a0db4674405180d233c4001800500a200ba042c003000a33c41a9853704ba1ba2028c03119fa01a4002865100a221cc34a80030a6e14643c584b480a333c40188cfd000600141a98069260e0ecc02883cb0dd22d2426b85e5083e119c368404b8062) (ReplayFast.packedGroup 6 0x300c0f9815707ee178487d86e718661fdc36f85ce816701ac601801b03e6508437a8c39061612dc0ab8c33186a18244d8915701661f3431587730ffa45ec5e1936917d502ce2da81591e0e455c98c80bb0f9a151c01d8817219a2f5442c823880372ce461a815701ca30cc0ad8c39239a30d459c815701ca30cc0ad8c3900360564058827901663672072c7af003604e405980e68037039461b801b060e2f0a00dc06b0036300a072c2a3019901ae035834101ca04f44d840e5819a05143158c3500d607040729261186d051603581c1186a1ff49308bc3186e0c54066406b868205641218c33019a06e461a815900d6499c2da8c61186d04e62f081568257012c1528144823f093447840059abe037400240d981b218ba077c66d0dce1a8a026c1fb009903b636291a081c34cbc00340df9c020e5c80540d98b92008406f406180f62804030811f080604b409c80ec807f01ec0308a01036203bc5aa8b6301b22d7401f85d681b3280403080ef16aa2d8c310807b023e100c09682a30c0239dc2218ac10c2e0f5c2e88b5880c32804095814700f604e44b8812b053628040d88b3f01be036459a806101c23e643e986f5132a2d7206cc07b027225c418e812b05362d3459f8a0101be036405881b1093237ec26689a70fa610b47cc8de701c104e60958a010272051e1518b6282730dd4095c12b00f605e44b8831d0162037c6d3412b96ba01ec59f849901de2d545008139023a457a077ca0101de2d9403d812b028e05441538b630bfa1cdc5ac92f30c2e05a20a8c147164605441558b6282a304ac0778b6500f6117439b8b4d02862d620a3c6f502572d7403d80ef16ca407c0a38b63166a18b437582ab08b103be03d80ef025a047406f8e2481df473437380ef00f604ac1608b2f0ce6057c0a8863905ed05464b8815101de2d74373807b02560b04597867302be2d8c08e81b110322d6424282ed063a05020afc62d0c1e23a4935815f0da5054614e82a3164605ac5b1412b96ba04740958b5903a600fc31682ab24ed04ae09583eb217e0bda077c4f100f60474096815116460a740e286e501de45841234151969a1b9403d863902ea0b0459786f50ce60a9c3698b63075218042558169021e42fa077c07b01db037c4b880b1063a35ca022c0450f5e2d7206fc0452765036637a8b5c808b01ec0da804512e2280406c8223048e0a9436f8071164600a408e85ce81b30114a348970808b28043df818d008a035c0da8b63007e1c5c3e880d9054a1bfc59140d9a8420b345b24045831a01140c980d716c61c5c3e7866f244d011606b804516c61c5c3e8872902d901160da804505560d0c59a8061099a1f443e787d30fb21ca43378f9901be05440c280d901da03bc16a8b2308d22c321a1c3430ac2193c2998b64868706345a68b63007e0d0c1528a011646180409183a286872d8c07d8a00863b027c04d8b3e84e30c74138430b93ee127418540ffa48e03fa17dc1b3013a0bea19fcdc502fd0cde3848197102d0cd645c92fa86670f3c9d683d28663493c89984ce865f16d498c432d97f2001a191c67b117d0c86166848e821f107c087431f868e452a097c50d025d0c7602484ea863718c419642bb8cf60aea18bc525074d033e00a80ce86130f2409e4131884e04c2183c29d01990be6010809b0366343a0ffc1ff07a50ba603888b4859f252c2be42cb807a16da0d5c1a1035636aa0c0c09f12e602844ac40ff81fe2d020bcc3e50279054e36d831682831f443e787290cde054c0c98180819b03345298a4f028227d42c585a702b20b2c78d415b859e06d424d858b0b521adc8834141819a294c0ab90fb149a0504a34926705361d445284141828243ec52689350426293c432886722f601d45064141a1f629340668a53146213440ab413d8dda091c8a9412b8c5a2062073c157025a0c22066ca4f02b2063452891cd019a039c87b942121f606bc0d0829b02ae29340ad8b1d12b63cc451f82e9149629241e7832710560504416844d238e0be40c440e7a39a24d40ac89f50256055a066c13d126a06340ac8a4d1e62055c1e780cd141a1ff46e28dcd01ce27d405980b10b75039e3fe8a2302ae1b9c0ac91f51462225490540cd82ae24d4527818d14a2153c36e815905aa16d407390f728420ba40cf82a51446188c066823703ee08c488d92d51462099490540cd8eb61d6438380cd22ae19849bd40e7926a293c0ce89f48077056479884e70075019612b803ba84a05641ac834d00761b240208403060e1e84073842308aa001c79c8f3b1e7a34b471291391e52369c080806502f21c82183c35926de0564509830702b2284c1ac86c908060d340a784250856001c79c8f3b1e7a34b47a08f3f1e52142c09785d9262a181201dc03b28d24d0a01dc03b069a0d649b7815908aa2944509929f24560b6ca3483a50d8e24341e7430b9b622bda184c5b31c750c1e22a8a508603056427f815685fb034c78b42fb8b120ee217cc41f1b5d0bc64aa8af9106e2a7a173cc25135e09345c842dda5f605920a2c20b00420bdc0a293ea8417008410541458042051412689ef058b501458242bb840a0aea161c3b70b7216f43d4428fa1f60a1614583d284d31b4c88483ef0cb1032e0658bce829f0864a124147828e192c03d4147828e37e4933814f0635088e9338b62828f)))) (q (q (q (ReplayFast.packedGroup 6 0x30608e82c101b5029e5f394051761023e0c684c900420a344f98b3700961ff44f040678042019c146806113e6248c58a90fb0bf62cca033c071124647d4033808f0f5e0eec4d48a4128c62eec5f18acb0c5204dc14e80da811f019c03891f512460a4c87d808993522eec5f18c1f05062b2a033c071223a07dc90481d123ea248c0338a21145e096c0c681fd05121dac4ed877505820aca033c071223a07dc90481d123ea248c0338987133204dc14e93d704b626b414383bb0ed625344d78775056d019e038892323ea4824264806703c65084482406780e2248c8fa920903a2022488e80670b82035415583bb011e1f443b680a717822aa42688bb0814f1bac09b829d282a09a2047c4c922ae176c0ac4089977a2f949eb8c23077606645664071941601c4173942121f60eec152808900fd01c603890fb00fd01c65058071054a0aac044c089171e308c12689ac81130224a028b6b049a261a044d405177901c650584c90cfe01c480f936f254a1c3203fcc1d135209345c64071929a2b341268a9880030a2c0008071019651a2038c071000203e202bc4fd0a724c6a029c159019a34ac0a68efe805312cc08487e702963c5a00ac57f06d619e42594001a8d2000400a82a0800306f407980f5018a3a4c77884c700fe197c933813500ae000402980c307020dfc044802903ea0cf423282b88113473495b402981e600a2029c1bd061203cc0479104802b51a48e6926701e6091c0148401054a43f40e4808924ce4adc12383c5119e04d400082e900260e0400a90fd0612014c43083f111a5014e0de80f324ce233c09a8001048e0ba406380f5012a4adc1e2807f00260e041b180531bd2015c184847d085a12cc0b980a7058e2b5a053c0011f5a3d7413a8e5081130fb418d80a71d2501fe93381bd01e601fc77882d921ee0b7c36180c101120af46f48028818306f487b82d901e601fc32f80f524ce015c1848029054a4adc57e852728660412047c13500020d8a044c07f00ae08c40de90f705b203cc32f8e9324ce022495b802880ff06f416c80eb01e601fc0868029054a42c203fc1bd05b20a840ac81bd21ee0b649338135000203cc06b81570bc2100c11485c701a6078c5b840638962255c25b4057809a51a2021c0210b1a0302020c589019900ee2c4815680030a2c000816d000e14a402086c9069a0f140fd84e701e6035c01d804300ae0cb4031842b084a01fc3179063073237f48678087100a2b8a03fc1fb065a03cc00381c70612172431f906702f207d2031c08f0b92142c31f8d691cee1a5c816405781e6139c145800102da001c06b81fb069a1b24021805700c6001c03f808f9ce609fc835407f8682035c2e481c30a75018e73a90691ace41b48158633004a05f202bc28b000205b400381fb00ae41b413e8fda80af1b2421580d701e6139c14581fb069a00040b680430076071c02b9063073203c46fe40578b920b2c0704043800e100c79f8f411e7a34b47948a130a2204bc03187eb004a1f84712842b084a3cec79c85d90c090006145834d03f6139c07980d70f42000403f80570c7a1b240218f3d1a5a3894794850b004a018a021c0d701e6139c14581fb069a1e84214817508460c14000807f0086064a02bc6c9051614941e28429084606148e6808e8087035c07984e7051607ec1a687a102ea000403f83c502b20e640218dfd01d6015c867404381ae03cc273828b03f60d34000807f0f4205d40ac8399078a0c242e48043037234440758057810e15e40d288c3034e078c02b41b981ae0a2c0fd834d000201fc1e2859703723b7c47181e31d5506e62e480d703860c7a0c9c1590c5e0e3472f8d5711ca406a0c2c0d701e6139c14581fb069a1e8421481750a4a0c248e681278c2a0fc4084408fa56e233c1be808f1b290406066811d02ad000601d87a10a4a0a2c1a681fb09ce0c2407980d70d9201042018429084607d4003817526ca05e419580011c4a09ec78a400186821eec0a6802500021c2c391810104f63f6a080c5c920b204047ec817b024d05e6070804303ba077c0b441759ac639c48319065204e239479d416d80e200a20b5d3311ed105a63c588c2828f094c0fc875c820742540f281ed000e0d6c0b48147284a01c40f9904b020609fc9a18e62828f05a40f6825902d604b40f6816904b2051c0b5c049000d051e29481ed212a0d441ad8065045608a48ad8425028e51e20b4c52903da0794a10818d05b6233c95b86c507563cc400580068047142c011802109c5037e0039399065a18fc06f40f381e601c412382d882bf1d8c1804051880604b400380510092342c8bc840e80a3100c09680510dea100ca1084b6801f186c1e9400d8a3a079c0f781cf23720b6c16c84e1001a003c36286c3033e068414b815f266a085c106415f857e09941384031807e4fac1058031049a27bc3958b0482a350849a941479af20cd20a2c0d5094104f624b84a305e104e608e8aea81cf126432240e5831a31ac0728c6d21f6508463382a514c650145e840e5831a19fc0f48617025a02fc73b406783b64822026c04d00cd02d6155812a80cf43ec155942500ce091c1e9812b1e61013610c804c80ef19fc03b40b3859a4662035c12d118a38ea00dc0b300d6300c00d89b100e202d200dc0cd036e02cc06682a517860aac61b801b00d6) (ReplayFast.packedGroup 6 0x65c9fc873480a70214798822f1e7e00dc00d84030452094c7218ec11e1a00b43eb8781213a427c87d8e4301c200041d08341225a3c441d68f0f264a3a240f181e500a5021678a8f31045e00dc0e5801b045243ec12980e100020214710827504f60a0477b8f011e4e37a42f381ef03da0b0c1b182a90ca6099c19484f70671021600080e10072094c07480ab04960212055c27b049602aa074cf3f071207bc0f684dd1e5500de0748f3101d2006c1298037085232fa01bc18d006d02a60668a770b1229ca01bc1cb006e03a400d822904a602a40e5801b01d243ec21190fd256e178c11687e7024e3cea054c43501523362074c229048205b400d90fb08464a7c0e58229007202540c68de921fa4adc2e385e3045a05f415280e90302155c01b8109058e3f2a0c0c215015903a60e5816d031a37a495b817d02fe23d416b80e882fb0b640d0891702f309e4003416da1f606340ac806302fe05b401c822f0472085c0ff8dd482e71bc442a416d80c600e487d818d02da0a940b94175a0923ac40a38ee282e705fc11c8217096607fc2fc86a082db43ec00d841d00720b6c11c84b30d8608d2031c2290481017e28990f30fad006e00d8527007208bc056824b0106017c0c686190bca178c38d90fb11d9017e87d84b7056d006e117805f00c600e4156824b0626006a031c6c904a63fcc02fc18d00c6094c117822902da43ec12986c9096e0dc402f85ed1c5e0abc31b4063845e1aa492e818921f6018a0b6c18d02f2090403780e50c56508497a824d054a05b40be8173030205d20bcc06f01ca0904315824d02fa02cc0bc42418482078c45b42b7831a185c373844684ab063406140c984aa03247d242af8c021bda153cd7d0bd239d212ac47d0192187c1c78f908497021c0564225839207620cbc1c920fe02b2034c62123ba065c03441df807202b20eec2c9024a38a4710938f1c45075e0708e4c836318948ac41a98dbe0cc202ac34100a9008e1c8802280ef100c03b40ef808a03ba0a2c5c10289067602690088333011438d4183808a497203ac19d00e905060d88140803300642614181853e075a09dc3470871028e0d483b0811f08941d5408981c23cc203fcffb1ff20d243ce4071850a460a034c2af1061017e034849e808b023c008403f8306112201ac5ff1f390046008808900fd004601a85a7006a004400082850caa02c40ac802100ce37bc01f93dd030100460268011057200d400082850cae18b48b980710a42193c09d40118dc600d402685810a8e004428b855b00020a1412a878d0162056401080451bde20d403d824b013e4e8c0da84990146066201ac2cb009a00d40e381f300be07241538001124e03467bf806680bf07cc02740358a4607cc15b8067006a013415f82b928420a1494080d1284a50c201ac523009a07cc02f82d5057e0ae40ee8285286200d46ad405f857e07cc0268dc10572468c0ef848907f2017c2b9828510f50b560f9828c85970afc026936e857f07cc3a2804d2842131215cc04f03e90ade0f98000854f07cc14240dd9fb235042e480dd1b9d029e086867f025a185c2b7817280fb01f4053416f82de0af211ec23d04010a86000828502b2019c7fc824906923d4214acf7f05190a4e03e8363051b019c000428b95622c042978abe8513038414483271219090e872836100cd00060008242826700040994031800200c205ac001016904ae000812a801f0004007413d800204f201ac001006901ae000806a8513000419f428780020c32141c0010665082e000820a830300040c0411180020442116c001045908d6000823481d30004074427f8002183213ec001088909e6000829484d3000446e41ff800207fa132c0010f350966000888481270004049425380024d0a0dfc001037d092e0008dd8848f000446242398002510a115c00123fd088e00093928433000499f421780024b52056c001015902c600080b0841b000449c41fb800225020fcc00112f107a6000892a83a700044b941cf8002267a0e2c00112c1070e0008930838300044a441bd800225da0dcc0011305069e000897a834b00044be41998002259a0c9c001126d0616000894482fb00044a84179800227020bac001131905ce00089be82db00044cd4155800224b20a6c0011301052e000893e826b000449d412f800224ba086c0011285040e00089d081f3000449440f580022732079c001132503c600089ce81d700044bf40e180020f3a06dc0011279035e6d0801a8193187c1cc8b4480e737bc039861708523e54125838f214a3e2a039c0730852185a039c04d1ba5013e064804f048607b437a404f80660324039804f03e2019c06b81032861035e0f686f501920f4a06ac6270205032e17290dd0d49031e39c91a6818b0e5c32640c3a3c211e2060c4551405029e1b18066811f013437a4089809a508203fc1fb0c6901c6a18835f00cd01560f2805480cf0a2c033807121f6023a038d0fb014e01fc03880670111029e03f807100ce1ebc4d48bbb011e2b2c09b829d01822f8a03fc0670ffa0a9437a807e811f008403f917b166501c6149806780ce13241e8808f00e245ec0538a2f13b60b047e440a7811e01c48bd87fd031a029c0618bbf130e0a8c83b87d10f9e1ca433781551551030e0c6808f00e21ff48bd80a7026e0a74a0289ad159e)) (q (ReplayFast.packedGroup 6 0x7b4148800a801b011400f800d03da07c450980d502b20cb406f827f01b10036018801f001900c60f686f500a6007c0f681f1038e016402a806103a62d7c501807b092a00c419b4053803e07b40f881c700aa2d3a00fc085003e07940f684e1134e014416c82db0c56115c07281a10d8a09348d08052810b04b400fc033003e449400f81e503da07c40e38273010a442a00fc01f03da09c2042c13f09c205e200fc08501aa00cc08a806d0396007c21f4085801e011411840318dea01540f282d909c20b6c0d080ed0061020e02a806081030a8c845405580aa00846d380811e2a3cfc10d823f1d8502060108d4c80f301e487d8c2080f313241464077817e39dc03b80fd190501ae08f824680c742bc7984053843201aa015c08300564a7c132805300720d9c14a402b831a1a7c34d8039005612b4031807904a9018e04890c3043a08c46f7807b00c62c6a03cc56b02fe3cc2031c6c91ff20e5c12b402ba5f61a7c0158063046100ae0c6807923c210a4216840309ea159497d80390d3e19fc058808100f637bc7fc8b1b00560e5c02f40818d3e041203cc05300f2184c258407980a600e434a869b0962182c6ed8325011501c697d807880c7021c040405389be00e601c806301c100e601c805302e20eb40388535012a43ec04240398072092a042c69f04624254042409580a61a6c97d84ad04a90216142932b06c501c6293869b00a60c3c34f8507224e0dec040932b00e25082041c1ef284102060ef823080a70ebc029877880e307bc031828501c2163c26e40638d3612bc26b859b04a901361298063009a0aac467404d826204b4216803d10c2149c0b48129267a1e840318d8d009a0aac87e92b70bc60e0c91582630ec60ffc09382fc80c73634293803d009a04b4216860b00c6080499e93130252041c89180710cda0662038c4fb042208c2031c12d0c16068c14c40538956038200ac01500c6014c294915b197d018e2c7805380c6014c6d34063801e425202dc6c9029e3cfc0e38a1300b6369c032805300ca071c02d80d508561154086826d13d5016e06a8253001e030402ac2130161014e1cc8f3a801b43ec058800d016a4254790800d0036011405a8f3f05563cc40f780e101fe000484a8053008a2edc1a08f3f075a3d046d38d811e7a3cac2fe85f7189e23ec2a485670195014e006909503de07b4149400da12a015400689a700a500360ac8045050a019c027800d016201fa029c05502b20084022800d0162326406f800701c2014c10540558036011479f84570002242c4d38a1301fd014e4918df8803706340228113284204ac02280b100364bd4029807b1e2a0b040e2809f1651014e79f8227212a0314786401b9b5a367c14082771ae64c4c6cd4015808a3cfa007c06321f608bc00d800f002a072c0298f310072092c0ab80ad0102038401482690625014e04a8253045e00e4114801b001e00540e5824b042e08ac2af80531e7e19fc10980551c26388c1608599220238843a980890e020e84896838d1e62389c0ff8429279901560bd811d058228dc51c81c324622822029ce4321f604040c58f3103fe0224014d04100b5005687d8029001e063410b805302fe00e411480ad0496006c11780e1050a243419480148053003c10b80390452092c00d822f00520052029c00f003608a401c8e6f0ef64f3200ac18d03960054122904103b100560bf80150c1603ba014c00f007208a4115855f042e092c0ac801b045e094c10984fd0a5608841358053146600a40ac840300e2019c0278055010901c60ac8403068213647fc824903ae00b428782ff0f021e0c3da90970aa606b4772816b2065014e01c84f30496035485b855d06ca150c12490af02e900de1b380d0805307c429b8242802b19b42bf8506801f0634041805302b200dc01c822f002a0a941d2800f010e0a3c51940158106014c0ac80370036100c114822f012a00a400a81ef03c607b47ec8d4101d21624038930d21f60904143828b0c9223ca038c02900a60564117801b080600dc041801503c607b46a081ef1fb203a42c4822921f602ac0388e9d1d2e0e241078e9b075a3a62038c48b028e3b3200ac0150052020c0298159006e00e411780d3265e16247e7822f0072006c01b805302b2020c125836b0952003c14240298106014c0ac8037007208bc014811103ce034c99790fb001e01c2069c24b1ee900a60f180d2802b020c0298159006e08a401c822f21f609041d2817f010e005401440d38106014c01b8039045e04440f680d2822305640ae800b1ee9034e0418d4100a600dc00d8403045e07bc7ec80e90b9243ec0698c7e81d306742458ea281a729ec08c8c828157056407090cf010b3fe46aa865b0916087a041c0390496014c01b801b045208bc87d818d0106003c02782a1051e0754121400f807202b41178053045209040c6817f05b61b0c10381970d8a0b640d090fb0496056401b81cb0036094c007808503ca46840058c7d01c20d54486400f85b61b1416c81a100a608a4120818d02fe43ec01c80ad0102092c01b81e7001e0a5c0058110810b085c0fa836701c2243421f89172551020e120817f21f600e405680830456085c12581ef03da0a941508735010a0b5c12c814905120d9a042d0fb012a23d41698d6e80a708a401c808500a6085c05680d30106) (ReplayFast.packedGroup 6 0x1dcc0218a090d224bd43398205085207bc0f68ddb064a0a4a021c2c122ed00be12783df0dbe01040dd803909920044028811d009649d4021862b025a2ddc300866514ba12548e4802f1e82118c0a0805d1c4e00ac17a809d03b90146a028a94809700fc12781bb023a010c5bb8b73089212140a0809d16d9010e36f84c9002204dc45882e30bea11f43544041807203ac0a681b90dba07040da80410fa2093c0de86ff0005010607586dd0b3d00e601c81a700720534075858924c6070201dc05513dd00e601c8aa300762a8402087d10f9e20343f180430b92012c4ea85fd0d120202025c0410fa61fe4264804a808717f4021404b827a055a021c9d505461232020d07713a900ee55084c9002200ea01cc041093600e48ab84d10f9e19bc0218b8514360c840598ba32626517a021d01f019901060dd81530f9e1f8c01c8041281e286a020c5890936296201ccbab203e2862016c055161500a60c681ef284a079c1a783570dea0b6c16c84e10d8a1b1c0d081a3052e0efc0bc8088804f14d40d580568043019c0088159050a01fa00bcb75174a0c545c64009819a020c02a941b0992000c04f80b11bde002401085890b1a281403d89fd003a126440f89ef0f9e1e940c68a0300820da41cd82f5002e12b46fd4017802227e419e84650072005a010c0030162027c26480111bfd002626480030162027c6f78285068206ec370848126c61f343e787d30f821e947cc87f9005201ec425884d004216340218c9b05e6038c1cf850f004e1adc2d885af032a02dc05c800908c100a600193630f9e1e9433787cd0f82027c2409231099202c46f7828506821b840b1881326c200a42c6885310a227bc0c68a0300820da422f839b081a00b2020c58d0992000c058809f1bde0a1407081bb0d5605141888327035a01a44fd402d8b06161c0b193630fa220343708389005a0bfc15887810cce1cfc17082810a92190a014c003013e4d8c3e7866f26c21b840b184810f4a48c405884c900220e7c1ce82f506d20b841648db313de012c79f400383f603e403b80db02c6014406690fb029609f487687cf0cde000c0f480a105924d72001c0030082061407c90fb04fa033402881fb029643b43e687a7002201dc06d818d21ee068c798801f25f600a40aa817f237e1d2c0c9402980ee43ec008801f25f6000c07c827d019a01440fd814b21da1f343e080db22f60ef40e1918f0325000e020818521f600440c6810d00ea000c0e180290d21000e87d828501c203e413e80cd00a207ec0a590ed0f9a1f0438386e100ee036c168866922ea059c1b483d50116025c00185c502aa05143174075831a043487d814b050a038407c827d00a207ec87687cd0ee601dc06d80910052070c160921505de0212014c041030a43ec03a86e7050a0384008867325ea184c015842900520c8ca1080959bb607b40f540918082061487d801100a203e43488fe10582070a020c1fb019a43ec0a580f90022014403b867f0b12056c259871103d234140e1917b0082024203ac20d21f6063403a814a80a301dc06d80f9090a0142048c07701b6198c0fd86e101f24db43e187cd07aa025c045818d0219022e3118621025e42fc09a4085825e4eb409a407780a203e403b8185059a07ec0c6810d0bfa19040664077a1f6052c01f820d031a01d6018810c80a343ec0a540418b6a0552018c031010e1b7c30080f9037e27a44f184490f121c1c14d890f0ffa01b44ea4031810e180401880f913d211243e8880d00ee42fc4eb4031808200c40438601080603e44f4884b109a11243e8880d00ee275c31c8051104a0a9487140518dce132400886730d224bd43698075021e23c49bf85c101ae0384058809f1bdd010631e86010992100c30b808500a21f44406807700820a0c8254085810e03e2028c1bb08924f9453d4041825e28a442d885d145a124c2748827143e02144f840318806180431e80310c2e1324008805103f601040c240518c02022c0dd84cf0fa2203403b809114521ee420c83d5217e02440dd808b080618f401886170c020144534408580ea0212048c0910c02100c31e80310c2e13240088041808241b2048c601011606ec26787d10f7210641ea880d00ee100c31e80310c2e28b485f8a6d00a306a414d8050811712440664031810e00c423e847f13ca19c40cc40318c02100c0cd84030c021b7c26587d10f72106c2bd82f509920044066812d011600c419d408b807239c2043c6df024a1254201863d0c0204b473b8617036a118c1728a5d0f9e19bc3e98f990fa2203403b8741049e06d40978a1f1452216c17c89f1036202168bd8a0680ef0a7c0e6406d849a16d43ad88030fea174c0e8854700b3002c0fa40538c26182c100403b80763cfa017c6e1282600ba027c09d01cd00fe33884ad03310026175878105fe0f741ed80088067100c03b400b8016013a018c00f0161007e0078230801b09e40fe801f053a28d4559400b83da001c018800b0c7a00340f6803303ca01b414882190dea508427090fd04f20f7c2f180bb02de18f410c932f00b200fc31e82a3123d00c6005863d001a07b4a108de8801700340f6800b0a4e4dbc0a8400b80160794036800d03da00cc02c86f528420a44270936f0a4e47b4467932f04320f7c05d801f102e11f40b48c7a803f173453a400b83ca))) (q (q (ReplayFast.packedGroup 6 0x137487e842111650056002933d025a4c4c01e842f00b616b4043400d800a004c885810b020e4cf409688612626072c007803d28421bd402c81f30072015c0068367002a4adc216844f1b2a208c08483ff1b160bf200ac1cb0dea0174041808d05b50036034805900ae00e4002910b0216041c09681cb001e508437a81f3085e016c21580651b2a005c08480c9006a0032009c00503e60134096933d00261b9c02592f500e21a8a009c1f303c6072c002803d0252042c0839313025a013487d801f0026082421883631aee038425983291c0d004e0f9801f21f6078c0e5800f000a00f4094810b262604b4152804d085635dc0c78109002a01bc2f980131386094400c82bb00c60092009c10704d2068c2df8012802b0384044904d209e37bc6ae80232061004e096842b02164cf40518093021229aa002c00b000a0164002942103e6072c0e48015003e4dbc16c82db119e4adc6f490fd033e068436186c7122e0af408b808103c2004c0284015802a0074015804911d500ae0028006802b001422b936f001e07cc03480150092086406e932e802b01a401c800508ae4dbc00794210dea38ec049887905021eaa002c01503e6001401582ab00da00c430b86e7018500c6155806d054a00c437392f5112a2152018c2ab006601ac12680428057005415282ab039600ac023859c805707cc027803a800b00540f990fb031a078c0e580050dce43dc2238031033e060c03c802b0bca23b2002c1f3002a00fc0f1806f054a063487d800f001600e430b80330126038400240439cee088c0538102806700cc072403f807207cc152803f009e4a5c2ce403f802a0aac30b803b9e822a140458e42802b003c0f98015007600fc00f82dd03e600ec00f803f002a003c0058213054a072c027860b1a463cfc87d867f08060d9c1b180431e42017c2b28ddb25c214fc1948171070a057a027c6e725ea060c44a8cd88097078c025403b802a003c00581f306ce0d8c15581cb00764d4c00f859d06e6056201dc015054a05cc21b4015801e078c155803b21ee068c02581f3003e00fc97d90fb002a0564036826928f1012e87b81a300a6060c018403b85560c14181800f03e60a6c03b801f21f600540ac806d009600ec21488cf256e01cc03f801903fd012e155807703e6002c007801500da056487d801f005a0a940f1830506060a6c0258205040605cc21a844f096619f48c58597074201d4048804f1a3635f473990911ce9024608e81210122177203ac365019e0ca403a4091869a024412685c91aca04ec815409196022bbc57f843b15f1012e0ac8925054e1d9c140804a80ef0aac15281e3001e002c01c806f21f603846a8809280e301dc00f4015802a01c465f408b95d217f472e8601027101c621483008087010c6c5405d80ba0382016c23300590076119801c802f01c400b4087846605e2029c053002d01ae119806a810b138400b4083847a005a040c225002d01fe119833480f31cf400b4077846646d200cc233003101d611982ce80df482400b406d846605fa034c7fd002d017688e801680af076c00b405184660842027ce63054e1c9c72d404b9f823f6c1c88dc8808f063491a404389ba0382020c067000343ec000403b831a0c5a01cd17b002d00c64ce8016805f1124383806c805b0074004402581ea03cc07882b5039d00760668017000602ec87d8011003a093c87b801f035e068c0fb8025049a08dc79f875b0e0e1c740718399013a455c4f34025831a005c00180bb14e629e451489e90dbe00c4027849900de05fc8ac803f0f9a4bec53787a7237e207452b8a69064e0f0200ec011003a29cc00f81f7031a29e453d8003037e054c3e7866f0f9a433436d849710ee21d405d834113d213bc166802d004a031c04c811b0d6e0c64023823a803b000c008824d1e7e02a42c4801d13d9005e87d8016805b027425182cd030d005e0c68017005e00ea00bc011174a00e400b862b005a0144020803b25ea1b7450b85f5153e21bc0bb8b74805b00b400b862b034a010c0c68a17054a00ec0db81230a9a2dd200bc04b002e02c458581a500222a7c04d82c91b9d012e00b8b0b174a16345c94017802e43dc02540178072063401d8a17034a010c15280170022007c10282d700961a4497a867308520252025ca9f031a00ec50b8043054a2dd4a328ba8808700e450b8011003e080ca1082d905b62a7c5d4819f0d8602cc15e803d014900ee01d8ba6808301045d440398072010a020c02f0081010e87d804b142d00e602180390096014402b8baf175206e40db8bad154a1bd40b082a516f60c5412d807901ee02f426f83c31731015e01c804b00a2010c87d8011174e0154585824f16ea007c12d8a9f03ee459c16087770565014687d83bb1751012e0c6803b805e00ec0204039a1f6012c54f818d0071012e02190fb009613440d282fb1725012e5d284d11541010e54b81f9036606345c28043005e2e045c38b830dba282437a82a3054a04742fe873716d24afc5bf886f16fa050c3154043831a43ec01d8b80808300e45d7403b805e2a8c5d586e11436093c2c28b78805f00e40178a1d008200e401786df037641dc3e880fb054a1bfc5bd402f805e00ec1518007054a0154162403b807600be37386df09920044a10801f03ee00bc4ea80870c5600fc50a936d0f9a) (ReplayFast.packedGroup 4 0x8c02a801f023a1b847128585002e04b400d80128023015401180110032000415582a51e7e162400e401980aa4dbc014800780d20064003402980464dbc01386d9005d009e02a80270009008e02a8022804f03ec0054001800202d2004c0010011006e000801a804b0004099402380020182010c0010b85007e000807a803b000457e4019800237e200bc0011b1900560008b6080270004593400f8002074a006c0011641002e0008b5e800b27fc000c00d03de50840c680050016003401481d503de0974000827300ce296c13780ae8003063400281cb001a158c0f78a7d008a007c000803d004e097c30e400d800a0104002942500164fec01b8005051d00060029425000a003c0058001002607bc0064013800a0004033800b031a004c0ea8a5b114e09ec0574013800a0004022800f001607d401b807d20fa0592000c0050001003687d8020800b00140f88005001a15840f980130a3250842ae92b703ce0214047802d003e0064043910b08a9004e009800d0dea00142b080290a8e079c989910b010a0a440968933005a11f40438007265e086419785cc8027001400680130092079c04288eb0059004e003800d83de0016005818d000a004c02c86f5284200f40e5931322162184096933d020e003400a83630a8650b40c890e304c2)) (q (ReplayFast.packedGroup 1 0x4a002c02300aa001c152818d0022001400a800b001a06dc36e81370c46007c2a8811d004222c42fa801a800f008c02a818d004e1b8401780068027) (ReplayFast.packedGroup 0 0x87d80550002000c0c6800f02ee0092000c009000a00440038001054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28161 : (runProg 6 (evenMask 217) (s28161,get4 s28161 0) p28161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h78 h82 h84 h88 h90 h94 h96 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,Z7755,(R u1 Z3 1)⟩,⟨Z1053,(R (R Z4949 u76 76) u120 120),Z1053,Z1053⟩,⟨Z2135,(R Z5753 u102 102),Z2135,Z2135⟩,⟨(R u26 Z2981 26),(R (R Z7030 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4127 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1307 26),(R Z5075 u78 78),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2350,Z5871,Z2350,Z2350⟩,⟨Z3194,Z7172,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),Z4636,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1737,(R (R Z5191 u78 78) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7502 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z693,Z4811,Z693,Z693⟩,⟨(R Z1920 u102 102),Z5450,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6917,Z2753,Z2753⟩,⟨Z3632,Z7644,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7778 u40 40),Z35⟩,⟨Z1090,(R Z4981 u76 76),Z1090,Z1090⟩,⟨Z2169,Z5785,Z2169,Z2169⟩,⟨(R u63 Z3024 63),(R Z7085 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z267,(R Z4280 u102 102),Z267,Z267⟩,⟨Z1404,(R (R Z5099 u78 78) u120 120),Z1404,Z1404⟩,⟨Z2367,Z6095,Z2367,Z2367⟩,⟨Z3224,(R Z7349 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u26 Z473 26),Z4720,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1788,Z5348,Z1788,Z1788⟩,⟨(R u113 Z2573 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3413,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),Z4847,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6949 u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3668,(R (R Z7680 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4032,Z7817,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5017 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2204,(R (R Z5808 u102 102) u120 120),Z2204,Z2204⟩,⟨(R Z3092 u44 44),(R (R Z7121 u40 40) u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4364,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1506 26),(R Z5136 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7400 u88 88) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4748 u76 76) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1818,(R Z5388 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4888,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2029,Z5616,Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6982 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,(R Z4076 u76 76),Z7842,Z159⟩,⟨Z1277,(R Z5038 u76 76),Z1277,Z1277⟩,⟨Z2318,(R Z5835 u120 120),Z2318,Z2318⟩,⟨Z3124,Z7150,Z3124,Z3124⟩⟩,⟨⟨(R Z376 u40 40),(R Z4504 u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5168 u78 78),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2509 49),Z6563,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z7464,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4787,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1866 u108 108),Z5414,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2693 84),(R Z6867 u40 40),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3547,(R (R Z7600 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4914 u76 76) u78 78),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2104,(R Z5663 u102 102),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,(R Z7728 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R (R Z7761 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z1070 u81 81),(R Z4954 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2143,(R Z5757 u102 102),Z2143,Z2143⟩,⟨Z2994,Z7035,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4156 u78 78) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1363,(R Z5081 u78 78),Z1363,Z1363⟩,⟨Z2355,Z5991,Z2355,Z2355⟩,⟨Z3198,(R (R Z7309 u88 88) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1760 u102 102),(R Z5318 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2541,Z6703,Z2541,Z2541⟩,⟨Z3353,(R Z7510 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z697,(R Z4829 u102 102),Z697,Z697⟩,⟨Z1930,(R Z5464 u102 102),Z1930,Z1930⟩,⟨Z2767,(R Z6932 u88 88),Z2767,Z2767⟩,⟨Z3639,(R (R Z7655 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R (R Z7788 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u82 Z1108 82),(R (R Z4988 u76 76) u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2179,(R Z5789 u102 102),Z2179,Z2179⟩,⟨(R u127 Z3045 127),(R Z7093 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z285,Z4299,Z285,Z285⟩,⟨(R u84 Z1429 84),(R Z5117 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2375,Z6155,Z2375,Z2375⟩,⟨(R Z3228 u94 94),Z7360,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4733 u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1797,(R Z5354 u102 102),Z1797,Z1797⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6793 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3434,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),Z4864,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),Z5505,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2804 u102 102),(R Z6955 u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3683,(R Z7689 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R (R (R Z7825 u40 40) u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1185,(R (R Z5022 u76 76) u102 102),Z1185,Z1185⟩,⟨Z2230,(R Z5812 u102 102),Z2230,Z2230⟩,⟨(R Z3096 u44 44),(R Z7127 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4444,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1517 26),(R Z5152 u78 78),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2454,(R (R Z6475 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z7423 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4753 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1834,Z5395,Z1834,Z1834⟩,⟨Z2652,Z6839,Z2652,Z2652⟩,⟨Z3505,(R Z7565 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u84 (R u82 Z902 82) 84),Z4899,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z2074,(R (R Z5622 u102 102) u120 120),Z2074,Z2074⟩,⟨Z2872,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2872,Z2872⟩,⟨Z3746,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4088 u76 76) u102 102),(R (R Z7846 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5044 u76 76) u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2328,Z5849,Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R Z7157 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z380,Z4560,Z380,Z380⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z643,Z4792,Z643,Z643⟩,⟨Z1871,Z5431,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R Z7616 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z4918 u76 76) u78 78) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2109,Z5671,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z7014,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3795,(R Z7732 u94 94),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7765,(R u65 Z23 65)⟩,⟨(R Z1075 u81 81),(R Z4959 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2153,Z5764,Z2153,Z2153⟩,⟨Z3005,Z7066,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z239 65),(R Z4172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1388 u95 95),(R Z5086 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2359,Z6015,Z2359,Z2359⟩,⟨Z3203,(R (R Z7327 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z449 65),(R Z4684 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,Z5326,Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z7514 u88 88) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),Z4834,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z5472,Z1934,Z1934⟩,⟨Z2774,Z6937,Z2774,Z2774⟩,⟨Z3645,Z7665,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R Z7799 u40 40),(R u65 Z63 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4993 u76 76) u102 102),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2183 u108 108),(R Z5797 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7100 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4304 u120 120),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1466,(R (R Z5124 u78 78) u120 120),Z1466,Z1466⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6275 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3234 63),(R (R (R Z7378 u40 40) u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4739 u76 76),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1808,(R Z5373 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z6805 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),(R Z4869 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2007,Z5588,Z2007,Z2007⟩,⟨(R u63 Z2811 63),(R Z6971 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z7695 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4057 u76 76),(R Z7829 u40 40),(R u65 Z127 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5027 u76 76) u102 102),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2240 u108 108),(R Z5816 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,(R (R Z7132 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z343 79),Z4468,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5156 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),Z6535,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R (R Z7437 u40 40) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4761 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1848,Z5402,Z1848,Z1848⟩,⟨(R Z2669 u20 20),(R Z6849 u40 40),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3521,(R (R Z7573 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z917,Z4903,Z917,Z917⟩,⟨(R Z2081 u120 120),(R Z5635 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2883 u40 40),(R Z6991 u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3760,(R (R Z7717 u40 40) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4104 u76 76),Z7851,(R u84 Z186 84)⟩,⟨(R u26 Z1291 26),(R Z5049 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z394,(R Z4592 u102 102),Z394,Z394⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5183 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z6635 u40 40) u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7488,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4796 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,Z5437,Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6883,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R (R Z7626 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),(R Z4939 u76 76),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2115,(R (R Z5677 u102 102) u120 120),Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R Z7018 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3810,(R (R Z7743 u44 44) u108 108),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R Z7769 u40 40),(R u65 Z28 65)⟩,⟨Z1080,(R (R Z4963 u76 76) u120 120),Z1080,Z1080⟩,⟨(R Z2159 u44 44),(R Z5776 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3015 u90 90),Z7080,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z256,(R Z4184 u78 78),Z256,Z256⟩,⟨(R Z1393 u95 95),(R Z5092 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2363,(R Z6073 u40 40),Z2363,Z2363⟩,⟨Z3214,(R Z7344 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨Z1782,Z5344,Z1782,Z1782⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,(R (R Z7519 u88 88) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z737 15),Z4839,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1944,Z5487,Z1944,Z1944⟩,⟨Z2778,Z6944,Z2778,Z2778⟩,⟨Z3652,(R Z7672 u40 40),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4012,(R (R Z7809 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1154,(R (R Z4999 u76 76) u120 120),Z1154,Z1154⟩,⟨Z2187,(R Z5801 u102 102),Z2187,Z2187⟩,⟨(R u127 Z3063 127),(R Z7107 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4340,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5129 u78 78) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7390 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4744 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1813,(R Z5383 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2624 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4873 u102 102) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,(R Z5608 u102 102),Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4063 u76 76),(R (R Z7834 u44 44) u108 108),Z141⟩,⟨Z1235,(R Z5034 u76 76),Z1235,Z1235⟩,⟨Z2305,Z5828,Z2305,Z2305⟩,⟨(R Z3120 u108 108),Z7136,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z356,Z4488,Z356,Z356⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z5161 u78 78) u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R Z2501 u108 108),(R (R Z6549 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3266 63),(R Z7442 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4766 u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1857,(R Z5409 u120 120),Z1857,Z1857⟩,⟨(R Z2673 u20 20),Z6861,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3540,(R Z7584 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z4909 u76 76) u78 78),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2087,Z5648,Z2087,Z2087⟩,⟨(R u49 Z2920 49),Z6997,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3764,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4112 u76 76) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2345,Z5865,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7167,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4616 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1733,(R (R Z5187 u78 78) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2528 113),Z6663,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R (R Z7494 u40 40) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z689,Z4801,Z689,Z689⟩,⟨Z1911,Z5441,Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6893,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z7636 u40 40) u94 94),Z3595,Z3595⟩⟩,⟨⟨Z1046,(R Z4945 u76 76),Z1046,Z1046⟩,⟨Z2128,(R Z5702 u120 120),Z2128,Z2128⟩,⟨(R u26 Z2972 26),(R (R Z7022 u44 44) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3823,(R (R (R Z7749 u40 40) u44 44) u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,Z7758,(R u1 Z4 1)⟩,⟨Z1057,(R Z4950 u76 76),Z1057,Z1057⟩,⟨Z2136,(R Z5754 u102 102),Z2136,Z2136⟩,⟨(R u26 Z2984 26),Z7032,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4140 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R Z5078 u78 78),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨Z2351,(R Z5872 u120 120),Z2351,Z2351⟩,⟨Z3195,(R Z7296 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),(R Z4640 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1752,(R Z5192 u78 78),Z1752,Z1752⟩,⟨(R u113 Z2535 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7504 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z694,Z4812,Z694,Z694⟩,⟨(R Z1922 u102 102),(R Z5451 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,(R Z6921 u94 94),Z2756,Z2756⟩,⟨Z3633,(R Z7645 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7779 u40 40),(R u1 Z36 1)⟩,⟨Z1091,(R (R Z4982 u76 76) u102 102),Z1091,Z1091⟩,⟨Z2170,(R Z5786 u120 120),Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R Z7087 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z270,Z4284,Z270,Z270⟩,⟨(R u26 Z1410 26),(R Z5100 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2368,(R Z6115 u88 88),Z2368,Z2368⟩,⟨(R Z3225 u94 94),(R Z7351 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4724 u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1789,(R Z5349 u120 120),Z1789,Z1789⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6782 u94 94),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3417,(R Z7527 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),(R Z4859 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,Z5501,Z1989,Z1989⟩,⟨(R Z2801 u120 120),(R Z6951 u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3670,(R (R Z7681 u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4036,(R (R (R Z7818 u40 40) u44 44) u108 108),Z88⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5018 u76 76) u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2212 u44 44),(R Z5809 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3093,(R (R (R Z7123 u44 44) u94 94) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),Z4424,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1507 26),(R (R Z5148 u78 78) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4749 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1821,(R Z5389 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R Z6835 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7561 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4892,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2061,(R Z5618 u102 102),Z2061,Z2061⟩,⟨(R Z2855 u120 120),(R Z6983 u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3735,(R Z7708 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4084 u76 76),(R (R Z7843 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z1280,(R (R Z5039 u76 76) u120 120),Z1280,Z1280⟩,⟨Z2319,Z5839,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R (R (R Z7153 u40 40) u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4508,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1659,(R Z5173 u78 78),Z1659,Z1659⟩,⟨(R u49 Z2510 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7469 u40 40) u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4789,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1868 u108 108),(R Z5415 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2694 u120 120),(R (R Z6874 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3550,Z7610,Z3550,Z3550⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R (R Z4915 u76 76) u78 78),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2105,Z5668,Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R Z7009 u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,(R Z7729 u94 94),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R Z7762 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z1071 u81 81),(R Z4956 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2144,(R (R Z5758 u102 102) u120 120),Z2144,Z2144⟩,⟨Z2997,Z7036,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z233 65),(R Z4160 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,(R Z5082 u78 78),Z1364,Z1364⟩,⟨Z2356,Z5995,Z2356,Z2356⟩,⟨Z3199,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),Z4668,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1761 u102 102),Z5323,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2542 49),Z6716,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3355,(R Z7511 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),Z4830,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,Z5466,Z1931,Z1931⟩,⟨Z2768,Z6934,Z2768,Z2768⟩,⟨Z3641,(R Z7660 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R (R Z7789 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u82 Z1109 82),(R Z4989 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2180,(R Z5790 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3049 127),(R Z7094 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4300,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5118 u78 78) u102 102),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2377,Z6163,Z2377,Z2377⟩,⟨(R Z3229 u94 94),(R (R Z7365 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4735 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1798,Z5356,Z1798,Z1798⟩,⟨Z2594,(R (R Z6795 u88 88) u94 94),Z2594,Z2594⟩,⟨Z3437,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),(R Z4865 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z5506 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6957 u88 88),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3684,(R (R Z7690 u40 40) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4049 u76 76) u78 78),(R (R (R Z7826 u40 40) u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z5023 u76 76) u102 102),Z1186,Z1186⟩,⟨(R Z2236 u108 108),(R Z5813 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3097 u44 44),Z7129,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4448,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1518 26),(R Z5153 u78 78),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6495 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z573,(R Z4755 u78 78),Z573,Z573⟩,⟨(R (R Z1843 u40 40) u44 44),Z5399,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2655,(R Z6841 u40 40),Z2655,Z2655⟩,⟨Z3506,(R Z7566 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z4900,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5623 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2874,(R Z6988 u94 94),Z2874,Z2874⟩,⟨Z3756,(R (R Z7714 u40 40) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4092 u76 76),(R (R Z7847 u44 44) u108 108),(R u84 Z173 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5045 u76 76),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2329,(R Z5850 u120 120),Z2329,Z2329⟩,⟨Z3149,(R (R Z7158 u44 44) u108 108),Z3149,Z3149⟩⟩,⟨⟨Z383,Z4572,Z383,Z383⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6615,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7482 u44 44) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4793,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1873,Z5433,Z1873,Z1873⟩,⟨(R u49 Z2717 49),Z6879,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3574,(R Z7617 u40 40),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z1006 84),(R (R Z4919 u76 76) u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2110,(R Z5673 u102 102),Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z7015,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3797,(R Z7734 u40 40),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,Z7766,(R u65 Z24 65)⟩,⟨Z1076,(R Z4960 u76 76),Z1076,Z1076⟩,⟨Z2154,Z5772,Z2154,Z2154⟩,⟨Z3008,(R Z7068 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z244,(R Z4173 u78 78),Z244,Z244⟩,⟨(R Z1389 u95 95),(R Z5087 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2360,Z6019,Z2360,Z2360⟩,⟨Z3208,Z7330,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1770,Z5340,Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z6729,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R (R (R Z7515 u40 40) u88 88) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),(R Z4835 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,(R Z5477 u102 102),Z1941,Z1941⟩,⟨Z2775,(R Z6939 u40 40),Z2775,Z2775⟩,⟨Z3647,(R (R (R Z7668 u40 40) u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3992,(R Z7801 u40 40),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1129,(R Z4994 u76 76),Z1129,Z1129⟩,⟨(R Z2184 u108 108),(R Z5798 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4308,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1468,(R Z5125 u78 78),Z1468,Z1468⟩,⟨(R (R Z2398 u78 78) u102 102),Z6311,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3235 63),(R Z7381 u40 40),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4741 u76 76),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1809,Z5378,Z1809,Z1809⟩,⟨(R u113 Z2621 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R (R Z7548 u40 40) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),(R Z4870 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,(R Z5589 u102 102),Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z6972,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7696 u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4059 u76 76),(R Z7830 u40 40),(R u65 Z129 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5028 u76 76) u102 102),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2241,Z5819,Z2241,Z2241⟩,⟨Z3110,Z7133,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z344 79),Z4476,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5158 u78 78) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6539,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4763 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1850,Z5404,Z1850,Z1850⟩,⟨(R Z2670 u20 20),(R (R Z6851 u44 44) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3524,Z7577,Z3524,Z3524⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4905 u76 76) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5640 u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z2884 u40 40),Z6993,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3761,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4108 u76 76),Z7852,(R Z189 u76 76)⟩,⟨(R u26 Z1292 26),(R (R Z5051 u76 76) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2342,(R Z5860 u120 120),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z397,(R Z4600 u102 102),Z397,Z397⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5184 u78 78) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6647 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R Z7489 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),Z4797,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,Z5438,Z1894,Z1894⟩,⟨(R u113 Z2732 113),(R Z6887 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,Z7628,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4942 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2116,(R Z5678 u102 102),Z2116,Z2116⟩,⟨Z2961,(R Z7019 u40 40),Z2961,Z2961⟩,⟨Z3811,Z7744,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R (R Z7771 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1084,(R Z4964 u76 76),Z1084,Z1084⟩,⟨(R Z2162 u44 44),Z5779,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3016 u90 90),(R Z7082 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z261,(R Z4188 u78 78),Z261,Z261⟩,⟨Z1394,(R (R Z5093 u78 78) u102 102),Z1394,Z1394⟩,⟨Z2364,(R (R Z6081 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3215,(R Z7345 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u26 Z465 26),Z4708,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1783,Z5345,Z1783,Z1783⟩,⟨(R u113 Z2570 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R (R Z7520 u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z739 15),Z4842,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1946 u40 40),Z5490,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2779,(R Z6946 u88 88),Z2779,Z2779⟩,⟨Z3658,(R (R Z7673 u44 44) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4016 u102 102),(R (R Z7810 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1155,(R Z5000 u76 76),Z1155,Z1155⟩,⟨(R Z2188 u108 108),(R Z5803 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,(R (R Z7113 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),Z4348,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5131 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4745 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1814,(R Z5385 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6828,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),(R Z4874 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2025,Z5613,Z2025,Z2025⟩,⟨(R u127 Z2847 127),Z6978,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,(R Z7701 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z146,(R Z4069 u76 76),(R (R Z7835 u44 44) u108 108),Z146⟩,⟨(R u26 Z1236 26),(R Z5035 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2312,(R Z5832 u120 120),Z2312,Z2312⟩,⟨(R Z3121 u108 108),(R (R Z7140 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z359,Z4492,Z359,Z359⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R (R Z5162 u78 78) u102 102) u120 120),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R Z2502 u108 108),(R (R Z6551 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R Z4767 u78 78),Z618,Z618⟩,⟨Z1860,Z5410,Z1860,Z1860⟩,⟨(R u84 Z2682 84),(R (R (R Z6864 u40 40) u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3542,(R Z7587 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4911 u76 76) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2089,(R Z5650 u120 120),Z2089,Z2089⟩,⟨(R u49 Z2921 49),Z6999,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4116 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1300 26),(R (R Z5055 u76 76) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2347,Z5868,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7168,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z406,(R Z4617 u102 102),Z406,Z406⟩,⟨Z1734,(R Z5188 u78 78),Z1734,Z1734⟩,⟨(R u113 Z2530 113),Z6667,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z4804 u102 102),Z690,Z690⟩,⟨Z1913,Z5442,Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R Z6894 u40 40),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z1048,(R Z4946 u76 76),Z1048,Z1048⟩,⟨Z2131,Z5704,Z2131,Z2131⟩,⟨Z2977,(R (R Z7027 u44 44) u108 108),Z2977,Z2977⟩,⟨Z3827,(R Z7751 u40 40),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R (R Z7759 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z1058,(R Z4951 u76 76),Z1058,Z1058⟩,⟨Z2141,(R Z5755 u102 102),Z2141,Z2141⟩,⟨Z2986,Z7033,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z226 65),(R Z4144 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R (R Z5079 u78 78) u102 102),Z1341,Z1341⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨Z3196,Z7305,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),Z4644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1753,Z5314,Z1753,Z1753⟩,⟨(R u113 Z2537 113),Z6693,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z695,Z4826,Z695,Z695⟩,⟨Z1923,Z5452,Z1923,Z1923⟩,⟨Z2761,(R (R Z6927 u44 44) u108 108),Z2761,Z2761⟩,⟨Z3635,(R (R Z7647 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R Z7782 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1092,(R Z4984 u76 76),Z1092,Z1092⟩,⟨Z2171,(R Z5787 u120 120),Z2171,Z2171⟩,⟨(R u63 Z3031 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z272,Z4296,Z272,Z272⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5101 u78 78),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2369,Z6131,Z2369,Z2369⟩,⟨(R Z3226 u94 94),(R Z7355 u40 40),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4728 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1791,Z5350,Z1791,Z1791⟩,⟨(R u113 Z2575 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7529 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z746 79),Z4860,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1990,(R Z5503 u120 120),Z1990,Z1990⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6952 u40 40) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3672,Z7683,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4040 u120 120),(R (R (R Z7823 u40 40) u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5019 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),(R Z5810 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),(R Z7124 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4436 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1508,(R Z5149 u78 78),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6431 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1822,Z5393,Z1822,Z1822⟩,⟨Z2645,(R Z6836 u94 94),Z2645,Z2645⟩,⟨Z3500,(R Z7562 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4894,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2063,(R Z5620 u102 102),Z2063,Z2063⟩,⟨Z2860,(R Z6984 u94 94),Z2860,Z2860⟩,⟨Z3742,(R Z7710 u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4085 u76 76) u102 102),(R (R Z7844 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5040 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2326,Z5843,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z7154 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z378 u40 40),Z4512,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5174 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z6595,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z7472 u40 40),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4790 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1869 u108 108),(R Z5416 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2700,(R (R Z6875 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3551,(R (R (R Z7613 u40 40) u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R (R Z4916 u76 76) u78 78),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2107,(R Z5669 u120 120),Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3793,(R Z7730 u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7763,(R u65 Z20 65)⟩,⟨(R Z1072 u81 81),(R (R Z4957 u76 76) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2145,(R Z5759 u102 102),Z2145,Z2145⟩,⟨Z3002,Z7058,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z5084 u78 78),Z1366,Z1366⟩,⟨Z2357,Z6007,Z2357,Z2357⟩,⟨Z3200,(R Z7316 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),Z4672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1762,(R Z5324 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2543 49),(R Z6720 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R (R Z7512 u88 88) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),Z4831,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1932,Z5469,Z1932,Z1932⟩,⟨Z2769,(R Z6935 u94 94),Z2769,Z2769⟩,⟨Z3642,(R (R Z7662 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u76 76),(R (R Z7790 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1112,(R Z4990 u76 76),Z1112,Z1112⟩,⟨Z2181,(R Z5791 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3050 127),Z7095,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4301 u120 120),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1447,(R Z5120 u78 78),Z1447,Z1447⟩,⟨Z2380,Z6255,Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R Z7370 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4736 u76 76),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1799,Z5359,Z1799,Z1799⟩,⟨(R u49 Z2597 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3445,(R Z7542 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4866,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2004,(R Z5507 u120 120),Z2004,Z2004⟩,⟨Z2806,(R Z6958 u88 88),Z2806,Z2806⟩,⟨Z3686,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4051 u76 76) u78 78),(R Z7827 u40 40),(R u65 Z117 65)⟩,⟨Z1192,(R (R Z5025 u76 76) u102 102),Z1192,Z1192⟩,⟨(R Z2237 u108 108),(R (R Z5814 u102 102) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R Z7130 u40 40),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z340 79),(R Z4460 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1519 26),(R (R Z5154 u78 78) u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z6515 u44 44) u94 94) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z7434 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R Z4758 u78 78),Z579,Z579⟩,⟨Z1845,(R Z5400 u120 120),Z1845,Z1845⟩,⟨Z2661,(R (R Z6843 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3517,(R Z7567 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z4901 u120 120),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5624 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2880 u40 40),(R Z6989 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3758,(R (R Z7715 u40 40) u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4096 u76 76),(R (R Z7848 u44 44) u108 108),(R u84 Z177 84)⟩,⟨(R Z1287 u81 81),(R Z5046 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2330,(R Z5851 u120 120),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z7159,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z386,(R Z4580 u120 120),Z386,Z386⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2521 49),Z6623,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7484,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4794,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1874,(R Z5434 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2719 49),Z6880,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R (R Z7623 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4920 u76 76) u78 78),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2112,(R Z5675 u102 102),Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z7016 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3799,(R (R Z7736 u44 44) u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7767,(R u65 Z25 65)⟩,⟨Z1078,(R Z4961 u76 76),Z1078,Z1078⟩,⟨Z2155,Z5773,Z2155,Z2155⟩,⟨(R Z3013 u90 90),Z7072,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z247,(R Z4176 u78 78),Z247,Z247⟩,⟨(R Z1390 u95 95),(R Z5089 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2361,Z6023,Z2361,Z2361⟩,⟨Z3209,(R (R Z7338 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),Z4696,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1771,Z5342,Z1771,Z1771⟩,⟨(R u49 Z2549 49),Z6732,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),Z4836,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,(R Z5479 u102 102),Z1942,Z1942⟩,⟨Z2776,(R (R Z6941 u44 44) u108 108),Z2776,Z2776⟩,⟨Z3649,(R Z7669 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R (R Z7803 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1130,(R Z4995 u76 76),Z1130,Z1130⟩,⟨(R Z2185 u108 108),(R (R Z5799 u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3061 127),Z7103,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4312,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1470,(R Z5126 u78 78),Z1470,Z1470⟩,⟨(R (R Z2399 u78 78) u102 102),Z6327,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3237 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,(R (R Z4742 u76 76) u102 102),Z512,Z512⟩,⟨Z1810,(R Z5379 u120 120),Z1810,Z1810⟩,⟨(R u113 Z2622 113),Z6816,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R (R Z7549 u40 40) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),(R Z4871 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,(R Z5595 u120 120),Z2010,Z2010⟩,⟨(R u63 Z2815 63),Z6974,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R Z7697 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4060 u76 76),(R Z7832 u40 40),(R u65 Z130 65)⟩,⟨(R Z1205 u20 20),(R Z5032 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨(R Z3118 u108 108),Z7134,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4480 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5159 u78 78) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2494,(R Z6543 u40 40),Z2494,Z2494⟩,⟨Z3264,(R Z7440 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z589 u44 44),(R Z4764 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1851,(R Z5405 u120 120),Z1851,Z1851⟩,⟨(R Z2671 u20 20),(R Z6856 u40 40),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3525,(R (R Z7581 u40 40) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4906 u76 76) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨(R Z2885 u40 40),(R Z6994 u40 40),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3762,(R Z7719 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4109 u76 76) u120 120),Z194,Z194⟩,⟨(R u26 Z1294 26),(R Z5052 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2343,(R Z5863 u120 120),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4608 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1712,(R Z5185 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z7490 u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z676,Z4798,Z676,Z676⟩,⟨Z1896,Z5439,Z1896,Z1896⟩,⟨(R u113 Z2733 113),(R Z6890 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,(R Z7633 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R (R u84 Z1021 84) u88 88),(R (R Z4943 u76 76) u102 102),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2121,(R Z5679 u102 102),Z2121,Z2121⟩,⟨Z2965,(R Z7020 u40 40),Z2965,Z2965⟩,⟨Z3813,Z7746,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7776 u40 40),(R u65 Z32 65)⟩,⟨Z1085,(R Z4965 u76 76),Z1085,Z1085⟩,⟨Z2167,(R Z5783 u120 120),Z2167,Z2167⟩,⟨(R Z3017 u90 90),(R Z7083 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z262,Z4264,Z262,Z262⟩,⟨(R u26 Z1397 26),(R Z5095 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2365,(R (R Z6083 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3217,(R (R Z7346 u40 40) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u26 Z471 26),(R Z4712 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1786,Z5346,Z1786,Z1786⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6744,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3397,(R (R Z7521 u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),Z4845,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1948 u40 40),(R Z5491 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2788,(R Z6947 u88 88),Z2788,Z2788⟩,⟨Z3661,(R (R Z7678 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4020,(R (R Z7811 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1167,(R Z5001 u76 76),Z1167,Z1167⟩,⟨Z2189,(R Z5805 u102 102),Z2189,Z2189⟩,⟨Z3071,Z7117,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),Z4356,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5134 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6379 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z7393,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4746 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1815,(R Z5386 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2633 113),(R Z6831 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4875 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2027,(R Z5614 u120 120),Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z6980,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7703 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z152,(R Z4071 u76 76),(R (R Z7836 u44 44) u108 108),Z152⟩,⟨(R u26 Z1238 26),(R Z5036 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2315,Z5833,Z2315,Z2315⟩,⟨(R Z3122 u108 108),(R Z7145 u40 40),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z365,Z4496,Z365,Z365⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5163 u78 78) u102 102),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2503 u108 108),Z6555,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3269 63),Z7451,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4784,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1863,(R Z5412 u120 120),Z1863,Z1863⟩,⟨(R u84 Z2683 84),(R Z6865 u40 40),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3545,(R (R Z7592 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z951 84),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2090,(R Z5651 u120 120),Z2090,Z2090⟩,⟨(R u49 Z2930 49),Z7000,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3767,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4120 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1301 26),(R Z5056 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2348,(R Z5869 u120 120),Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7169,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4620 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1735,(R Z5189 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2531 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7498 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z691,Z4809,Z691,Z691⟩,⟨(R Z1918 u102 102),Z5448,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7641 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1051,(R Z4947 u76 76),Z1051,Z1051⟩,⟨Z2133,(R Z5705 u120 120),Z2133,Z2133⟩,⟨(R u26 Z2978 26),(R (R Z7028 u44 44) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3828,(R Z7752 u40 40),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R (R Z7760 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z1059,(R Z4953 u76 76),Z1059,Z1059⟩,⟨Z2142,(R Z5756 u102 102),Z2142,Z2142⟩,⟨Z2992,Z7034,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z227 65),(R Z4152 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,(R Z5080 u78 78),Z1362,Z1362⟩,⟨Z2353,(R Z5975 u88 88),Z2353,Z2353⟩,⟨Z3197,(R Z7307 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z437 65),Z4648,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1759 u102 102),Z5317,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6695,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z696,Z4828,Z696,Z696⟩,⟨Z1929,Z5453,Z1929,Z1929⟩,⟨Z2765,Z6930,Z2765,Z2765⟩,⟨Z3637,Z7650,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R (R Z7787 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1096,(R Z4987 u76 76),Z1096,Z1096⟩,⟨Z2172,Z5788,Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R Z7091 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z276,Z4297,Z276,Z276⟩,⟨(R u96 Z1427 96),(R Z5115 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2371,(R (R Z6151 u44 44) u108 108),Z2371,Z2371⟩,⟨(R Z3227 u94 94),(R (R Z7357 u44 44) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z481,Z4732,Z481,Z481⟩,⟨Z1796,Z5351,Z1796,Z1796⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6791,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3433,(R Z7530 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),Z4861,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1998 u40 40),Z5504,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3680,Z7686,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R (R (R Z7824 u40 40) u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5020 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2229,(R (R Z5811 u102 102) u120 120),Z2229,Z2229⟩,⟨(R Z3095 u44 44),(R Z7126 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4440,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1510,(R Z5151 u78 78),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6455,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z7421,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4752 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1828,(R Z5394 u120 120),Z1828,Z1828⟩,⟨Z2647,(R Z6837 u94 94),Z2647,Z2647⟩,⟨Z3501,(R Z7563 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4898 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2065,(R Z5621 u102 102),Z2065,Z2065⟩,⟨Z2863,(R (R Z6985 u40 40) u94 94),Z2863,Z2863⟩,⟨Z3745,(R Z7711 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4087 u76 76) u102 102),(R (R Z7845 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5041 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2327,(R Z5847 u120 120),Z2327,Z2327⟩,⟨(R u63 Z3136 63),(R Z7156 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4556 u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5175 u78 78) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),Z6607,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7479 u44 44) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4791,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1870 u108 108),Z5417,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2706 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z7614 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R (R Z4917 u76 76) u78 78),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2108,Z5670,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z7012,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3794,(R Z7731 u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z7764,(R u65 Z21 65)⟩,⟨(R Z1074 u81 81),(R Z4958 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2146,(R Z5760 u102 102),Z2146,Z2146⟩,⟨Z3003,(R (R Z7063 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z238 65),(R Z4168 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1367,(R (R Z5085 u78 78) u120 120),Z1367,Z1367⟩,⟨Z2358,(R (R Z6011 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3201,(R Z7319 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1763 u102 102),Z5325,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),(R Z6724 u40 40),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R (R Z7513 u88 88) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z4832,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z5471,Z1933,Z1933⟩,⟨Z2773,Z6936,Z2773,Z2773⟩,⟨Z3644,Z7663,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u78 78),(R (R (R Z7798 u40 40) u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u82 Z1121 82),(R Z4992 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2182,(R Z5792 u102 102),Z2182,Z2182⟩,⟨(R u127 Z3051 127),(R Z7096 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4303 u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1452,(R Z5123 u78 78),Z1452,Z1452⟩,⟨Z2386,Z6271,Z2386,Z2386⟩,⟨(R u63 Z3233 63),Z7375,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4738 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1800,(R Z5360 u120 120),Z1800,Z1800⟩,⟨(R u49 Z2598 49),(R Z6802 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R Z7544 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z758,Z4867,Z758,Z758⟩,⟨Z2006,Z5508,Z2006,Z2006⟩,⟨(R u63 Z2808 63),Z6969,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3688,(R Z7693 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4052 u76 76) u78 78),(R Z7828 u40 40),(R u65 Z118 65)⟩,⟨Z1198,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1198,Z1198⟩,⟨(R Z2238 u108 108),(R (R Z5815 u102 102) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,Z7131,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4464,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1520,(R Z5155 u78 78),Z1520,Z1520⟩,⟨(R Z2477 u44 44),(R Z6519 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7436 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z586,(R (R Z4759 u78 78) u102 102),Z586,Z586⟩,⟨Z1847,Z5401,Z1847,Z1847⟩,⟨Z2664,Z6846,Z2664,Z2664⟩,⟨Z3519,(R Z7571 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4902 u120 120),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5628,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2882 u40 40),(R Z6990 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3759,(R (R Z7716 u40 40) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4100 u76 76),Z7850,(R u84 Z179 84)⟩,⟨(R u26 Z1289 26),(R (R Z5048 u76 76) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2338,Z5852,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z392,Z4588,Z392,Z392⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5180 u78 78) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2522 49),(R Z6631 u40 40),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,Z7486,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z4795,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,Z5436,Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6882,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R (R Z7624 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),(R Z4937 u76 76),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2113,(R Z5676 u102 102),Z2113,Z2113⟩,⟨(R u113 Z2956 113),(R (R (R Z7017 u40 40) u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3800,(R Z7741 u40 40),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3869,Z7768,(R u65 Z27 65)⟩,⟨Z1079,(R Z4962 u76 76),Z1079,Z1079⟩,⟨Z2156,Z5775,Z2156,Z2156⟩,⟨(R Z3014 u90 90),(R (R Z7077 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z251,(R (R Z4180 u78 78) u120 120),Z251,Z251⟩,⟨(R Z1392 u95 95),(R Z5090 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2362,Z6063,Z2362,Z2362⟩,⟨Z3211,(R Z7343 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z455,(R Z4700 u120 120),Z455,Z455⟩,⟨Z1772,(R Z5343 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2568 113),Z6733,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,(R (R Z7518 u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),Z4837,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R Z5480 u102 102),Z1943,Z1943⟩,⟨Z2777,Z6943,Z2777,Z2777⟩,⟨Z3651,(R Z7671 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R (R Z7808 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1153,(R Z4998 u76 76),Z1153,Z1153⟩,⟨(R Z2186 u108 108),(R Z5800 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),Z7106,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4332,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1471,(R Z5128 u78 78),Z1471,Z1471⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z6331 u44 44) u108 108),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u63 Z3238 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4743 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1812,Z5380,Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R Z6818 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R (R Z7551 u40 40) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z4872 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,Z5596,Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R Z6975 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3708,(R (R Z7698 u40 40) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z139,(R Z4061 u76 76),(R (R Z7833 u44 44) u108 108),Z139⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5033 u76 76) u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2300,Z5824,Z2300,Z2300⟩,⟨Z3119,Z7135,Z3119,Z3119⟩⟩,⟨⟨Z353,Z4484,Z353,Z353⟩,⟨(R u96 Z1651 96),(R (R Z5160 u78 78) u102 102),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2495,Z6547,Z2495,Z2495⟩,⟨(R u63 Z3265 63),(R Z7441 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4765 u78 78) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1856,Z5406,Z1856,Z1856⟩,⟨(R Z2672 u20 20),(R (R Z6858 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3536,(R (R (R Z7583 u44 44) u94 94) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z4908 u76 76) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2084,(R Z5647 u120 120),Z2084,Z2084⟩,⟨Z2912,(R (R Z6996 u44 44) u108 108),Z2912,Z2912⟩,⟨Z3763,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4111 u76 76) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1295 26),(R Z5053 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2344,Z5864,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4612 u102 102) u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1723,(R Z5186 u78 78),Z1723,Z1723⟩,⟨(R u113 Z2527 113),Z6659,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R Z7491 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z688,Z4800,Z688,Z688⟩,⟨Z1897,(R Z5440 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6891,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z7635 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z1023,(R Z4944 u76 76),Z1023,Z1023⟩,⟨Z2125,Z5692,Z2125,Z2125⟩,⟨(R u26 Z2969 26),(R Z7021 u40 40),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3817,Z7747,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3878,(R (R (R Z7777 u40 40) u44 44) u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z1086,(R Z4979 u76 76),Z1086,Z1086⟩,⟨Z2168,Z5784,Z2168,Z2168⟩,⟨Z3018,(R (R Z7084 u88 88) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z263,Z4268,Z263,Z263⟩,⟨(R u26 Z1398 26),(R Z5098 u78 78),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2366,Z6087,Z2366,Z2366⟩,⟨Z3220,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z472,Z4716,Z472,Z472⟩,⟨Z1787,Z5347,Z1787,Z1787⟩,⟨(R u113 Z2572 113),Z6746,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7523 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),(R Z4846 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1950 u40 40),Z5492,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2797,(R (R Z6948 u88 88) u94 94),Z2797,Z2797⟩,⟨Z3665,(R (R Z7679 u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,Z7813,(R u65 Z70 65)⟩,⟨Z1171,(R (R Z5012 u76 76) u102 102),Z1171,Z1171⟩,⟨Z2203,(R Z5807 u102 102),Z2203,Z2203⟩,⟨Z3086,(R Z7118 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z315 15),(R Z4360 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5135 u78 78) u120 120),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6381 u44 44) u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7397,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4747 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1817,(R (R Z5387 u102 102) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R (R Z6832 u40 40) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z793 79),Z4887,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2028,Z5615,Z2028,Z2028⟩,⟨(R u127 Z2850 127),Z6981,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3721,(R (R Z7705 u40 40) u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z156,(R Z4072 u76 76),Z7839,Z156⟩,⟨Z1273,(R Z5037 u76 76),Z1273,Z1273⟩,⟨Z2317,Z5834,Z2317,Z2317⟩,⟨(R Z3123 u108 108),(R (R Z7147 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z375 u40 40),Z4500,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R (R Z5164 u78 78) u102 102),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R Z2505 u108 108),Z6559,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3270 63),(R (R Z7456 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4786,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1865 u108 108),Z5413,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2688 84),(R Z6866 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3546,Z7595,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4913 u76 76) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2102,Z5652,Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R Z7002 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3769,(R Z7727 u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4125 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1304 26),(R Z5073 u78 78),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2349,(R Z5870 u120 120),Z2349,Z2349⟩,⟨Z3177,Z7171,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),Z4624,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1736,(R (R Z5190 u78 78) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2532 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R Z7501 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z692,(R Z4810 u120 120),Z692,Z692⟩,⟨(R Z1919 u102 102),Z5449,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6899,Z2750,Z2750⟩,⟨Z3620,(R Z7642 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z1052,(R Z4948 u76 76),Z1052,Z1052⟩,⟨Z2134,Z5707,Z2134,Z2134⟩,⟨(R u26 Z2980 26),(R (R Z7029 u44 44) u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3829,(R (R Z7754 u44 44) u108 108),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28161 ok28161)
