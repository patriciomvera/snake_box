import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s26279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 936852083834486844) (lf 57349)) (node (lf 90068884478223274941366282) (lf 954865381221548048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436432453) (lf 1080973869248479284) (lf 5436432453) (lf 5436432453)) (node (lf 1117024664285675688) (lf 134153237332060) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 13624500363) (lf 117660831105040) (lf 13624500363) (lf 13624500363)) (node (lf 11216124825265393434640) (lf 6862972507520915324956) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 132506252353737) (lf 8855446079352376918102) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905641205973) (lf 7748371182666264117268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237141) (lf 116561319460916) (lf 1237141) (lf 1237141)) (node (lf 3825639465) (lf 8855337967672552390696) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 81371108990996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128700) (lf 801730899531415588) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 270353) (lf 900805692213133328) (lf 270353) (lf 270353)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 1153045214564843680) (lf 909832140706365500) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309861) (lf 936842188229836842) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3342691) (lf 936856481880997956) (lf 1335443)) (node (lf 1417261) (lf 981897974504865808) (lf 1417261) (lf 1417261)) (node (lf 7315628101) (lf 1135039055815114804) (lf 7315628101) (lf 7315628101)) (node (lf 7584210991) (lf 9002749775282748817420) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 878304192388087836) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 9150593952646429409308) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410819158163) (lf 107764958093380) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 6936804515414115024916) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446281242) (lf 9298167911833444024360) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 104575551798932480008470554) (lf 105014367060004) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 846766897147379748) (lf 2105535) (lf 2105535))) (node (node (lf 88253503491431971867082756) (lf 1008898681950502928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 8264961095818015064110) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 107764958036036) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 9002893911361545863218) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 108857825886278) (lf 11074183301)) (node (lf 103915460059301) (lf 1080983764853276688) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 8265105225299742343240) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952529) (lf 7305793435686459179020) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013723795) (lf 1135014319756378152) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 6862972514117985091624) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 945860934504169484) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018101) (lf 7674755343157132083220) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914654638221) (lf 963886881576763476) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124085) (lf 837764092583641132) (lf 4094124085) (lf 4094124085)) (node (lf 51133398294557) (lf 105014501277734) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056889) (lf 909817290856939556) (lf 1056889) (lf 1056889))) (node (node (lf 88859811084653856798556166) (lf 95661001654288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 8043708253324154880046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 108864469696582) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 9002857885863061717048) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 89620666875920) (lf 1098992666073202768) (lf 1384581)) (node (lf 1071961176664260774) (lf 9150341751067296202780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 8855401038958056620110) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 9002920912068589207564) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 837765199141748782) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 1008898681950601256) (lf 135802102669491) (lf 135802102669491)) (node (lf 134154714497220) (lf 860290892853379092) (lf 134154714497220) (lf 134154714497220)) (node (lf 16846119099) (lf 1098959680724238356) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1080983768276009050) (lf 1319063) (lf 1319063)) (node (lf 139100906021037) (lf 9150485875051465343020) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 936853737799548978) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 9002839861568947552294) (lf 3457297) (lf 3457297))) (node (node (lf 3825541157) (lf 116553870114832) (lf 3825541157) (lf 3825541157)) (node (lf 1646791) (lf 9150593962542034059310) (lf 1646791) (lf 1646791)) (node (lf 16711999657) (lf 114355585384528) (lf 16711999657) (lf 16711999657)) (node (lf 3440975) (lf 945857082992246840) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1098981670956793916) (lf 1106053)) (node (lf 129204361732267) (lf 1116994970222805008) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241738821) (lf 1117005965339246644) (lf 6241738821) (lf 6241738821)) (node (lf 7181262891) (lf 666609717912698892) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049483) (lf 123158389325840) (lf 95118293049483) (lf 95118293049483)) (node (lf 92484965266054652776169490) (lf 9297942725255005323292) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1080987069898670280) (lf 9298239994716249522262) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135043461982863572) (lf 7231871355800711905300) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1515669) (lf 136350381572148) (lf 1515669) (lf 1515669)) (node (lf 11511308765289750364200) (lf 7896161319033439420456) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348809) (lf 860288694903832612) (lf 53332287348809) (lf 53332287348809)) (node (lf 1056879) (lf 7231952429390097743908) (lf 1056879) (lf 1056879))) (node (node (lf 15100813469) (lf 1080949679992307728) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 900815587817979950) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 103360469106748) (lf 876647) (lf 876647)) (node (lf 3506473) (lf 7674674294856513683506) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 945863681135755332) (lf 2483134469)) (node (lf 7315234859) (lf 1135020364117164048) (lf 7315234859) (lf 7315234859)) (node (lf 1695823) (lf 8265123229802647207990) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 765688908372852748) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 981891931620196380) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834789) (lf 6715389554328785485864) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092909203) (lf 860278797688422412) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 828743701202665492) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 981894683016511560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 783720896652492844) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 860280998456541222) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 7674728330355460833316) (lf 2023663) (lf 2023663))) (node (node (lf 88255274414894044026257412) (lf 783720896249823248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 7822257252446690033710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 122608700588100) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 909824987438334002) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 936859780415881290) (lf 4765048839)) (node (lf 103365704237220) (lf 1117024657037197328) (lf 103365704237220) (lf 103365704237220)) (node (lf 8191291231262545068174) (lf 8265123239698251857992) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 882782498684698636) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 900827139401121836) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 8043564134837543878696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 76972190040076) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056315) (lf 936830092259754004) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413228692) (lf 1080980471888609364) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 33539064504349) (lf 1135001672419278892) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321749) (lf 1098983323579875366) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 936838889694953508) (lf 17249050873) (lf 17249050873))) (node (node (lf 100616656707719) (lf 927837185984806928) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 8043735274921919152174) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023655) (lf 1004417079669555274) (lf 2023655) (lf 2023655)) (node (lf 3162439) (lf 882806687940509752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 95668450738192) (lf 1098993765584699474) (lf 1138699)) (node (lf 385069) (lf 6715389547731715719196) (lf 385069) (lf 385069)) (node (lf 7583965257) (lf 8855446074954330406990) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 945832893736435724) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 954870335063883822) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 7379517376979811090472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 891817739512496148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366077) (lf 6936741473815424745508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 1080987066810892384) (lf 1269911) (lf 1269911)) (node (lf 138551150198956) (lf 8043735273822407524396) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843423) (lf 105015306715186) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 882796793678037030) (lf 3326229) (lf 3326229))) (node (node (lf 12416524455) (lf 136347495333904) (lf 12416524455) (lf 12416524455)) (node (lf 1712329) (lf 9298276001523035996206) (lf 1712329) (lf 1712329)) (node (lf 16711983305) (lf 1098992666073096272) (lf 16711983305) (lf 16711983305)) (node (lf 3162451) (lf 101162318266424) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 7674755369545411149892) (lf 1597573)) (node (lf 102816082649227) (lf 963880277192015888) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241738765) (lf 1008923970718318644) (lf 6241738765) (lf 6241738765)) (node (lf 16846250155) (lf 6789140486433576091660) (lf 16846250155) (lf 16846250155))) (node (node (lf 94567463469188) (lf 136352529055760) (lf 94567463469188) (lf 94567463469188)) (node (lf 133603213631667) (lf 8855274910680699322396) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 9298167939321234718810) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 6936777493816350752788) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 954870335600754742) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 9298113868637915480104) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769429) (lf 891817740586237988) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007711) (lf 828752497295687716) (lf 1007711) (lf 1007711))) (node (node (lf 352291) (lf 783718697226534928) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1008901980485484590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 846774592655032370) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 1098986069003272260) (lf 4630814725)) (node (lf 4094009381) (lf 1117009263874179088) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 9298167921729048674362) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 783718705078321192) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 7822194198753371848744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 860290892316508172) (lf 1744981) (lf 1744981)) (node (lf 66528305946681) (lf 7453367392674450538516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280084) (lf 1117002671837872200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 7600842279266732589100) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126021967331868826) (lf 882810541465698342) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445859000902036996286) (lf 882795694166409252) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1026915284316102818) (lf 900814488306286608) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118211393167559) (lf 9150422825756193669166) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564549) (lf 1098986074036666436) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9002947954557074407474) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3539325) (lf 111057922916426) (lf 1630343)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7453376395475658784780) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 1080958479508570156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772796951) (lf 9297942731852075089960) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327672045637) (lf 122604942622732) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599027) (lf 945837291514511380) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 1008923975214694486) (lf 270359) (lf 270359)) (node (lf 4094074909) (lf 9297978762848117375020) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 882798991828877354) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 90167201955876) (lf 17249018081) (lf 17249018081))) (node (node (lf 8486322024707362447522) (lf 1008901980485435408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101460473106039095364) (lf 8265105211006091182126) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911015) (lf 111057050501194) (lf 16040911015) (lf 16040911015)) (node (lf 3375433) (lf 891813888537444408) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9597722763) (lf 100066497314832) (lf 134148204101720) (lf 9597722763)) (node (lf 7583686673) (lf 7822194192156302082076) (lf 7583686673) (lf 7583686673)) (node (lf 7583965201) (lf 8265105231896812109908) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389300) (lf 76973062455308) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237127) (lf 1008913530592428078) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651826838) (lf 9150404808059149271080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 936853735786283028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 765702102512386084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 1117024659922944112) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 8265105209906579554348) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 882806688410271800) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 91265639841830) (lf 3522845) (lf 3522845))) (node (node (lf 12416524453) (lf 963870381587218448) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 1135007169977434164) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081577) (lf 12818546776) (lf 16712081577) (lf 16712081577)) (node (lf 3359063) (lf 882808888305942588) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 909834884116725828) (lf 1597575)) (node (lf 8633913991695816810658) (lf 1117002666804314128) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436383245) (lf 1135026961187029044) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 7453223273088327909388) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 878294296783290396) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 8265042150715703230492) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953392339) (lf 9298276037806919712880) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 7748434233061047418900) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 1135014320695902262) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 8265123222106065813544) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 936853736860024868) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 7453331372673524531236) (lf 2105595) (lf 2105595))) (node (node (lf 1400995) (lf 927833887449874448) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 6863008546213539004462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 936856487451033668) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 7674728338052042227762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3408249) (lf 909835983628353606) (lf 1613957)) (node (lf 7315365933) (lf 1080981565829988368) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967751) (lf 8043735289215570313288) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 828739304498331660) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1008913530189774888) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 9150359772062875484200) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972369429) (lf 909832137485139980) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259286072) (lf 882786896999645204) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 103914386186389) (lf 981897979403911246) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 8855220876281263800364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 936853736994242598) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 891802893421166628) (lf 8658067553) (lf 8658067553))) (node (node (lf 1368103) (lf 1008900880973791248) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8265042160611307880494) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 936857580520210502) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 97863783383090) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 114356457766992) (lf 13355901063)) (node (lf 96218744414351) (lf 7895963154052764991516) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 8265096221399022469198) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7748542315054057996300) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371454885892) (lf 95668450787374) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512781245968695334) (lf 927833887449972776) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134704470319301) (lf 860278798225293332) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315739) (lf 81370035191828) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 7822320301741961707564) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556701) (lf 105014769844266) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 1098968476817391652) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 100059182432272) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8265123225404600696878) (lf 13490512069) (lf 13490512069)) (node (lf 16712081639) (lf 122609103372362) (lf 16712081639) (lf 16712081639)) (node (lf 3162443) (lf 936849883469054008) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476787339) (lf 113260637044752) (lf 11476787339) (lf 11476787339)) (node (lf 335889) (lf 8855211860285916020764) (lf 335889) (lf 335889)) (node (lf 62128917192721) (lf 9150593983432754987092) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641320661) (lf 6936714443421567451156) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 7600959370658021179432) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 81370236518420) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754468946164) (lf 7231925407792333471780) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1318945) (lf 774704900767711248) (lf 1318945) (lf 1318945)) (node (lf 1441222253529727008) (lf 8855446056262632734764) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 106390194929471083827036192) (lf 1098983324787834936) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789))) (node (node (lf 32438747504683) (lf 1116992771199516688) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398212802) (lf 1135009369000722484) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664420122792) (lf 134153237332056) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3539287) (lf 909830484996472892) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 9002947960054632546364) (lf 155653)) (node (lf 90068884532266470469812234) (lf 963872580610506768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241787979) (lf 1117002666804314164) (lf 6241787979) (lf 6241787979)) (node (lf 1925227) (lf 134148203995228) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 119857706909712) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7379481341585722294300) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 9150593984532266614870) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104664461525) (lf 738671708655091732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416376981) (lf 117660831105076) (lf 12416376981) (lf 12416376981)) (node (lf 8120639541) (lf 9150485872852442087464) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348821) (lf 1098983322371915796) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754468896956) (lf 801730899799851044) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 6509830161) (lf 927827290380009488) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 9298276000423524368428) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 945860937725395004) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 93464663097386) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3244397) (lf 9002947964452679057476) (lf 1597587)) (node (lf 3020251173) (lf 1008919572671741968) (lf 3020251173) (lf 3020251173)) (node (lf 6241689613) (lf 1135043453861691444) (lf 6241689613) (lf 6241689613)) (node (lf 7449731119) (lf 7674593209172499939340) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 900827138327379996) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 9298167905236374257692) (lf 31339638579237) (lf 31339638579237)) (node (lf 133604958691475) (lf 12818571352) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 7231952420594004721684) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 1135014320964337722) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 9150666016837537234984) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 104576584825608357357961242) (lf 105014367191076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 9002857874867945439268) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044227608610) (lf 1080956277062172688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630151028807) (lf 8855256906177794457646) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990851) (lf 107758515585092) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 7674737345251296985138) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 1098987168515063878) (lf 13221666949)) (node (lf 95119232770189) (lf 1080987063388209168) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 8855401035659521736776) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 7453367388276404027404) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299813) (lf 7379481348182792060968) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158293) (lf 105012756414476) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114361) (lf 909808494763917332) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386137229) (lf 981901280086278228) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124077) (lf 954857684640104492) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 91265841201190) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 909817291930681380) (lf 8657969249) (lf 8657969249))) (node (node (lf 88859811120682653817520134) (lf 819750793317302288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 8265069182209072152622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 108858027245638) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 7453367412465659838520) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646725) (lf 92369915805712) (lf 115454895652946) (lf 1646725)) (node (lf 1071961176664260750) (lf 9297915703657241051164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412305) (lf 8265123242996786741326) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 936825694481678348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 878304193596047406) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 1080956277062271016) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112082825364) (lf 846758100181942292) (lf 117112082825364) (lf 117112082825364)) (node (lf 9298289549712696230074) (lf 1098959680724369428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1080983770423492698) (lf 1319055) (lf 1319055)) (node (lf 139100906021021) (lf 8265069181109560524844) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 105015306551346) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 7674692302657953431590) (lf 3178773) (lf 3178773))) (node (node (lf 1333096278779019300) (lf 117653515960336) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027399365) (lf 9298167915131978907694) (lf 14027399365) (lf 14027399365)) (node (lf 16712081637) (lf 122609505894480) (lf 16712081637) (lf 16712081637)) (node (lf 3457359) (lf 101161244491832) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 7453376426261984362564) (lf 1138821)) (node (lf 102815948431499) (lf 1135009369000722448) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315480645) (lf 963886874261880884) (lf 7315480645) (lf 7315480645)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 131952334995472) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 837755296490618908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131956429430984) (lf 9298276023513268551766) (lf 131956429430984) (lf 131956429430984)) (node (lf 1117027414004498644) (lf 747678907909849108) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1515681) (lf 136352529055796) (lf 1515681) (lf 1515681)) (node (lf 12416639145) (lf 8265096200508301541416) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769431) (lf 860290893927120932) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 7305739405685070168100) (lf 1056863) (lf 1056863))) (node (node (lf 1843361) (lf 1116978477548142608) (lf 1843361) (lf 1843361)) (node (lf 1613893) (lf 927837185984856110) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 122608163717180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 828760193877082162) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 9002956971651933814852) (lf 4630618117)) (node (lf 24741897609229) (lf 963886874261880848) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 9298113878533520130106) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 765688909715030028) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190347636870) (lf 1008913529384468508) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538661834773) (lf 6862963506918730334248) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929188018558074372242) (lf 860280996711710732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150697582724241866934) (lf 9002839851673342902292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 1008916278633300040) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 6715398563727063498796) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 860285396503117862) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 7748515306650433257508) (lf 2023615) (lf 2023615))) (node (node (lf 95119098552453) (lf 94561490010128) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 7896044228741662457902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 107764958199876) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 9002920932959310135346) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 3391869) (lf 945866979670638666) (lf 1171591)) (node (lf 95119165653132) (lf 1135039055815114768) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092566125297806) (lf 8855419050058031251528) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896947) (lf 882782498953134092) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 954870334929666092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 8264925063722461151272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 122604942491660) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 936830092528189460) (lf 8389615707) (lf 8389615707))) (node (node (lf 846764701413228684) (lf 1117009268907638868) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860085) (lf 7822239236948668891180) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 860285396771553322) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 9002947946860493013028) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005875314855) (lf 954858784151683088) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964805) (lf 8265096203806836424750) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892551) (lf 111063492919370) (lf 1892551) (lf 1892551)) (node (lf 3211591) (lf 882806688208945208) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885787659) (lf 107214061027344) (lf 1098993765584830546) (lf 2885787659)) (node (lf 385065) (lf 6862963500321660567580) (lf 385065) (lf 385065)) (node (lf 5436416017) (lf 9150593980134220103758) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 945832894810177548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7822239234749645635624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154714382484) (lf 891794096455729172) (lf 134154714382484) (lf 134154714382484)) (node (lf 68727329235005) (lf 7231889378995314442276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 1080987068958376032) (lf 1269903) (lf 1269903)) (node (lf 138551150198940) (lf 8265096202707324796972) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 1098983324385181746) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 7674755353052736733222) (lf 3375389) (lf 3375389))) (node (node (lf 12416524455) (lf 138546787024912) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 837769590141796404) (lf 1663051) (lf 1663051)) (node (lf 16711983273) (lf 115461539430482) (lf 16711983273) (lf 16711983273)) (node (lf 3195219) (lf 7453367414664683094076) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 7748542345840383574084) (lf 1138823)) (node (lf 129205167055019) (lf 981894675969933328) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315480589) (lf 1080981565829988404) (lf 7315480589) (lf 7315480589)) (node (lf 15772246187) (lf 6936714439023520940044) (lf 15772246187) (lf 15772246187))) (node (node (lf 94568470126730) (lf 138549404860432) (lf 94568470126730) (lf 94568470126730)) (node (lf 133602945163411) (lf 9297996768450533867548) (lf 133602945163411) (lf 133602945163411)) (node (lf 102157552558725185994768402) (lf 9150666044325327929434) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 7231925398996240449556) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 963877534855512118) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 8265105207707556298792) (lf 136351858475176) (lf 136351858475176)) (node (lf 66526426865737) (lf 891802892548751396) (lf 66526426865737) (lf 66526426865737)) (node (lf 974959) (lf 828752498637864996) (lf 974959) (lf 974959))) (node (node (lf 417827) (lf 92362466721808) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 1080959575597154350) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3309875) (lf 9002857882564526833714) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1155205) (lf 3342709) (lf 107759388033092) (lf 1155205)) (node (lf 3020201997) (lf 1135023662652096528) (lf 3020201997) (lf 3020201997)) (node (lf 114912858300615) (lf 8043708267617806041160) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 7453313345080875483148) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 954870334661230632) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 7895981175048344272936) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076883) (lf 882810539720867852) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872528070710259515448) (lf 7674728321559367811092) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280076) (lf 1135017070347386952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 7822203208151649861676) (lf 138001260109979) (lf 138001260109979)) (node (lf 1126021967331803290) (lf 882796792805621798) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105473) (lf 9002893903664964468772) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 927836086473162768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 7822320302841473335342) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564517) (lf 1098986069003329604) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 97862709608498) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 1098989367538188362) (lf 11208351879)) (node (lf 3154468903) (lf 756690502795198492) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 9298167929425630068808) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 7674737324360576057356) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 1080971124496269356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 819747494782468136) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 1098983321835044876) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 945837291782946836) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 1008923977362178134) (lf 270351) (lf 270351)) (node (lf 8389107765) (lf 8855274919476792344620) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057693) (lf 891806191083634730) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 1098968476817227812) (lf 17248952545) (lf 17248952545))) (node (node (lf 8486285992611741450374) (lf 1080959575597105168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477229061658452038) (lf 8855401021365870575662) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16577781959) (lf 122609103241290) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 7674755362948341383224) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10403029131) (lf 107214597963792) (lf 134148204101724) (lf 10403029131)) (node (lf 368681) (lf 7895981168451274506268) (lf 368681) (lf 368681)) (node (lf 62128917192777) (lf 8855401042256591503444) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434528969722038816768052) (lf 1098955282677858316) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1499287) (lf 1080959579020197934) (lf 1499287) (lf 1499287)) (node (lf 9076653868811560468630) (lf 7379535391378320605224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 936830092729516052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 765702103854563364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 1135039060579942512) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 8855401020266358947884) (lf 1564855) (lf 1564855)) (node (lf 106389051217826615441096736) (lf 891813887665029176) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359007) (lf 9002812842170206535722) (lf 3359007) (lf 3359007))) (node (node (lf 1384613) (lf 981884780365135888) (lf 1384613) (lf 1384613)) (node (lf 120410416439435) (lf 954865381221548084) (lf 120410416439435) (lf 120410416439435)) (node (lf 16174882985) (lf 6376095832) (lf 16174882985) (lf 16174882985)) (node (lf 3424599) (lf 9002893916859104002108) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 9002920942854914785348) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1135017065582231568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315628113) (lf 1117015860944044084) (lf 7315628113) (lf 7315628113)) (node (lf 110016824881924623630630956) (lf 7674584201973245181964) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154255887) (lf 774708756574732316) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 8265105201110486532124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605092925651) (lf 105013293342740) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 801722103438393364) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 954870335869190202) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 9298140890235679752232) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 936838888822538276) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 7674692301558441803812) (lf 2105591) (lf 2105591))) (node (node (lf 1466531) (lf 954855485616750608) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 7379517380278345973806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 936856481008582724) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 882803389405626418) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 936857580050448454) (lf 10000375941)) (node (lf 7315234829) (lf 1117010363385823248) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 8265096218100487585864) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 7231970430594467725324) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 1080956280485314600) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 9297933724652820332584) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995625029) (lf 1004413776973873164) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125068344) (lf 882786898073387028) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 103914386186381) (lf 1008919577168183374) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 9150368781461153497132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555816989) (lf 945860936248999974) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056893) (lf 9002902910864219226148) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 1080958476085461008) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 8855337970971087274030) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876133) (lf 945864779774967878) (lf 1876133) (lf 1876133)) (node (lf 3522881) (lf 1098976173398655026) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 1098992666073038928) (lf 13356032135)) (node (lf 131403384971431) (lf 8043537106642709839900) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 8855392031758801862734) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 909804096448970764) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645553156100) (lf 107214061076526) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11437512781245968695318) (lf 954855485616848936) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 117112149942421) (lf 860280997248581652) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315707) (lf 81371108933652) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 1135024766928781398) (lf 778267) (lf 778267)) (node (lf 68723570810909) (lf 7896107278036934131756) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369885) (lf 860290894866645042) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 6789203551122010554406) (lf 3219847) (lf 3219847))) (node (node (lf 2751782949) (lf 102258474123280) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 8855419035764380090414) (lf 13490512069) (lf 13490512069)) (node (lf 16175128777) (lf 945870277333106768) (lf 16175128777) (lf 16175128777)) (node (lf 3244363) (lf 936849884811231288) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 116559171977232) (lf 13624270987) (lf 13624270987)) (node (lf 925737) (lf 9150359765465805717532) (lf 925737) (lf 925737)) (node (lf 123709085573321) (lf 8265123247394833252438) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664576213) (lf 7231862348601457147924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 7822320299542938452008) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 105013293318164) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606975676) (lf 7305712384087305895972) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214830097) (lf 783712100156669968) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 9150593961442522431532) (lf 565315) (lf 565315)) (node (lf 140752589668560) (lf 882810542942093372) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195173) (lf 7674728333653995716650) (lf 3195173) (lf 3195173))) (node (node (lf 32438747488267) (lf 1135007169977434128) (lf 32438747488267) (lf 32438747488267)) (node (lf 981897982089117834) (lf 927851479636181044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080990369708572840) (lf 12818677852) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3178841) (lf 909830486070214716) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 103360267747388) (lf 155655)) (node (lf 102816082665643) (lf 1008908577555300368) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315529803) (lf 981897974504865844) (lf 7315529803) (lf 7315529803)) (node (lf 7315742795) (lf 134153237332076) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957921293) (lf 119859854393360) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 8855220867485170778140) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955422773448) (lf 9298167937122211463254) (lf 131955422773448) (lf 131955422773448)) (node (lf 9298276040563618513108) (lf 9002749779680795328532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515671) (lf 119859854393396) (lf 1515671) (lf 1515671)) (node (lf 66524279119913) (lf 9298059825442386935848) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 860278799299035172) (lf 48934106603593) (lf 48934106603593)) (node (lf 1056891) (lf 9002812838871671652388) (lf 1056891) (lf 1056891))) (node (node (lf 794657) (lf 963856087935844368) (lf 794657) (lf 794657)) (node (lf 1630403) (lf 819750793317351470) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 105015977639996) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 93465736839210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 945863679793578052) (lf 7158066364012550996100)) (node (lf 4094009387) (lf 1080977167783411728) (lf 4094009387) (lf 4094009387)) (node (lf 7315431437) (lf 9150539923744552026166) (lf 7315431437) (lf 7315431437)) (node (lf 16175194347) (lf 7231889365801174908940) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 6420241649148895789096) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 860268902083624972) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 7674674278363839266836) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 954873085252239432) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 9298239969427482083368) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 90167202013220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 7305793448880598712356) (lf 2056431) (lf 2056431))) (node (node (lf 88255274378863047984037892) (lf 1116985074618007568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43435608825863) (lf 9150404811357684154414) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990819) (lf 107764958068804) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 891810588660383794) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 936859779073704010) (lf 13221798021)) (node (lf 103915460059277) (lf 1117015860944044048) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532684431) (lf 9150548940839411433544) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 7674728317161321299980) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 878297596391964716) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 7822203205952626606120) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076869) (lf 76972190007308) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018041) (lf 909808495837659156) (lf 17249018041) (lf 17249018041))) (node (node (lf 6936696433977169445004) (lf 1008922875703066708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124061) (lf 1080958476085526572) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 105014501408806) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 936838888352776228) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 837765192095219728) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9150512897748741242926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 108864469827654) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 7674728341350577111096) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646761) (lf 94568939094032) (lf 115455969394770) (lf 1646761)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434513) (lf 8855419053356566134862) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 936825695555420172) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 900815593925050414) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 1116985074618105896) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154714497172) (lf 882810540257738772) (lf 134154714497172) (lf 134154714497172)) (node (lf 2072701) (lf 6936723459416915230756) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 1117012567442522202) (lf 1564833) (lf 1564833)) (node (lf 139100905906333) (lf 8855364991469339918380) (lf 139100905906333) (lf 139100905906333)) (node (lf 778327) (lf 105015306584114) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 7674728331454972461094) (lf 3277077) (lf 3277077))) (node (node (lf 11342766245) (lf 123151745187856) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 9150666020136072118318) (lf 14027399365) (lf 14027399365)) (node (lf 16175112393) (lf 114356457824336) (lf 16175112393) (lf 16175112393)) (node (lf 3490127) (lf 101162318233656) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7674737355146901635140) (lf 1204357)) (node (lf 129205167038635) (lf 927851479636181008) (lf 129205167038635) (lf 129205167038635)) (node (lf 5033730061) (lf 1008922871206674484) (lf 5033730061) (lf 5033730061)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 131954482479120) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 92487031319405306755432466) (lf 1116978477548339228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 8855446081551400173658) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 9002758786880050085908) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101165808402580) (lf 138546787147828) (lf 101165808402580) (lf 101165808402580)) (node (lf 136901614297257) (lf 8855392010868080934952) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526426882121) (lf 882810541331480612) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 7453313358275015016484) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 1134992876326060048) (lf 303139) (lf 303139)) (node (lf 5704851525) (lf 954858784151732270) (lf 5704851525) (lf 5704851525)) (node (lf 1892581) (lf 105015977803836) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 9002839868166017318962) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 107758314258500) (lf 2483200005)) (node (lf 59926403964965) (lf 1008922871206674448) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 8265105217603160948794) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 801717706734059532) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 1116999920441557020) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299827) (lf 7379472340983537303592) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206032956583854226) (lf 860285394758287372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 7674692292762348781588) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 1008916280780783688) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001394393259) (lf 6862972516317008347180) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967331868874) (lf 860288695038050342) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958111) (lf 882795692824231972) (lf 1958111) (lf 1958111))) (node (node (lf 125905692598437) (lf 819749693805658128) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 8264979110216524578862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 107759388057668) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 936846584934170674) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3416479) (lf 111056849141834) (lf 1237127)) (node (lf 103365704237196) (lf 1135043453861691408) (lf 103365704237196) (lf 103365704237196)) (node (lf 8781650092566125265038) (lf 9150566955237920948296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255332403) (lf 882782500026875916) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8855220874082240544808) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 105012756578316) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 936830093601931284) (lf 8389615675) (lf 8389615675))) (node (node (lf 846763051944411276) (lf 1135023667417153620) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860061) (lf 8855256905078282829868) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 860290894329774122) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050849) (lf 945846087607533604) (lf 17249050849) (lf 17249050849))) (node (node (lf 100617059360903) (lf 963865983540641808) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 8855392014166615818286) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892519) (lf 111057050468426) (lf 1892519) (lf 1892519)) (node (lf 3227975) (lf 882806689282687032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885902347) (lf 10939170832) (lf 7248511064) (lf 2885902347)) (node (lf 385041) (lf 7379472334386467536924) (lf 385041) (lf 385041)) (node (lf 7584096337) (lf 9150666037728258162766) (lf 7584096337) (lf 7584096337)) (node (lf 68727329169461) (lf 76971988680716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 981880387217866798) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 909832138022010900) (lf 48934106587207) (lf 48934106587207)) (node (lf 68726792364093) (lf 7305676355290286866468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 1135011022429847708) (lf 8855392013067104190508) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827031) (lf 860290895269298232) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 936839987864404006) (lf 3391773) (lf 3391773))) (node (node (lf 1384615) (lf 900819985864507408) (lf 1384615) (lf 1384615)) (node (lf 6107553867) (lf 954863182198259764) (lf 6107553867) (lf 6107553867)) (node (lf 15369576617) (lf 115455097012306) (lf 15369576617) (lf 15369576617)) (node (lf 3277139) (lf 7674728343549600366652) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 909834882774548548) (lf 1204359)) (node (lf 129205167022219) (lf 1008916274136809488) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241787973) (lf 1008926169741606964) (lf 6241787973) (lf 6241787973)) (node (lf 1126030764498567338) (lf 7231862344203410636812) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774704907278172292) (lf 138551552344080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213598867) (lf 7822320292945868685340) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438002440724053245970) (lf 9298276025712291807322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 7305712375291212873748) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 1008913531129298998) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 909832139095752740) (lf 66526963769417) (lf 66526963769417)) (node (lf 974943) (lf 9002839860469435924516) (lf 974943) (lf 974943))) (node (node (lf 1351843) (lf 837761893560287248) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404162) (lf 1116988373152989230) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 7305793456577180106802) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1098986069003305028) (lf 1220741)) (node (lf 7315234853) (lf 981902372551442448) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967755) (lf 8265069196502723313736) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 7674674273965792755724) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 963877533915988008) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 8264916056523206393896) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369477) (lf 882782499154460684) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 7748515297854340235284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 954876383787122766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 7895990184446622285868) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 891817740720455718) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 7674737337554715590692) (lf 8658067577) (lf 8658067577))) (node (node (lf 1026913085091496068) (lf 954857684640038928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 7896107279136445759534) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 909835989198389318) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 97863783350322) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 1098989367538319434) (lf 13355835527)) (node (lf 25841409253391) (lf 7379454319987958022172) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 9298276015816687157320) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 891789699281633292) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645553156114) (lf 1135001675037114412) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 65424633258023) (lf 837761893560385576) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 1098955282677751820) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599003) (lf 945837292856688660) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 1080981569252753494) (lf 778273) (lf 778273)) (node (lf 4094009373) (lf 9297996777246626889772) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 945860936517435434) (lf 8389369941) (lf 8389369941)) (node (lf 1157563659344281824) (lf 90167201988644) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8486322021408760414342) (lf 1116988373152940048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477229061658452036) (lf 9150548926545760272430) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16577781927) (lf 111063493083210) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 909828285973217336) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11476770955) (lf 102265520603152) (lf 11476770955) (lf 11476770955)) (node (lf 368657) (lf 8043555121041219354652) (lf 368657) (lf 368657)) (node (lf 53331750363153) (lf 9150548947436481200212) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676543674628493180980) (lf 6567779561946705330196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1761431) (lf 1080971124630487086) (lf 1761431) (lf 1761431)) (node (lf 1515577) (lf 8264979106917989695528) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 945860935041040404) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 6789203550022498926628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 1135043458626453624) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 9150548925446248644652) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095537184) (lf 936853738202202168) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440927) (lf 7674692304856976687146) (lf 3440927) (lf 3440927))) (node (node (lf 1515689) (lf 1008906378532012048) (lf 1515689) (lf 1515689)) (node (lf 129206509461643) (lf 1008908577555300404) (lf 129206509461643) (lf 129206509461643)) (node (lf 16711753897) (lf 12818677848) (lf 16711753897) (lf 16711753897)) (node (lf 3473751) (lf 9002902924058358759484) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 936856480538820676) (lf 1335435)) (node (lf 8633913990596238000266) (lf 954876376337989648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6241787917) (lf 1135030259721961524) (lf 6241787917) (lf 6241787917)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 107212853116956) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 8265123215508996046876) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211795902611) (lf 105015306608690) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 801722104780570644) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 963877535123947578) (lf 14698127515) (lf 14698127515)) (node (lf 11584825526706189451290) (lf 8855446054063609479208) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 51133398212635) (lf 945860936114782244) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 846766895805202468) (lf 2105583) (lf 2105583))) (node (node (lf 1351717) (lf 963862685005709328) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 945863686705791044) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 882803389674061874) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 936857581392625734) (lf 11074117765)) (node (lf 59927477723173) (lf 1135024762163740688) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 9150539933640156676168) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242064) (lf 7453331359479384997900) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013707411) (lf 1116985077504344104) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 783718697629237288) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045651) (lf 936825694683004940) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 9002893894868871446548) (lf 16712130805) (lf 16712130805))) (node (node (lf 88521223348365) (lf 1008919579315667022) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 9297942734051098345516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 105014501244966) (lf 6241869909) (lf 6241869909)) (node (lf 8658034801) (lf 7674755351953225105444) (lf 8658034801) (lf 8658034801))) (node (node (lf 30239724199943) (lf 1116987273641295888) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489772093634) (lf 9150485876150976970798) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 108864469663814) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 1098976173398786098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3506559) (lf 114356457799760) (lf 1384583)) (node (lf 131403384971407) (lf 8264898035527627112476) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434569) (lf 8043744299713359953998) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315731) (lf 909804096717406220) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 10537312403) (lf 10537312403)) (node (lf 11437512781245968597014) (lf 963862685005807656) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 134704470319253) (lf 860285395295158292) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250203) (lf 1098959680724205588) (lf 16846250203) (lf 16846250203))) (node (node (lf 10551960966120767406094) (lf 1008926174237950042) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 95509714816837451367415836) (lf 8265042159511796252716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105181121531399715726983196) (lf 846774592856358962) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3285391) (lf 9002812839971183280166) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 109955995041808) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399367) (lf 9150566940944269787182) (lf 14027399367) (lf 14027399367)) (node (lf 16175128745) (lf 114362027802704) (lf 16175128745) (lf 16175128745)) (node (lf 3342667) (lf 9002947957855609290808) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11476885643) (lf 116561319460880) (lf 11476885643) (lf 11476885643)) (node (lf 7583637521) (lf 9297933718055750565916) (lf 7583637521) (lf 7583637521)) (node (lf 132505178595529) (lf 8855419057754612645974) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104933028069) (lf 7305649324896429572116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1135014320159031342) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 7896107275837910876200) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951382) (lf 81370236551188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975676) (lf 7674647265562168016932) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270365) (lf 85765396856848) (lf 270365) (lf 270365)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 123709957996704) (lf 882808887433527356) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227941) (lf 882798992701292586) (lf 3227941) (lf 3227941))) (node (node (lf 58827831894059) (lf 900822184887795728) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 954873077803057204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117019166727536808) (lf 7248535644) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3211609) (lf 9002920938456868274236) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 103361341521980) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 1080966172666970128) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436432397) (lf 1008919572671742004) (lf 5436432397) (lf 5436432397)) (node (lf 7315742763) (lf 134148204101727) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946296333) (lf 123156241842192) (lf 1946296333) (lf 1946296333)) (node (lf 63225878470707) (lf 9150368772665060474908) (lf 63225878470707) (lf 63225878470707)) (node (lf 131956429430990) (lf 9150666042126304673878) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461982863588) (lf 6789149498030877360148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1319061) (lf 123158389325876) (lf 1319061) (lf 1319061)) (node (lf 8120639529) (lf 8265069178910537269288) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882133) (lf 860280998322323492) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056887) (lf 6936804524210208047140) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 1008892084880637968) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 837765192095268910) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 105015977672764) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 6936804531906789441586) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3285391) (lf 945863680062013508) (lf 1089541)) (node (lf 3020251149) (lf 1117005965339246608) (lf 3020251149) (lf 3020251149)) (node (lf 7315628045) (lf 8265105215404137693238) (lf 7315628045) (lf 7315628045)) (node (lf 16175194343) (lf 7305676342096147333132) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 963877533110681628) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 774711498374479912) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 860277698176778252) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 7748461254658811691028) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 963880284506996808) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 9298275998224501112872) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 1098983323445657636) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 7453367401470543560740) (lf 2056383) (lf 2056383))) (node (node (lf 88255274414891845003001860) (lf 1134999473395925008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848834) (lf 9297978763947629002798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 107758515617860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 9002902918560800620594) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3219847) (lf 936859779342139466) (lf 1105927)) (node (lf 103915460010125) (lf 1135030259721961488) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 9298122893429356281928) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 7748515293456293724172) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 900814494413422636) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 7895990182247599030312) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672078421) (lf 105012756447244) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284664) (lf 9002920916466635718676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720662262378037388) (lf 1008922877850550356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389107771) (lf 1116987273641361452) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 91266713640998) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 936838888621211684) (lf 1056865) (lf 1056865))) (node (node (lf 96218610196615) (lf 900815587817930768) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 7896161322331974303790) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 108858899685446) (lf 1958119) (lf 1958119)) (node (lf 3342661) (lf 7748515317645549535288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109962438164612) (lf 107213926793232) (lf 1098993765584666706) (lf 109962438164612)) (node (lf 8781505959233624260750) (lf 774704901304713244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 9298140911126400680014) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 9002947933666353479692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 900827139535339566) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 1134999473396023336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 882786897200971796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 7674593222366639472676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1135026965952036954) (lf 1826977) (lf 1826977)) (node (lf 103916332482716) (lf 7896161321232462676012) (lf 103916332482716) (lf 103916332482716)) (node (lf 778319) (lf 97862910967858) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 882796792335859750) (lf 3293461) (lf 3293461))) (node (node (lf 11342766245) (lf 131948911951888) (lf 11342766245) (lf 11342766245)) (node (lf 1646789) (lf 9298239972726016966702) (lf 1646789) (lf 1646789)) (node (lf 16175112361) (lf 122609506025552) (lf 16175112361) (lf 16175112361)) (node (lf 3539279) (lf 1098979471933505592) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 891820485607211076) (lf 1335429)) (node (lf 129204227498123) (lf 954873077803057168) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315628107) (lf 1135023662652096564) (lf 7315628107) (lf 7315628107)) (node (lf 16846250187) (lf 6272631652368769122316) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771370446980) (lf 136350381572112) (lf 85771370446980) (lf 85771370446980)) (node (lf 102816619585683) (lf 1134992876326256668) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 9150593986731289870426) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 9002776801278559600660) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1269787) (lf 138551552344116) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 9150539916047970631720) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 882795693293994020) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007727) (lf 7674674287159932289060) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 774711497837576208) (lf 319523) (lf 319523)) (node (lf 6778593349) (lf 963865983540690990) (lf 6778593349) (lf 6778593349)) (node (lf 1925349) (lf 1098983325056270396) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 7674692309255023198258) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 107759388000324) (lf 4630683653)) (node (lf 59926403964941) (lf 1080980466318344208) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 9298140900131284402234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 9002812825677532119052) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728588) (lf 1135014318951071772) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 29140480991253) (lf 7600833269868454576168) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 860288693293219852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393785) (lf 9002857866071852417044) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51131384569877) (lf 1080973872671359048) (lf 51131384569877) (lf 51131384569877)) (node (lf 102816351084699) (lf 7379481350381815316524) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 860290894061338662) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958079) (lf 882795693092667428) (lf 1958079) (lf 1958079))) (node (node (lf 774711505958748292) (lf 837764092583575568) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768159698950) (lf 8855274920576303972398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 122608700719172) (lf 7315693605) (lf 7315693605)) (node (lf 3277117) (lf 936846585202606130) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1368199) (lf 3506557) (lf 111057922883658) (lf 1368199)) (node (lf 103365704188044) (lf 6346436651858344083484) (lf 103365704188044) (lf 103365704188044)) (node (lf 8781650092016033906830) (lf 8855446071655795523656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 9002893890470824935436) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 9150368779262130241576) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 76973062479884) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255135803) (lf 9002947938064399990804) (lf 8255135803) (lf 8255135803))) (node (node (lf 846764701413179532) (lf 981902379597906006) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4094074925) (lf 9150404810258172526636) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 882810541734133802) (lf 8389402717) (lf 8389402717)) (node (lf 17249018097) (lf 90166128214052) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005875364007) (lf 981880382318559248) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 9150539919346505515054) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 111063492952138) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 7674737348549831868472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033517067) (lf 13086654480) (lf 134148203970648) (lf 5033517067)) (node (lf 925743) (lf 7600833263271384809500) (lf 925743) (lf 925743)) (node (lf 6510223377) (lf 9298239990318203011150) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582389332) (lf 76973062422540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237139) (lf 1008901984982138926) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 8855256902879259574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254355) (lf 909808494965243924) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658419804) (lf 7674611236765148987428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 138551150084252) (lf 9150539918246993887276) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827023) (lf 882810542673657912) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 936839989206581286) (lf 3490077) (lf 3490077))) (node (node (lf 12416524453) (lf 954863182198259728) (lf 12416524453) (lf 12416524453)) (node (lf 99740291233317385788735498) (lf 1116992771199516724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081609) (lf 1098993770618060882) (lf 16712081609) (lf 16712081609)) (node (lf 3293523) (lf 882808887232200764) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 909834883042984004) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1080973869248479248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315529797) (lf 1117012562409111604) (lf 7315529797) (lf 7315529797)) (node (lf 8389533805) (lf 7305649320498383061004) (lf 8389533805) (lf 8389533805))) (node (node (lf 94568470126724) (lf 756694358065217564) (lf 94568470126724) (lf 94568470126724)) (node (lf 837769598262853778) (lf 7896107269240841109532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020455122562727954) (lf 9298276029010826690656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 7674647256766074994708) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 1080963977066709046) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 9298122875837170237480) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691792317210438565960) (lf 909817291058266148) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093889000144529899614) (lf 7231970443788607258660) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1368227) (lf 900812289282998288) (lf 1368227) (lf 1368227)) (node (lf 954873085387358340) (lf 1135002771930906670) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 7453367409167124955186) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3375481) (lf 1098986069003436100) (lf 1351813)) (node (lf 4094009357) (lf 1008923970718318608) (lf 4094009357) (lf 4094009357)) (node (lf 114912858300559) (lf 7896161336625625464904) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 828739303424589836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 1008898686447255592) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286613) (lf 8855211866882985787432) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610195) (lf 1004410478438940684) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872496543863466033208) (lf 882786896731209748) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86322065875085) (lf 963883583041880142) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 8264925065921484406828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321755) (lf 891803992060379174) (lf 6510321755) (lf 6510321755)) (node (lf 8658067569) (lf 891802892078989348) (lf 8658067569) (lf 8658067569))) (node (node (lf 1026915284114751620) (lf 963864884028997648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 8043681231726390607918) (lf 118210990497927) (lf 118210990497927)) (node (lf 2007269) (lf 909835982755938374) (lf 2007269) (lf 2007269)) (node (lf 3440961) (lf 1098976173398622258) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 114355384025168) (lf 11208417415)) (node (lf 61026049810471) (lf 7822176177757792567324) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 8043735292514105196622) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 7674755338759085572108) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645083369476) (lf 1135014320024813612) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437233557518980268054) (lf 900812289283096616) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 64327135043605) (lf 860277698713649172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 1080981571400237142) (lf 221207) (lf 221207)) (node (lf 8389107757) (lf 7600959372857044434988) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 105014769680426) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1098968476817260580) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 1135002771930857488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 9298122879135705120814) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 111057922941002) (lf 15503777959) (lf 15503777959)) (node (lf 3539273) (lf 909828287046959160) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13624254603) (lf 109962102112272) (lf 13624254603) (lf 13624254603)) (node (lf 925741) (lf 8264916049926136627228) (lf 925741) (lf 925741)) (node (lf 62127843385361) (lf 8265123246295321624660) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028083) (lf 6789140490831622602772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 9150422822457658785832) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 105013293285396) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719037) (lf 6936777502612443775012) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 756690501989793808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 499769) (lf 8855419034664868462636) (lf 499769) (lf 499769)) (node (lf 106390194929471084095471648) (lf 105015709368376) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490079) (lf 846770195682263082) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 1080963973643681808) (lf 1400875) (lf 1400875)) (node (lf 129207314768011) (lf 1116994970222805044) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117024664420122824) (lf 7248535640) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3490135) (lf 7674755365147364638780) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 936856480807256132) (lf 1597579)) (node (lf 8633913991695749628042) (lf 963883575726948368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315529741) (lf 1117024657037197364) (lf 7315529741) (lf 7315529741)) (node (lf 7584211023) (lf 738667311950757900) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9298140883638609985564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361361107) (lf 105015977697340) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 9002812830075578630164) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281258) (lf 9150593959243499175976) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 67626072629275) (lf 105014367027236) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105567) (lf 846766896073637924) (lf 2105567) (lf 2105567))) (node (node (lf 29140078370853) (lf 981877083783626768) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 945863680263340100) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 882803390747803698) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 9002947965552190685254) (lf 13221601413)) (node (lf 59926403915789) (lf 1008926169741606928) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 8043744296414825070664) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 846753703007846412) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161191059) (lf 1116999921246863400) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 6715398561528040243240) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1004417075508805644) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130745) (lf 9002902902068126203924) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914654638229) (lf 1080977171206242382) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 819749693805723692) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 91265841168422) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034785) (lf 909817290588504100) (lf 8658034785) (lf 8658034785))) (node (node (lf 56628540203047) (lf 1135001672419213328) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 9298059828740921819182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 108858027212870) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 7674692312553558081592) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 3539327) (lf 1098992666073071696) (lf 1646727)) (node (lf 855780147877691534) (lf 8855193845887406506012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523123217) (lf 8265105228598277226574) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 909804097791148044) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 878301994572759086) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 981877083783725096) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 860288693830090772) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 81371108966420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 1008926176385433690) (lf 1319067) (lf 1319067)) (node (lf 103916399599773) (lf 8855337969871575646252) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 7674674288259443916838) (lf 3375377) (lf 3375377))) (node (node (lf 3825541159) (lf 113254932578320) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 8855446057362144362542) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 114355585351760) (lf 16711999689) (lf 16711999689)) (node (lf 3359055) (lf 945857082723811384) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624369291) (lf 117658683621392) (lf 13624369291) (lf 13624369291)) (node (lf 925713) (lf 783712100559470620) (lf 925713) (lf 925713)) (node (lf 132506252353743) (lf 9150566962934502342742) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028053) (lf 7674584206371291693076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 113262784528436) (lf 14429905047) (lf 14429905047)) (node (lf 8120639543) (lf 8265042157312772997160) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553853078) (lf 105013293449236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754468946108) (lf 7748434241857140441124) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 6509830173) (lf 837755296490422288) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 9150666019036560490540) (lf 614467) (lf 614467)) (node (lf 140752589668512) (lf 891817742196850748) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260709) (lf 891806191956049962) (lf 3260709) (lf 3260709))) (node (node (lf 90068884532267570048622626) (lf 927843783054671888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1053962173196812426) (lf 1008916274136809524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664419893416) (lf 14966161500) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3277145) (lf 936852082760745020) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p26279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe141de43bf870a0efa1fec38707f90ffe1c383fe895b0e2425644f98ada13e227dc56d09f514d62b585348a6315ac298452f8ad614ba299c56b0a653e1e1c38f868afb15a42be457b8ad215ea7b3c30f1ecd44a60cc9128836b06540da50b38ada42ca86fc19b21bd42ee1b990ba8f9700fc3e542e3832e0b8a84ac043212945ce2db8686a2e3014c0e9516f805e0e423b3c80d0ece035a8b6c5b70bf21664343514581ea45123fbc8190fed1e7641e879ca2d7081419b5167a2ce2b928b4c11b0289459e13c89e8a2cb444c4185163814a0284012439186f60e427b3c3730d3e03cc1774ed18ac21d1c2ba4e8b9d1612dc26784cb1d693a2e74584c3097e3ada745ced109ae4092255c38909553a267448f6709ae3a2a744c4cf09963a228b0c0f50769454639f85110a9a45448afc17f103604c43b8c7bd0ee115e62b08578a2bb14442838b12a2b717342fe51598c4e18942d3515786e603cc1755155822e00928a9c813107720f441d51518ac205fc2a68574a29f17342fc4e6188161094730514d9d7a40c425c902aa2971c6c39186f8895719842555149823202240a251478e961bea1dac56d0d4a0ed427f51458ada395c89d86a509fd12ae06484aaa2870e1c30985a68aff15a40c5874d0afd0ce61b88338a283062c2bf513f830e05a40a4513d817e12b289dc04f03a944e62ea85d10e610a2e0c9828aa26f0e2405f84aaa26b1b5c19c50e78e96439a899c389095544c607982f0a25f065c2e681d086770dc419d512d86e21b5c19d512b8236052a894c61301020872893c7350cd21bc2132c37504c906de0ca85bf036d449630386092031448e13091218c6618bc2d3458189021d4c2c04e5d9cba4484725840b1ce1448672e912108123932890c40f1cbb397c72e84211c85447e5de826d1431447639b86f0a23703d427e5119882210348195111832a091c88851178d12195427147c5901a1f120dac5c1008a06d288ac0b5005a0b1c26190af2169444e4068766835f00f40d75111807a06da3b4c7c70f621da2887c5970b321b8a72bc5d71cad44362888574a2171cec1bc51098ac21d0c23c8576a20f16ec79847638f221d8a882c1b30e921cc2362c6bf0d8a1cc23c8c8450f21440e0ca80410369440606484ae812f16ec04b50ff85be395a82bd01d0842415a845c02521160a4c17750fd80ee0fea87dc81121f321343b641b38da61b442d34097832a06ca049c0930016025a0e9c19703a5421603b83fc9caf065c8424e459cae408472290109caf395c206840b1cc9395e82484251cad43de36a86fe9c8b104c2058e44889715bc054844aa1eb01dc1ff50f38db2127c29850f18c1e169a877d0ef2042108c73250ef8842109c72250ed9ede10947114e639cc64174212901ea1d71ee440bc819102d04563678115064143a61b886df21cf189439850e58ad215fa871c56b06e21b8439850e180860e6286fc66101920a6a0a7c6510b4e1a6c345414d829a057c0a750dd8566135c05980d8875b171402483aca1b70fa403350d98c56190a86bc5b921ab3f247f284211fc5434e019808ea1a31b5c39850cf8e961be2866c7590f7d432e2c9858d07be0f02864c6e709aa19d2863c4b101ad1d9609580d88ebb061c08640d38f861d743b280d2a18b050c0464823906a208a861c13b011943060a0808ca17f1ba433a50bd8076023a85dc6a901fe0bba85cc07300e242de083810102ed42d62d982c7035142ce35480ff09f942c63bf88270ec942be3bf875d0eca035a856c6bd0d821cc2855c03f073142a63148642a14f058c0b082650e520bc2852c62b04c9428e36a8530836316ec0d850a180ea02320b3c16702c213f4398849b0c22169a84fc5690b0102ee1c380ba85c717340f582e300ae0752081c10302ed02ee309808107f902e605d80b902ed42763c888451059112e31a844a84c70dd4131507b8ade18d42274703826e04f40448177017241ea380c7010e321c0a83dc197011e009409b813d20f53e360cd8f8ca13715bc22547d9a11205da3e4c8450fb11d663ac87c8a12f06540da5095870642523c5c8450f153de607a81768c0b181c3028f788fdb1d743f647cb8b72425a3adc75b0f9542662e0908e8f0f211c3c3509787060f8c1cc50958b7a137c1ce425f86ea097a849c787108e1e32848c5bb0b7238523c2c8450f09423e0ca81b6a11b20543b0c82b0ec103f607c80fd0049422e07d80f70049422607880ef0049421e36a811d0a61421602d81d48d1f02f414d46898d1e16443444af186060bdc1808af09c5708d411982231c553d667a8823b1c3938867ac823b1c413ff67fe84b3098a3f1a7fecfc909763f7a7c6c0bd0cae0a6a7c3c119023a0ffa47ac8f51fae10947e148f5882610347e6488d884a3faa153c16302d6052a0d2c18d03490a861508f87054e3c8c1518f9285433e3415c82a1056a3c12153c2a7057a3bda435c86b11ea09b44464ff3870e0e0c7f98ffd081240227c3cf871f1b3e3415682c31de93e3678a82a91f19420e137827f13893e1e7838f8705623f0283ed07d20fe4206627846f142d41fe233846b08a6288a83ec46908da115c61a486b84de09fc435471f8e421c7c029907b80ae05da83cc26f04fe275283bc03f07393b4e25a84c51da539b67368e6f084641b2736c425084239b283ac18506f1) (q (ReplayFast.packedGroup 6 0x458a60bcc030a9e14dc6118c17237f1d2c87b51bd8d421cc28ddc0e50289468e32d8730a3371ee440b8578a333046c8cc4bef8c22087a546c4990a621c8c27e4133a3462a344f48c031216242413f8c1f04f22b945f78c230ab604ca5f7c7530eaf179c2ee81b30dfd0b46328868a826727a454691a304fe307c23f8c0904da2e543158275168e09e4572809d0ace021c0bd813323362fda099c35902221b34099876b21f21e943ab87b506420c8c88582d103ee2fbc0e28260826704441a28132a34727a48d1827915c9468e5468c1b0aa227a4043817b1806242c48488510e8e0e9c1368b9506ea18ac13a8b472346308c3a585e70be617740d98483228e15bc054873104c6194410485a6a3472d1c40890f902f6300c1ac91a302662fdc0878113040a305c370833aa373154c39c83a6a33b081438c871d067605ac8cb5199840a465c392833aa2cf1b341914f798ada3de2601c85122ce27a4601919d233146de41787b4a33b467442891b3831246c63a990e4a33346740c389e92366467413a8b4710a209b45ca862b22ce46c41229198a36317cc2f3883521c246c28d9d19d13d2306c13a8b4706ca308c1af8bf70d9a21441368b950e8e060c8b3890b1212153c1d3880f0f4a18ac19f91b3214a098c0e381f7040e0914191810f028e46d607180dd004946ce0548065090546c60a3816b03da42928d7c7f309e546b624c911aa343097c132862f043946764f4919d04ea2d1a3e3c7830f8d46764f491a11836467442891ab8e9645028d0c46f233a0d845fb8a8d0aa21d1c546811102fa0cfc8d083a6a353027c21851a78dc214d28d2c50907421a5c07684f2a34704442a9817f2343204487c80870265467e07982eea33b0dbc428916706d627a41368b9523370814315919983da09828cbc20504c5214660f827f13d11dc63b88850980711ac2f98c029c5338a411f8f8485d70a3c1755195843e092a8c9c3b30b4d464602781d28de71bcc1d3518f8b9a074a8c6c189213d462e08e8532a313056430f842ea30f175c1e151858d9614928c1c18701ca051a8c0c1270dc214ca8bfc32303ee098a8bed0eb074d45ee079810ca2f304cc87d83a6a2d7187c1d08430a29b00dc8645145a182019a898c62b04c5448e31a8262a23300e488ac05100cd44362e6913a835f091c0d750ef8b720e52379c6f321cf20bc40850dd808243262dd9096a18b037c08650c1809601340bb482182ba208285ac3b109fd429e3158260a1171eb440d4e638192198414e485f806e425a3c4c8170f112176004801501d1059e0cc816690b70dcc84548598076431242ac197228921361b9913090970dd489148479d164532422c73f221920f62d590c8906b43bc731482b86e245aa40cc4132231203636990e6900b063488a47bd82ca429a2bbc02d2169125601990c0851300bc86e41ff8066436a0c9c193051106860c681a0832306440ff42038322080a100c19104010fbe1bf83ee874f15842bb437d86fa0e9a0e1c18f038507060c781c0834f06340d341a3831a068a0d4c18d03510a360c9828c87030e0424a43a986fa0ea21d5c37d07550ebe1be83ae89230e0424844938702124a290c5630a4114962b18524885f159c21747bb8f7a1eea3d6c7bd0f591e863de87a082bb20640ae476f90321dba3f2c8190fc91ec640c88048f071ec43c147ef901a1fba3f1c82b0fc51f5641587d48f3320f43cc47f3907a1fca3e9c83d0fa520be426884a9007213440147a7909a1e9a3cbc84d0f2d207642a881c8eaf21543ab480190aa20023f8c8550fe11f7e42a87de8f4b21543d2479b90aa1e6a413c827105d202641388088fff209c3ff47af904e1eba3d1c8270f451f6e41a87da8f1f20d43c747fd908e1ff22c5c8450b15001e42280068fd321143f4471790b61c5a42bc85f0e2d214e42b87169043217438b481f90b21c5a40ec8530e2d162e40e858a8eef20842c54775903e162a0aec77702b91dce3ba815c8eaf1dcc0ae40078eae001a3b6c17f0ac215dc408884d0eda0444098884b0d9a1bc440788550f4a0acc19045238ac6148a278c56509e113ce2b284f2885b159c216442b8ace10aa218c5670861125e1c084968aeb15842ba45738ac215ca769c4cd1da53b460c28ed0a14715ac85145818ad216028a0c569228144ee0cb913aa0ef0e0c83b511b8ada446a8a1c199228544d61b89134a27b0e2489e51078b72441a87fc5d721fd06be0ca81aea213060c88450fd870e43f2880c661220143d61c390f4a2ef062487250cb80a2432a0d8c195036142161c39084875b0df41d650e187064382855c383215543ce2b590f2a14b0dd4852426186ea0982133c37504cd113e2b7844e842f066410b421b8332086a10cc199043145d61c3907687370e0c1cd439987060e62296c56b0a590e5e1c18396873b0e0c1ce439587060e521fdc38707f50fe61c383f88d1f066c34744498ade1122223c56f088d11362b7844c85db0dcc17642f186e60bc2179c37305e50cf61b8833c866f0dc419b41d5832e07520e8c19703a1075e0cb81d6843b066410e429783360a5a14dc19b053512be1c484ae87870e141e145018ada140227fc56d09fd13f62b684fc85d70dcc17542ef86e60bba14fc19b053d0a660cd8298853b066c14e421f8332087a1e2c38507890f061c283c0877b) (ReplayFast.packedGroup 6 0x7cc0fc4cd98cae0a62654c34517f11e4e03b808e816f1e4c6959225016e07d40fc464f8b6e1a2a1c0ca8b068e2a3a10bc075042d02de0fc80b71a620e04099864f00ca43ba600c02d0ecd193e696817302ca34f408686b109be35221c0c1730e42059439585f521de043426f86c6816f05cc0b2810d03f2076401885b5034e1e043e287790fd21e4c6958d2d0e421cac69e80b71a921b1c3588132816f07e402e80651a7a300409985b7016e1a2c2cc8655195234ec25a8390816f12c426e83911a76143432780b7070130060fc805d00ca34b41b883750be217841bb8d2f1802488c6544c01971209bc6004ca99a7a05cc393816d0e560f3c1e58d391a6a0f0c1e084fd08661954299913c97d71c8439586c68f2707e40ec837106e60a6414b90df23a2195c0588d3b19b2352426182c7005a16cc3b3d0af034d07e61b883730ece34143c98d2b0532437c8e8921d0cae34ec66c81f91a92088440247938ece3414912879283f30dcc1ba8d41170a0dc45f587671a0a2cfc0fc8d29042e01d46a2823f19511e4e1b98d4115a60dd49134767a44248cc69581b51a6235046a490dd19b248c401784d72452192414587670f2548ce1b8837305320a5c2c8800d212d48a690e82b31a55489e1358b84a43f00e41f383989a8348a48a68d051a8234f40848cd92466489c2d9921ea46712c426684cf1a6235242de80390739489e6a0810919b248c48a68d05005a48a4356922701ae444c41892331a5648d46a486490ce548d66a086c3245148ce1b883730532191432b86731a9148c61b88373016202cc14b8d2a9a8348a4390872b1a821b1a917c2fd15b53506696914d1a0a078491592270e4205946a090e515c148b632a913c9a8334f491381730e56350456d850f0a062b5c56e83e109fd3506914922701ca19fc5298ae70aa63502915c17302ca0432914d22706e604cc18982ff1a59489e90e8d2b244e34149108d490566437466c5227a43a34ac912c2a3055e34b40848cd8a447039433f836aa44300dc2df9096a43b0dc41b9921ca43f1b0c6a4521d85320a5c8e885910cae003466c90971a920b1c682512d88fe44b290dc35322154866366881ca42f0d1c0768697050a0bdc16d910b0f361eca3e3c7c70349468e0cc819704c1197e32f91a285b31a5414282fb05b148567528fdd058e3c3a891c02522c6448a909c02d034148160c580f521ca1c6c27f51d982d214d23fac183013a47642bc47f1813a1fd43f887e3101e10c43849204a423049c3708530a1cf1ce4873520f8ea21b1a906c75122ed482e08886cd0641482635382f2a40f1d1c902471f8e3a1c7c1325205830611d42bc52038f4e214a645c0fd09fd315611d82351c21311e71c82331e252a5e6458a970a16313429c8c54952f2a5c2a98c46991714542848c7f0a72322a7accf59046a08cc737520181fe1402379c6cb0de547fe34986b4a0a3045c0a250179cba206480b842520a147f606380c302ed47ee8278e6f081a40ba54fc54f0aa214dc54f51f9893213e2736ce6d205947de1f290eea3eb06242be51f3a3e6291422a8a26a3e711bc22c8c6aa3e30dc408d8176a3df046c19d51ed8c6a02a422651c581da4712381c3630e05283622a846f08ce283289ac11b226947ae17b89f88f3f44d4300c6570d1517fe2ff858d0c010736076869702ba1e7c16d40e7814a073413240df81be039c01251e9806602328f3c49909f9476e8ed8121052d479603b8b94a3c712148e3c635238d478612f817105e5476e86f91db0531477e308821ca3bb03940a447ab8f5604c2550c54f0ab62a828edc65f0a61476621788158fc620528ebc11701c2051a8eac2850229474e1428320a3a302f414b51cf81fe13fa873c57521ce1bc28e6c09d01362f12379c7390de5472e8b18264a3930e241c3852ea38f02a413251c58d2e0b6a8e1c44b225227a2862c05d00c242248628024a35f46bc3f051b18e321c748cec533233305ac84d47ab8ede1eaa3b6c5530ed9448e10382629fff03d485a4c1f82d614ca60dc1c504c2097c3948c0982e20bc2601c499216527a60549122826727a413f8c1f026611447ff8c090c52300c60d87530c853ffe22c81329847045c06e8148982f00d48608024980711bc0994b478b1e167c345428f84160a3a401c803102104ce0998b4704ea27a25fbc075172b00cc0484ae58f8e0e42099c9e90266300c13f826d183e2e544858c231ffe2fdc1a38c1715c93ffe315919d0c85305e0998c1718063ffa8b3c1f3049d44b63a9909e9b17061c0a24ae598361d4c86c490b8e964362147c28f004924262dd85fc90a31d348bb475782221d5a415c117023200923b0c0f509fd1d5e1a691668e07046c89643238e361c8c37f4133826627a4191818904fe46c460f432393d2300c485890910a209e4572832318461d2c3ab4323980604cc42889e904ea2d1c13c8ae504da2e5448589092386022c1918bf72332058c4154323826621444f48c0304f22b9413a8b4704da2e5460d87470302305c1d3880f0f4a470c045862b06ea242c36683471b161d8405490a504c61c0c0fb81870292043c1914761983621443a389e9030209d45a3827915ca09b45ca8c17074e470c04188150ec2302404e80aea387300c2f9824f0906079c05490a4a3831b5c37f482b823620ac8cc8149017a))) (q (q (ReplayFast.packedGroup 6 0x2cc15785b500620dec05b837106e60dd45f68bf3171a0a1c0dd81a70ef21e0c00341bd81660abc12a80b706e20dcc1ba8bed17e606f45c6412d825a0c24269828a861304b467d84cd1be10a2e2628cf6825b095c0968cdb04ae352c157828b061103661b887810efe444c41380d91a7219d2184c375171a09a45a1428b84ae352c05982af0b6a00c41108d3a84af091468241fb816642ba0dec1fb037907f615882af1a0506f62da803106f6063c0dd81bd243904b60fe8cff1ad216d401882af025a088c0d4412d86f604b20fec1fd084233ea0fec22d0b6a00c41bd81bf055e06a4096c12d0ef106fe2108d6480db146424b806d1ab635ec6708cb1006216d415780b30ece1e048898d8d037e0364205812b1b02489c03b80331a8106fe67084cd1b0904b605b818f06e20dcc1ba8bed17e62e3414381fc80db146424b816502da01b46568145055204b40df423d88163332003c0b7031e0dc41ba8006837f093c11e4007837e06f43bb80070c0601a410f4255899a330a11ec37104072d041a28a66825b08f4666406d8a32125c3388ce5092e357c15480b706e20dd403686451a9d01b6059802d055202dc3938721244e491c6c98dab0c06163c2cf837f0b5e076c3b387790efe1e0c3c887a3025a1b9437d806d0d5a1b0c6b78191859e0c22096c0b7031e0dd43468db10c921ba43bb828b037e2e5a036c02d055232842d7823d0ece1de43bf877d0f161e443d7882300da353c91392471b26180c2cb861b080a18e46cc83e90bed01b605980b7062e181c0c88203051a0d740c9861b04ae0954036864b0c9a1d1409682d310411d9e92480b68ce30dc4338877519ba0aa45f983170ecd1dd62da803106e20b045f98343068a06a43c0911301b519c63388cdd099a358a338c6710ece13343ba840b1be91dd66ab92271b951d9e66d8765a44e33b42058cfe8ce30aa405b837106ea1912337c7bb1085191618b8253170d16ae9138d150816348a28ccd0d1a42108469144c38b1e167c3424497898616ac3388497194d13a61248090892f34d468e8d0d06e20dcc1ba829723a20a64058801b19ae1664322859f0b22195c10f8d271a0e13a428c8369092e34843738d228a331c9c39086f8892f13041108d230c0e125c1bd80b7031e209441887750c3619bc2e284170c721ab46888d1907ba17da24bc4c10fde125c28c840b21ea3452274c3710b3e0dd410f8d071a4e34746868cd7098202dc68582c504a60dd42748b8c8ce30dc41b9907f053248cc2c8867119a644446c7837703de35e2338c37106e60a5c14c85910b3e0dd400d821f0c8a02c43b2907f249616ac05b8cc119be19c48888cb3105a32aa338d24b20fe1d941b98371053216442cf8375052e006c10f8cc119be191405885ab1a6a1c9c39086fb0ce2353c6aa87671a9919c615f80b70c0e19c43748d7b105b094c26b802f057e0dcc1ba8b93170919c605b818f06e60dd45cb8bf1121a06fc17f858b105a19c266fc0b70e4e1c841ba8ca519b6444437d8ce1057233d2660d233249633040f88cde99830dc41b98297053216442cf83750036087c05892330eca41fc2d58d35016e1c9c3908cc11966353c88886fb1ada35ea67ac6e904a62e5a660c0b70e4e1c841ba8cf522221bec6608d831aaa35b612982c50dd22e5a67ac1ef195d330639387210df61d9c0f78d6c8ecf135c0178371058a1ba46ce8bf910620d149114765999a1d943b38d76900b090c682476786e20dcc14c859122220ddc6c6476583de48ca339c785038116ae33985b10b5636aa339c37106e6493c2d68cd91c09130e14184c30b6a16cc91844c3a49620143399251100a492c3398ca51a6a33040189253098519ce67a87670d5a19cc83f92451c0919ce018837106e6135c1639253034e1e043bf9113104e19cc322829f01621d9492147679a6a1d9c26084d720fe37ba3b3c0312456494c3b382c7034e1e04889923f0256036a91fc37106e6490c14b4767a4a600c491f876706e20dcc15d924ca4a7076c05b522b86e607d41894cf586e20dcc14c8d3519ea48ac83f8d03097e02dc1ba859f248e336c92984e703b6094c56289cb0be209fc5e652538b3e491c66d85910b32337c01880b703b6088c0d287810f8a0e441e381f50bf948ae17a922aa47f02c491f5251a0fe334a926ccd91af1130e16384c3034d20169258cb3100a3392261c4c3016a42ba85fc1dd0ecd36762618647217d20161418d351b3a49341108805249f0a0c918524d9a0a353c11188052461492e1b8837323a107f60df81fd0b1549260ed81a6a48f0dc41ba9228a48b10847005243801a006c0475241847e0692897c655226502de89780b6a47f02d41b883731a6a0a7c32b8deea25f0dcc1ba81ed225d48f64d5826d165148ee70284d11bf52a961368aa4a473167c34352378caa02fc26e9132a46b2b940d3523186e20dcc6d88cd91abd48a603a821ea44f0dc41ba92258c26020410f5223a226036290ec0070ef2069a8b2c59707f941fe1b8837319b105762b3809f02b93526506907f186a116450a4d458026023a6a0c249012934f602883c29a7742bc0d44d3982561b941b64d3586e20dcc0648661053d34c62dc8d2f87c634b601c83989a5716e483b4d299046186a682c37106ea085a5c9c2ff01ae459433941f984da2e4a05bc0b71a0a) (ReplayFast.packedGroup 6 0xc1c3638b7e96a31c74709858f0e4a2d442db85b90df6185c1378377167a3c2431a8425081638448428f0ca1971454486c90d0af12d4638e8e130e4a1ca478385b70df6185c89185eb04de2e0c59e82ff16a23d060e287649c2716dc392871d0df6432c7094f2f8d2a1ae2793cf411e5e103c7934f41881610847a0520b8df6480e13f89bea19707d411c90cb0472185c8914e138b76384a900c3e1239f01443254e138b72384a8dcc46316c9384e2c78e12a36f09fc13d898ea30f454c2bc517f82360ce2891cabb04fa26fa868d1230b6e43442dd83771e2543460fa87250e3a1bec891917f04ee43428bfc7250e3a1bec89190cb224609ec55d8353154d448e2dd8f209e33279c1818a489e2f2d1471ec66906063f0221ac43516ab0d4c1a08b549c7738f42058e3a9c33386479384131c293866212840b1c31384e78b84250816105c7098f1922463c6a8b5c40d1c7d2d4e5a2834116a5415681b9055081a39ca5a0c07501211866060829a886b2d241a38b408517163c392871d0c322adc37d8237047208a42de8f171dd2102c20b8d071e323c6c392843505160ff230ccab70c322c92891c4352109440602883c0a1a30d5c1a78c20a19743445c04237a19608e411b8e1ea197384c11d8f20812f10e486540418082025a868c35316891ba63748b80a18f045c06550bfa346448a0e6c5650399216e2d1885a876f1a841db47758e6a1dd2379c5390de51fc622f87f08feb118c3fa476d86961db20b7c0c502dd42be01492408ecf0dc43b3471f814a1c7a303c45d22d50726117860681f703ec0e4476581e61d923bbc6290eed421e1a6920aa0ef05fc8dc45778e9a43920c6c18d0aed41d63a390749aef00dc6bb4ff989ba48b27f7c56b210d3a561b4836f02360cf26f7c5c12221181e035860704010ede2d285a301fa00941db84fe9b63028c2244da18d52473a0eec5c70b921cc20c8c1dd054606426cec5b9243d36662dc90aa8eeb14443ba4d8f8d2a0b6a6c1c07500e2098a6c0c3a7102a10c26bcc4991ad935de0f980969adb04742984d6b82d205840a34d558b9e0f026a6c05502ed352e233846b08d2290a0e4c1c905e135066a08e9b05523a0a6a0c2c105563c0269dcd3b055e0b1c7d84d3b9d9e0ac474b4d399a720ac41578ebe9a733a541638fa69a6b07cc8a6416f82de05b4693c65f053933b62858cec9a433484210840b1ff134867f7840f1fd534762b085651905346614282ca9a2b3b2c7a382c720bd344631685a69a171c9484d4d0780ea087267fc71d0e4a1be267dc10f02d645fa67ac17f026133c613b827f137133b639f91fe99d32c242858b0a99cb19542574ce18cae1a1a66fc1e500cd33769178bec99b7151c54d400180020e4266bc3630df9334e05e80e8998316f483b40d7a162035a658c03300ea023a16fc04f05bd035e01680d6995f00c491a4cad80ea086a655c56d0ade0efa64ac29b0679147629b8c948a37147428d8820994f195c652c0bd05392e4e0f7885e825b16d4096437b8cae0dea1d5c0490b8a0eaa486d1530d7121160f287649063195c14e47c18a2e1ff43e0482d86ca1bfa412c6cf24064752411c1850e8e1b2c29c8353243646dc37847ef84a607023e2c38922011ebe16381a6877f01441df477b80b6461a3bbc47d08991dd62b0854b0cce21148a986b48ecf1d2c868476586160bc23b1c0b30c920acc06b876305191d1602481c08ce317ec2fe86290d8919362e682de8c97172c1e046458daa14b230dc59703a5170e30983fe8b170d94127425584aa0a321bfc11d0a690dee192829c85bf0b7c0ea435d80da0692184c0f509f50a2e03f8081067506fe3549200831f163c2c684330782004c1fe412d806206a204ac01b012903660ed81a480db1e1c3bd40078a32125c003806d01b2063c09682a9055e3382096c18f0b6a00c425881bf025a33820dfc18f0b6a00c425887670f02444c0df80b301ad06fe05b837106ea06fa0c7c5b5006233746ad82c10ece1e04889818f025e359212bc1f5021906fe3b2864519b504b605990af0ecd036603680070a32125c06c85b5006204b40df83090515063e25880da825b12c405b8cad194a32bc05982af217d036628c806d0b6a00c400384b1092e063c6568ca501660abc06c8cd3218e42c409640d98c920abc05985b500620364110864a81b3036405b418f8a3201b40038497031d07f63a083790cde1ad20c7c2570b6a00c41bd84b1016e063c0b9872b06ba07f41bf8cdd19b633fc681822d0c0e19240d487790f02162c3e285c30b8a0e44674841708160f1c6788ced00ee10cc1fd91e707790dfe1ae81fd061312c418485b500620dfc30d864b83f606a230dc257044635621bfc5b5006207ec11a81a883fb07f466e82c71ad50d761ae81bf837e33fc1578d68837f0a2c15781be86bb16d4018812d0f02444c14590c701660c260df8d68851733ec2108cfe825b0dc41b981a9034e08840ec83690cfe0c4a036c0070a32125c03640d983b60362036cd5f19ca0abc016806d0ece16bc6d5406d9abe339405982af005a12c485740078a3201b4003812d1b410a1e00d809084ab1e443bc412d9966125c6af8ce5055e0dd40968b8d04ae06f66a78253016d036601685b301b2069a096cce509923692003c06d0a32125c0968ca504aa125c65681bd1956)) (q (ReplayFast.packedGroup 6 0x495e237915ea4ab109c72440f989fe03e427c524980f2086a7c0c2351f0147a68f4924896af03b45ab52538d96044c927c6f10ee204c2926c66d02653e067c082231e914906334866715b52d5e1d0869716ad48763ce82daa3d3088c11a8f84a39f0d4c7864e2b8d2a432a113ce2b044d46de13489d0966309b45984b3784da2cda8d7c9c908aa27428afc9b308aa26e28aac695243143b623784591785410e84683a6863f2e841428bac85af1e6c3d282d704a60c7a81ecaa51fa226a6139826b13513f46552898f04d22642552c27904ea2a927afc0ff05e539f689191a09ca7121c69d4e33a2be0e9a709c4791c25388e8dc89ba9c2711844d94d3b9a763d2c73f82b31df9355639c854b0ae92d5e8d784308dd3154c1ac8f0c88e73c2437440f981f212b222ec473166e2d7431a845d16c511ce23984611c2618d45ab4d398a6614b409091329673154459c4d298e8e2ce68be907491eb1d0c2bc48299a7239f239ec351246118f678486e9074901b62ca806c88ef14541e9c45b24610ebe397872d0e520bcc197c32f02ed070647a8e391c62102c71940af86a23c3204bc5c5075d01b61458065012e0a2c057806d0c6a3c2431a81c1074b26ec1368b3880db025c057806d046a08cc2c685b91c9a0e942428e64874b440472a83c91e1501b6242806c874703fc178406d812e0a2c05781c10bd62dfc2db89bb16be2d9422f858f0b1a18dc12881d90b521ca40fa81ed22020e8c03690af0ef21e147af82ff1e822d32036c1d91ca638d47118745060601b21d1d0611fb63dbc81e82bd0e8a01b603681a2838309dc03286e90c6a1f6412881d90b521634915847722020f4c2dc81f50bd607b45a881c1215e1de43c283a31a5212148768f6487471ba431a8477090a109480641c18dd218d423b922b0fb2094431e83a507461cf40e087850ef2068c0d28303006238c239ec4851c4518f6374863508ee121472943d38b1a1ba431a910108ee48ac0ec85a90c3a16dc0fa85eb03da2d4439e863d10521f4c1e98d550f0a1de40d181a5060600a471c4d558dd218d423b922b0fb2094469484851edd0f4e7e890430d620f4a339c6730ef134a61d283a303811f6613f89b28ebf11d439f91b688ef11dc5ab8465136112561b186fe815f0a2c03280ae86bb34a43be40af815e3c2431a84850b26025c14580af092a3c241188235044601748aa86351e1649041ae449584ee02ba1aec0330e5e1cb48008f8100ea097424a87d8815f020c30e872906ba26ec5af826d03022ce431a8b65013a117c057875f0fbe10c41cf83a10ec22dca1aec28b012e1ca4374922b0c6a07d402e8d551e8212141ae5155806601cc8aa91e886bb1ba431a847704a207642d4910703da16e42f58b5105fe3f147af803106b946de0c185150af2423684680ae9ebf3d7c7e787458b8a1d1223bc47708ba26ca8a8c1870125441e13f89ac875b141c1d64327818a0c9a87dc17d06b2442a12ac64904a9428603a91e8a123114484f4f558eda10c255bc0cf22a11db61cf84fe826b154c83b90fb02690a2e07b91b7156d08ee39c876c812f025c145924d0b763c2431a85ed239e3c2c927823b0792121470d423b8476441a145c28b012e493401985930e5e1cb478481ed21a2428490e8f5495df0bfc5774f0984ee3c2279dc05703a9383e0828176844f383c113423b8476424273ecf3b1cfa0acc77d4f0b84ee3c2a928ce6305e53d0e9288f309c3f3cc470f840d1e85494611d8e14a49f385c11d8f38a49b025c07bc27701ed3d560bb80a10121386e7a4823b1c353c9e7938f431e6210247aa524b80b6074a924cf5104523bc2923d1770125089e77982271c3d448e05091229c1f08ec1148e0ea48b289422a8a429ddf3d241148eeea48309d42298a24a47f0de433786b8a45f1a543ba50d182d648bc12f4327864e0a72785c275142d3c2613a826913a503de13a82731345025e14585bb012e03dc55b806516be2adc19f858d0e5217ac5bf87410b7207b402e876513762d34136818105fe1a5459c83791e1218d43db83c110763c2c1e586b881ef025c14580f721a148d639a86690d6903de19f831116fe01943a082f50c3a1ca45af810500ba26ec136818116720de431a87b916ca35543f2809d08be13fc07b8430a1a3025c55b4f1385c605da07bc3a116e5025e2dd828b1e26164439491b70bd607b404b90d10dd248d460d82f105da0c9407b829ca46b0c0c17b8b4ea127424c0e0523384fe26da79ac3cb1e6948c60c28ee4a18701cc8614f1383ea46da04bc5ed0b723c4c784863b1e1e48ac04b8f0b07963c42915c27f13610b76557922b1559054641b88430f361eec16e815106f148be195807d234148b6195821ca4570e8455952238f760de290fc185219548760b89089224701d412f50a182c60504850825e89e70e842794ab7956e09e44dd50eb830a145477250d1826609bc17f8b291e822cfa78cc27f13553c5e13f89b49e1b3b4487590749dcb1d1c8cd90749c2709bc5974e118c6a121a5a8c27f13791ba6137827f13510a2e8688e130dd208e42dd8f0704ee09d414585eb1e310a2e11c82291dd2163c11b80750436096c77281df05151ba638e90d11c261c942dd8b511c220ddc2db86fb0dd23c52708c71d0e4a16dc37d8b811c222adc2f58f1716fd3846783871d0e52) (ReplayFast.packedGroup 6 0x138c27586550d0d2cd61c4838309c12cce93584e6966305ac19e48e391c623848ac46b78cca1ada4ffc26904ea27524f9d1ff0d2a27c24f7c39f23511dc6365854702261dc2439c87110e627bc4f9848d0b4d26ce00980a5234126be13a8a4291ab08d41198e08919b08cc72a48c784523ba2433cc55188d210614289fe874b06640cb819b23c101b603683a50be22d4a40acf4503b63db23fbc63f213d1e7e22d83a1102a15e2176c5c70bf501b61768b3700da13c60c581e58e3a4392036c79f00da1ca41d286250c4e2d4c46384f1119218a41768729154a2cbc46687f706161d94433919f247a195c1818fe7246207941618f10902b20548d447f785da21043fb48cd88ea496a464c6270c521ca435d80f524da13fc8ac80170781231e0328b529083219c18688d48fef26dc1368b34813f027c22d8b5689e31fdc28a84f10d7623323fbcb5d1192231c28585a70d762d6a3cfc2ed166e1e7c0c582ed074a16043fb89af0a262cba3fbc2ed0f3e062c1d28581165e26bc314923d0cd621044d983030fed26ce17683a50c522d4c3cf818b0b022cbc4d7923d0cd621044d9806d0e52467c6968601071a40c24d9c2f506161fda420c18b0b02189c31492668fef1d0446a86950d6a21043fb89b3166209b43038b34936726cc30389b688e705f41a88378874b11cc17683a48f3f0bb459b82ed16661e7c2888aa491a7129488d479f85da2a94176923d06062d4c3cf8b330cd62d3446981850e7e18a417688d50d2a1ad442088171fa215e246acb2b04da26b2469c79f0c4e1894036872901e60c2c17788d3030a18a4392871d10ce195c7e88ee5067e1bea469c68911a60a4446a4b5385da40f2599c2ed135d1e7e239806d16fe2de45b68b3314f22dfc5b685110e4a1c745a28303169a1e7c5c04b4d8a96473a599c5110a9a2d14057c303015d23162cc859f0c6d219e313862505da01b443388c504da230a462c6270c4a0bb4036886722b209b446249af966609b44da477182621dc4893479f96da1524786833f16a61bec08d879e91eb12947f7420384060d441a08a6a91af41d434992190f6523561b48b551f81234e46a88d70b4d233e24d84fc903f156492747e38e6a05fc3f147e78e4a1c7433d86f88fc70d6c2a9866924b215d23d5c5c70bf10d36843834d02221eaa38bc5c70bed11ce31c82ed08e518ce1d88f808a3f18c4688430d830a18ca176c6350c560bb403688d111a64484934871d0e52147c7a08b4d0d762dcc1868b7f0e2e45045bc4717937606047118632861b1c74394830c8c671d1c17f850b0af21174409451f8c6a18ac1768b651376027493486330c3a1ca45b688cf0a3e3d042fa8b4d16be497422f8b730a0a2d5a28fc6350c560bb45b2809d00da2344469912124d21c9438e861d0e522dfc7a0818b169a427c17f81810e821a54228871716e6141c076851e8e2f062c84f84510ace446c3b084a50caa0e7c5bb84310fce1f8c3dd871706f21b2c19f86fb17011f8639a86670d691dce22f8b568a3f1a4c2b387250c3a11743f08773103e10bc087851f07d614cc5bb48cf8c560bb45b6863516ca26ec04e806d11a2234c89092690e3a18743948b791c46233c7a083110bea2d343638b5f0caa143c5ab911b16e5233e31589bb16f2060c31a8e2316da2d9404e88d111a6448430e872916fe1cfc28885791026203c3ef8431073e3d043b08b4d16e60bfc22e47d99ff645ac7f8473d9daa12d475d448d893e35b2176c2ed0e3a062c84f86350c561234242460781da13ca246c06524d1117641d848d0cca47fa176c2ed19e10ef617b873c85db441c934862f0c6601b438e872924de0bb428785151e2e2d44186c3110cf21b1a176c06d0c6618bc93786350c56441c1e3848904a21174934871d0e5209fc0c288f51026203c3f987a50fbe482c17688cf0622446c32a86c685db1f641e381c5061a48ac1768c1b077a26dc1418657052207dc1d08607207e26bc78c8fcf02b20ae418e522b838a0c341d1520ba20e01b4319862b078e17da883ccf124d2441c2fa922aa20f482c934862f0c6618d4036872916a21f649378f41220e49cc2859232a4e71a54230874304fe061417f89b711ea204c41d848d0cca1ad2905d20b0c5e18cc036872916a249bc28886bb1e2d49c693685a6a41749a4317863300da1ca45a8926f1e821aec88d91071e2e195434a82ff030a18d43ec84610e4a1c749188775067e482a937c27f10cd49b61c4838509f149ae0cd83890cc2169a467c9b3135a46944db48cd919a233c2d352698c560a2a933c72924b9499617f8f2e891b1a5c07687250e521fcc3ce848ca4c70c0c553525f85663c0292bc4f116f614245ba44f18a2a14345b8448d89e2471424682830cc51c1e2858579102620ec79746bb8936446a35bc6bb0e0e1ada433c86710ca169a7c0c49b09f13bbe1cf8d809677062c2c04b37937a09b459d4b2f965e09b44d84aa5966e26e24d4cf811ddd20e6180921a80db01b4315883903b22a944d4517d81ea1db27e8c57124ad2ce62a7835322fa442a41cc06d0c56179c7e8479784ea271a3cac18506a22ce2382c2850d2a0b24382879502ae497a382c2c90f2a1e5c3d2883906421c14359526190761aca92fc79b1b1d497607a910109fd496e4d9845b136149664098811107620bc35a870d224d)))) (q (q (ReplayFast.packedGroup 6 0x2f2a937c26f139d2e8e141810f067127de5d189f6a4d72744511923d235149a61368181026624345d28bb1242e2f524bfc351068225fa92dc88704da23ba927c28518592f86444826d11e12e461368b90974309b45d04a4597c22912634c45918d148ce334873503020c0c90d866f23fd488e1608ecea43f09fc90f4be784da2f9a90fc26d179947ae517826f1395311e0c1826d1dca311c53f86e9172d466e0c285789f9f06148cd81851dca3f3c4f5834713b51e564c2879513c50ede07a83b693e71cfc392861d030a15e4409883b2196451c33289f30d69432e39f81850af2206c3dd880f1f9e493a846c1851c553f461a98ee49f9f3b9490d8a0b8682282a715c98d1dc92e8e13f8ba297d315c452691f3030a1d1c59c4891a4de2242506c7470f2924361368be891cf1cfc349850b12191fde2858511179646b45e643bd80ca0ef23cfc26f12f51dce1d88da08b8f03242564439826627944ee89c113be278c39f879e877b1ca41de81ed0ec90ef638e83bd1192062c84f863f0872488a1dec71d077a062c3fb88e703ea171c5f285f703f20c0c86b43bd91ce07d42e38a0d0bce0ef43b988df84da0c0c17f8b848ee71adc0994573a11a15ca35bc26d05ee2e921dec629077a1c9438e818104da1dcc35b833f0dfd1dce0c0826d0e821dcc46f8a8706a648c45ee8ba08ee72e445c28b891716118c71543bd8c521dcc1de4a0d97ca07e41818a0c91cf1c74473818b0fee41e40fa8fce91cf41e40fa88e70bce18fc7e85079a0f20c0c17f89d8a0f347ac0994fd18c52189485590851a923f4c7ed840b1f89239e5f2925906062f944fb86951fa1237e13690ec8feb09b447388df0fea23c2543cba717c62efc3fac69505fe1fd24fdca1b148e27ec514845b0d2a0bfc5434fd197ca1d045ef8bb9030a352c8654d8186b22f7634a82ff1fa1025e0248096941b48fc86b85f693ef496c4fb48f98e72360247ac6690cd628ca3fac18314191dce314826d21da18740998be124d21dcc47c8bc50e8e1fd4918915907da0d4c5ee88f517d12a1e3a0921e941b1cfc23a90ca8d6f3f4435b869517410ef6136813317c2283454383bd1749260e93989830d6e27944fa9079130d26364c6835306b225f24c6c98d06a227aa4c1d23324d649d44c0898708ee260a93ac17d0dd23f4434a89f4a4d728a493a8a46a46748cc93592750dd20d4c4be5275943627ec4c689eb08b60ef2939c133131627e45228a0d077949be13688f8a4d7260c1ac8a288ee747345d28bbd178a1dcc5ea4f2f8e82325c3378f2ea4d309b447b5267910e22248ac48e784da239a92ec26f11152e8e1368ba2a4b709bc4e15259a4b227020fcc27f03f1496613789e6a49f27644f189eb13b61a542b29218887310e491f522b93ae09bc525463788f615ea21ccbe50c6e10e45ddc27f177510e638e87290a1a2f2c0c587610872427a911cbe50e3a1ca431b8bdf0a1a062c84f84390ec2286283cc17d0d2a48aa711c3591fa12f7e83c8a1697a72f2c50cca1913992ee65e98bb8979709b45e54bd384fe2f7a5e5c27f17a52ee69118a42943309bc51c48c9a47e179c50c924f1c4623241368bb89193388c289850d04da2f444648bca9c4709b428885151c4623245d9524f96e62854289850d145a232451b4b738a1614542888a111192283a50cd23f14322f845b9826d17792f861368be096e7143c284826d16e528663948a19111e2914448850922b2143c51d86bb146148fe5f2923f04fe2f7c28a8bba97bf09b45ef523fa47e290c28a8a16a47f488c28a907984de271a5f2d23f20f209b45f2523fa0f22922797c6b91e5e1a4c4f8523d944628541d08a36a46748cc1368c47172148ce4f28351130d48ae1a88fd0a44709bc4e846338e5218cc28f5045a03a41642059044a41702fc27050f59cc6329c271401d801e00740474e3d8e5238f417790f522b147865dc826d142935160048d44a39f490c14e4bbb84da2eea8d0c7250e3a20b28b5c7250e3a1bfa550c07d1ed9147628e8aa0992f1d041bc43b78e5249b427e915909520eda550caa1192d1476550851ca20f185c83950f580460a7281fd0f321e93ba62e783c48de7185c379428f851e3ba47b64fe78cae0a6a7e8c741247d3f3e86b87169f073e0c1298f709edb183410f4c398a76153461c4f17801606ac8ca4ee980360a7276acec11d9a102c7594e3d81f6216a645d26d19152a4e1a0835106a62a4a599c657166538260cc8195049534467048d111c7a142c4934e099c1225b271ec5151a21388e28a850b176938264ac8509126134464a9850d125918de39787250e5a1c740ee87170b1e18da35bd0750f6e33fc41d86b699e31a0c67f4c5586a638f25c3c345170d2a061a8834115012a461a883411521311e1a8835315112f3e30583fc8f3f06143cf4b778aa602ba0a9c06d02a62ddc31580f696ef054c81e4b6580e601c40bb4b5788de11544cc47f99342116c4cc460780aa0f021e9cb1f0a122c520a9c06507a601b413b827514921ca47848f4113ee18d4785869505fe1d04512861d13ce2d941a78a390a1a114c5ab860702a6488c3fc4b658e521d843cbc5cf22010f4e278862b0c5201b44ff826916ca01943cb851504ea27044e4834f06060f4a5b9cbd511922f3a5b2c27513a12d4e28a87e28ee305f40678770969b) (q (ReplayFast.packedGroup 6 0x5e483c8153015e0ef4382862905ae49f4704818502ba15843a086290c4e1894392861d0e523f3c28884ff073e0edc19f836b20ea061c3db87b90f661eb43cc88170fca092c1d381ab033a06b429c866922aa21cc16491a910810ede394926d0a22189c3128e090c3a48d412685a70f5a1aec0c38a331402153c4c686ae85af01540bc9079015e18a430e87f710ae214c1a98a0a82f341e4522890d13aa04cc1a98a0913f241d436682850f661e945f382d680ab02bc313862502a60ef470487290fea01541858765233e0a440bc8325143105e691a85a719c2225462a886e80ab015483c87f50e0a02bc31483bd02a605e452389d124fa27943148a230e821874394927721be0edc1af898708e61ee43f2876d23510ede1a987250e5248d419c92670236049c35d8987147e1dc4516417980aa41e43fa8705015e18a40bc833f24fa41d43dc87e5102e06143a086290c3a1ca41d384ff073e153c0d5c9d7235228a20bcc153077a382405787050fea41e402a818502ba18a43138625246a093c12681ab04160edc93e81851fa205e21dbc3b716e505e63928729112a169c35d8a3324ee144486f917f2119057639489eb13b221bc91789e10d76179c8ac4055a0f21fd4057862902a618743a08439105a01541af898708e61ee442b87e500ca49aa02ac82d146e27d4076861d015e18a438287f50872291c1a9866913a2288c83c83bd02a61c943969235049e09340ce820b02ba05e40be898723e2046c0a280ab0672015403280e50c0248f47fa415d86a6486c3db87b90f3205745d182c8905b187405786290fea10e483c8153077a061442b882d067e0d7c64b92310f72142c40b8a3d20ee261242bc0af0c5249f2416c1850e8220b459c8a3c905b0614285886b1c5623d40c3811b237510e64f289e30a16019421c47f5815e18a40a983bd1c121ca44488be905ea41e48cf829101f61f8e4ef885722b11c160a983bd1c1202bc31286270c5203d407987e30e0a49a42f387f522ce0cfc416486b8e7e142c8c38cec905b17cc464826d03022a1c9198bdd173d1fd693c87f50b4d0c361368ba7061a2f5a3facb910f2b09b45c78b8b170a118c18647058fc603cc07a80af0c3a41e43fa882d033a1fdc3ca833f0e09214e3a088531446291c4fa8a050ace1e82429c7410ac2432c2858a3d140627c43d0c6cd0f411c1631485f311923cbc4fd81850cd227d43828a048f2b05840b483bd0f2a04040a2479581ea03cc3f187f520f202bc314927d0c3a1fdc31487951446261c52389f510a628123cac74113e6142c3ca47f793d6276c1a387f6905b03d407987e30fea41e40778297015e0ef40a9861d049e0cfc3fb81050be604044648ea91e220abc7c547f793ca27ac4f189db0ac21cfc46b47f5948a24340998a09147627e40c292168fc7054c05783bd0fc607cc0798e090496082c2f9806121121fd444847e381e641e40a98725077a1f8c1af833f015e18a42f988c913051f8e12781ab01e603bc0b48e09049a0ce4105829b0b4642223cfc9e513c60c344ec43498e3a45da057c71d228202ba0e5c6690e82045693087b6815f1c745f281530e4a02bc3f1879f105a054c1de8be5015e1f8c3cf8bb903f221ac704872904da09fc1818a91175e2a1483a81110f6e1ecc55b879d0f4a2f343fb89f706161d948cf81cb0506398c08a831d17b607dc1a48857835a092a3fbc285238a363c8ea8bcb01d6479c5ed479f977207e439482d90fee1e7a3d6c72f0e5a183410f8aa100f205da3d0c69505f60a1442b87a10f5a439e6c78be782ae0c823fbc66903061c94394826d04fe0d4c1818823175e2f6c36687f71cba49cc5e647e390d6054c1de8e0917ce49ec3f14be78e4a1cb4394818702360d7c8f781450672082c07180dd236a422487391f093bf0a447048325051e06ac127479f8f3e2ee23f1c72917ca2ee4057879f83f20b64334826d04fe0c0c4118a850fc61fdc5ed42d984fe2f9a057c71d1772054c3929179015e48ac4168153077a2f9492c89df05b21e7a50cc1e704950d2639287e70a5a182c2d342d98692044455b91eb0e7e1ca418184730f6e1ecc3ce87a505b227dc18580f3233e0a0c18e81f7108a092a16cc695050a475416c82db238a0c740758a1904a6479c4e740afa4b22ee45f283bd0e5202bc0c389df0d9a49641a586690e7e158430e87290606061490d8e5d0f6e1ecc8f5883b243233b434a8a1913ee1aec185919f23ae0a728bcd25910d6054c1de8e090e5e1c943968729131248ac057818702360d7c8f781450672082c07180dd211246d40bb90e780a6029c3b288c5053502be3cf8be51772154c3348303104602bc2858511143247ac07a91e724de29024c4c71d02a61c941b086fe8f3f1e7c4c45017830645e2357c6cd0e7615840c283a7101e204440d9219105e1eec37886af20e9397633385110a96439a4efd083140d206672e90171032109c211901888b7277c22d89dc97d329145f48132a4fb17cc6a45179810e15448bc527b86c245aa5c3c26d170e48c24c5ca4513162834099527984da236a429c56710a548d60d6824e8cdf19bc91a51558e6a27148aa89c2978b289c1368bc4921b243452648538d9a1cd434a87a7850a214c3d39086a4ef1ca427e52758092070a5f1c26d17c52e9e1368ba6a4e709b49198bdb1af2) (ReplayFast.packedGroup 6 0x3c4c8524a879dbe3aec2048ec4950b004c05081d521492a06333924c94ff091404946598cba19643984a478d421cc432e85009467203410e4a198142098a325c0a10439181e32585cb0c0e016c8524a0b8c5628266c18b94940b17340ea4a038ca619443984a018dae0cf24fdc74f21b11a6e34d86990b4d21ce354887293f30c3c42649f58d3a27ce1d890b502e211324f8c69f1e8127be2ef85e90365278e3a486f893bf0f7c88a49db81061c9c00381430dfd276626c839c93231a7427f426f84de2b3413689a2931b487c8f5498b8ba61cc24c4cbbb17bd07e60fc925884df09fc1378990930f1d44872498381c603741ba916302ee04648da497fa34600948b1804f04c925f64d2827f164524360cb826691fb003c00b806691eb13ac67284e28a7f14fc247906891d700b40d380d1a1620342471cf191689234e469827f04ea2db246fcf0b136209fc5af48d7949209d45bf48d3945e09dc4da48cf8a0a252a279c6930a1a13ca464c06700960144226479d80860e5a16dc7b70f661e743d28be705b522462ed85e5036521ce07f8da121661aec92848578e4a1c6432148538bc617640d9484181e60bca416c5dd0bce06ca412c18b0fef1d4484f40db8072019a06ac0db000603523fac159085d1d961c287648fc7135c27847a18d42233a3cfc6a11f011e5631191a88ee316bc857448d8db212323b6c6d523150e8e35483a28d77175c925467186c644d20b3c16502cd146e2b1851a861b15bc338428f8d760c346288503188906b60d6828e8ecb173c2d344079c8a101c20b841f080a390a396c72d0eaf1d5c20b841f1c611d5e71a84251f891cb67ed8fcd083238e22bac73f0ae91c162028fc2861b1aec288830c8d7730ec61e850b186d1ade35b823f045e3baa35bce25045a3852357c60b07f1101e357840708324062357ce4d0802397a33ac8471d16133425a8ed68cc3173c21f910088bb013c22e45d18e4a1ca428081690a6106ae0d585d08c032ae417f8aa8835706ac778822f1c3917467c28e6f04563d422e3c4b9099241a2278c12d0b6a00c4572445d8ba2074a21ccf4908163cf21e9c6490ce902560068094877b191c33a43b78a1a144c4a0431f95f2115457f430d8a0e310216bcaef16450b26233846912d10a3e5818aff0a162bf20d6c3d30a1a145458941ab845a38a20bcc179205e40dc25b902882f305e425a84cb20d505e683884bf20c9057633085c682a3386c11a8e650466386a07dc1130a7633d2075d07721161d5a057c26d1711015627880af0c4a054c1de8e090e3a1c94394805501d60c2c079919f01f606ac78b81511c7a006c41886f882a3164c7048591035a0a3c12540eb815e18a40a983bd1c1206ac07581510bce05745f08b911742456417d86950c3a1ca413681810e822eb45e1831f0682159c1bc88250f6e2f643ce91c511a62f420aec153077a02bc0d580eb02a201540c185e704da237c0ae846f0c4e18947048729059203d408a817920ea48c43d985110f4a49b427e8b9d175247548ac84a5179105e619f817915010b26164850b0a2223ac1868bc685931cfc77285790682204c5d58b9908ba238a0aec8df04da060c3148e090e5249e45c5915908c61e5435d80f5171a14445c38ee514fe0cfc0bc415181d606ac0578629148a11bc5e291cd02a204ca0abc36521ed054630e872904da1adc5d88ba5050a0d0483a87b70f721e743f291c5086245f45ea40eb83560154057862902a60ef4704861d20f205741648be1144627444fa89e5140a159c3a08695050a0d044128a3f01d6179c8ac87e7145a19ac0a886b50a0e28dc252927682a31a543a0883702a21e6c3d282531b1e055c18e40eb8d2a1d0407580f50bce363c51b91590f361f9c41b8a2d0cd6141c35a42c982ba41e40d58055015e18a41de8153059249f40c2873f0c52189c3128e090c3a1ca41db85e705ae045421c837924621ee428887e509fe272c4f78a1c88730cfc4bf817982f2093216bc2d700ca2dca1dbc0f50bce0b5c2858511110228ac186c7e722b10b5e0c282d6859318a493e89db030a189c3128e090e520b2418685e7022a27842888ee5067e0d14126817912f90c360c289e30a160b5e4f9833f1dc90b2643780f50bce1e7c8ac41e790361eec23941ab931201520aed07902a6015405791a10c5247cc4c5405582a60ef4382805503e606aa08ac6bb24e1015602a80af077a054c39481150616467c07d815d0712224493c90b317c209b447e88eb0a1648ca0aec2911c121f8a08ac05502ba079c3a08be317222e8434a82fb0cd2060408a921a83cf057402a8705015e0ef40a981e704da237c23781830e7e18a416b8b3903061cfc30e8729171602741648a7f09fe154c77742d7972e0b245068a888593061c1af912a83cf0154237805502ba237c0a983bd1c1202bc0f381830e7e2ce446f826d0c5249e45c787950a164564623835f2469079e237826d11be0c345eb88fd22b2142c91a833f2461057602a8705015e18a4522846f121a2f148e6813302ba187439486b706a641d43dc87e51ea905760998055121a2914237826d0d6e0d4c5ea92310a1201945de40558e5205743b28153077a1c1402a81e70357093c125836b02f3061c3d6415d80aa05e405786290c3a1d040ae8a23148e27d44f28a050ace0d4c3d0415d80aa))) (q (q (ReplayFast.packedGroup 6 0x1c7438d89f287e711445d281d707b61c6c93683f301fa1d4c3a885f687e716642ce83b9174d0f6e07e856507b60fcc3a88753190e11c451d43f388a215ec07e43db81fa11442bd8b8d07e603f42b287530e9a0f6a1f9c45101fa159c2b283f30af61d4c6308471143d0fce1f980fd03ae2e94228844b076a2cd42bd91f50afa46c43a9815f02c60fc4879844d0aca127c2358471188625548c9449f8aca28f451c89850c2e156c6fe444b81fa11442b2857b0ea62f2a1f9c0fd08a21c742bd43db8d5a199c5e18471191103f65c684fb07b613ec07e844b0aca158424f83f30762138463843f3893e03f40eb85650ac2114431b8c71094a0fcc6d844a588a2112c07e84fb0ac2159431b84e7094a1ddc5e444a58aca15844a88953014e037a24fc4fb01fa075c5d2855f0aca158422883890a6a12944a88c710942127c28f8447089a0fcc294816302ea305c275453587c2112a252c4a5093225145d344fb87ce112a090c12100490fde2b285610ace458462f43db87b6132c30443db973e368a07ec5670ac224f449d856518be112c0eb8ba507b60fdc24c84e7006a0f8407e43f7a402159c2b08c590aca317c07a8b8d0aca15842b38c5f132231ac3358c0687b7159c2b0893d1276159462f83db00720e7407ec4990f3e47e427d87230d4a05a407e85a707ee14d2225cba50ace15842258c3512561c5e69687169257172c880844b83ae2e945c6855f0ac2114449c8389178a1264252844b125630ec28f8ba709ea0ee436c85a707e2426c0ba8731142a2f045e6c471189d2f062af8561101a1d3c629866718a12e9e28f8447089a0fc40b88af90b4d112e49c81d7178a12645d2844b072a1c5e38b8da3079236fa38bc3cd079e3642225c93903ae2f14252849907122e945c685610772112c1f883950b4e25141c684a78c12368a225cbc51272075c24c8ba5072a11442258bc507760ee449c84f503ae129c1c48ba50ac22e9c1e787172136028c5dc8ca10abe15845e04ba788a2112c5e283bb077224e427a81d7094e0e245d2855f0ac2328c38b909b01462e9c5e0c8fd0bfa496c030802491fb1d3c2f8873111fa1b625d3c56117711c5e38e862905da1c5c0fa86c69483172c69e493992722f12510c16902e2342c29a493983ae114431b89390e521c9421f91d909f924e607a84510c6e0ee41c281d7174a158427e87230d420ecc84d83f10b4e24ac2288637174a13f40eb83f1070a15845e68bb0876705ac220853483af159c2b185650ac211440eb83b318f6318c31b8ba70cdb2f9c624463789f613e40b8872908990ece1d9849b8c6e158c2b2849b146a11ac61f43b383ae446c228871b0af5075e1d981d71482126c31bc5650ac61d4c63e84711469126e2b285630ace18dc62e43b388a2075c5208b8d0ace158c5ec83b10766315c24d8c670cda301224dc45103ae0ed63a6857a8767159c5208451174a075c1d98bd90762158c1da8a2102c6126c49c84f5071211c4632875322b209b40b3913117810ed62b383b10ac616041da4bd98ace158c0c58581213e1c6c38e84ff02e211341daca2104fe31921d9c3b5213e1c748b085990b2e159c2b1856518ba12bc1d9801b07fe111a1dac5670ac615940b08163076a31741d98631089929060eb856314821d4c4fa4a4183ae2f642288ba50ac6427c4fa816517d22904314909b089a11ac2af86590712158c2b28883146a13d41dc90f10e612fa62b385631866284c314909b0b8609b44f48bb69483159c2b1846b144127d652089f518952906235846914812f662288163213e18ce3a985630c6611a44fac471142518ce2b18c4b08d629020ebc5610ac6075c62483938ac2158c5f341d78ac2158c4ae856718c6159463d8389174a11445d38da123da30a45ec89f518ee12743198447089a05c403d80a715f228fc01281d708e20e4c64685f3163206ec69984171a8d27d62b0856308a22e344fa8c8d08e228fa4fac5670ac61584631856518f618a44fa8c8f0cd630525f3c46b147d2f8e0b8850097c315942b08471146d2f7e22384490e4a307a5eec52d0a5e1c948cc4bdb824e469a5ebc92b179b11ac4434bcb945611c463946d98db21b742d343bd8b6612f437582c307792f2651b847119012f1e021839a978b15942b08c4108d628da5e1ca3d0cce28ea5dec46919192eee394843f0a010b26164892a9763172435085a6975b1d2c3214bab8836107c1ce803f19912ea601e90968c13131c6d343ef883a333a037c5670ac601bc30483ee974f159c2b185650ac231ec1d88c62974b16e45d04ba38442024a5d0cba11b4e106c6d64ba1882a105c6fe4b9f89a237ca323c5630aca191c248479380661e4a5cec07700491fee2b285610972145c05a87e90ff517062e08398973301c403b909a972300e41f381f500cd02d62b18565016a124a05fc0bf00492e3e34e911a971b380c20d8e0681b316d406c4b8b808a42625c4c75122812e1e3a183a696ff06146944b73806e013c66f4b6d8cee19f428f4b2386e61a7c39845c38102170a02dc05b16452d160c5857c9673178c2ec85a6850f00341434ae595ca0b1c1588e929647175c1e04af98d4a13fa577c32d23bd2b9673d82b31df1192e31590a50c960982566c5970b1e17f2550c65f05312a46548894d12ea19ac4874a919502252c33489009513) (ReplayFast.packedGroup 6 0x15840678d4b09f5033e007871b02b6045406780fd235a1d3c3a5868482b715942b0814f001e2f84640874b001e053c2b28561174a033c5f08c810e9e1a1c07e414f822a003c38c80fd08a2053c2be815f03ae14c20a7c00f0e9a1d440a7411588a22d1408a415583da17fa08ac15505ea158c2b2856118f604541bf8c292176057485941158ac2158c228800f02b605541688ba512ba257c2b28c7b05ea1ab438e871b01fa03d43b0911b07720eec7fc849d022a0434566816300c2426c1fa802486ff056c17f815485a3158c2b08565089631ea0aac00f0ac615942b0845105a231ec0aa844b189105560ad839505a2003c2b181550ac22ef43a5837f19210e5607e86650e2a1c2c359437f90861eec90d8c1485a3126c228800f089618ca0adc00f02b6158c2b2856118f61d4463f415b82b6003c390871d0e3203f42b1855f0ac242b4647415b801e158c22887510ea6324c22584691899033e06784511689033e2b082d10ac61144007871b0e3a03f432a856518f6056c06742d181fa1954007871d0e321c6c2b2856108a20b4490885311ada057c0b4837f072a13f42808c711536155c6f684b9096a33f41d8d0951b4d0e5600784510e3203f432a853102be15f21bfc4510afa03f433d85650ac21e846428a9b1822156c1ad836b1b110b4622383b3213503e638d911a819f2f8c226400f81f20b442b1856108a2003c06783b1072a3122067c4510ac60b442b0800f01f2033c63b80fd0c6e075e26c8ba082b70ec4336400f81f20b4406780fd0ac211440078bdd17be195424c84f5128a056c1ed909a82b703f431685b70ec9003e07c82d1019e03f42af8561001e05ac0ba84430882280c1ed87230a6212644a28526801f0fc407c82d101fa158422881d7001e1c94329844d07622f5c1c383ef01f9003e22880f903ae0e1c16880cf01fa157c2b0837f001e0ec422685d1093214a44a283f302b5003e2af80fd01f20dfc22881d707e20e1c00783ef87e6169a007c00f0b2a0e645d0437f8caa14c40b4816d1776280a07cc2d1019e03f42b185650ac2114463d895312a231c407c8c850cf61b54341851f233a0fc42d3837f0b9611321bfc5610aca0b444a98951019e31c407e80f9190a1a0c33d856318f6114436a851f233a0fc42d3855f02ea077207cc2d10aca15845e480cf05a215842b28c710ac631ec07e80f91536254c4a885b7091a04740ad86e50bb21a1a0adc6d90b4e0fc429940f98dca0b442b085650256056c07c836b0ab636220fdd213005a07ea07cc5610aca03f4168856318f61b94314812b01f216dc4a889532302438c1f8869b0d0d056e1ad8c1081f315942b08a9b190a158c63d855f0ca2280c60890e306b60dac64f40cf88a215ec07c80cf0d5a12c40a7c68901f903e607c84b10ac615842b28c7b0daa03f4228814f174216f48ba8bab07de37f20a7cd390caa2f72067c0f9096203f433287110ac6157c0ad81550e1615942b082d118f6254c4a88d1d06fe2a6c60880cf087e0cfc40f8c850daa2db433b867d0b3a34e491b83f11936053a2cec6d516da19dc33e90a31a7205b41f8814f829e1cc221fc2d10aca03e42b0837f153630440678d1d0ac631ec07e855f06a2327c67192370b3a041c21f459d8ac615842b28c7b184e3e346ae8285185a14d609386e1067110fe34f8f6701e6195c652812717b6438c221817686ff12c407c82d10ac215942af80fd0ac631ec4a989511a3a061c21f8ba50d1a194c2b0856505a203e468e80fd0962157c2b18c7b12a625440c3843f0a6a2e9434686571ece309c608837f07e2053c5f08c810c52280c871924f193914d607e8655088b16dc346443f823a1b545b6867d0eda3fbc1f89237029e05240a38731222245d44ed42d188a215ea07cc45101f2058c0b8843f05a2427c2b18561147e323c1c9846b18910e4e34e90b485a310fc07c8171096203f42b185610d5a11141c98c490b6e0b4485a4393887e0e4c222c0f902c6424221fc0f902c6114484f80f9087e0f6c2288445088e1a740ba855f01fa280c25880fd0a4e16543454527870e03f422883f3174d140607e8df3082a10746d18cc50b7a45d227dcbcd1429111639184f507650f6e0ba81710abe11443988445070a0ee422083b10ac22f5c1ed86d8888b14042938446887f03e40b88729088a13fa1f9c5bd17410b264d084711639075e31883b9089903e607e81d707e61ca407c8655223503e6394926d096203e421f82c907b6147a1f9c1d708a211341d8856308a242a44fa439588d242a464642c98ac61584228857b12b9075e258845103ae11341d88ba5072a0fcc16444a59406195425243f383ae11445d2841707e51296328817309f9127e0c5912c87e7426c22683b109620e542af8ca11b460fcc6cf84f50a4e1cc21f9c4b31b4d0b266d68df7098a37f20ebc0fd0b6e03f422882c90caa1ca4936862d0c62075c2d343db81fa16f427d8dd7080236b2164c7290c6e13f421f8a2083af1ca42588451001e0e740eb918d213e00740b084ff087e101a0ebc6290e5215847ff82c881fb03f4228857b08a2075c07e83db0e36127c1f987530ace129462d8471143912962b38b8d01fa1d443a683f30ea614d423884a48a6b31bc3338c6c89f7101420b8d94894b28a43338a26893f479c0b0857c87e711441ed83f30897)) (q (ReplayFast.packedGroup 6 0xc9431b83128b5727e402883e100ce00dc01c8033016e06f481e81db0b56092a4fcc05107c2019c01b80390066002c65589f913a609bc81e874f0f2e093c12589cb0e620dc451e49f993f22b3c13689a493f340f402883e100ce00dc0198a21144e28bc4fc824f067e0d844588a491497265c4bb89930a2a2dda524c1850e7e11bc2a783a710361eec136837906062af251fc26d158528f61258a39a44a20624fcc05107c228e4033499593f22652517ca2f134128e6566852a944f0f84137818b14512886137805107c2019c01b80350066061c127833f06ca22c40a3811d236628844d0899f0a72289a510ca21145f09b45654a298b9644b48804a279442265c4c9851506063c32510c26d15862af423a8a1f8a2a0c0c91849f984da2b02458c8b1134d27d61af916893e7174c3548d3c93cf42dc0a3423b94aa08ec57949e1a03a416c26b8ec893b710942068dd493a7174c34e8d3c93971844196821e937b153c2a48b108f2f18a43cb444395ca110a458c26d15a1218e431826d116126ee4c9826d15791f1e2da87c6878b471c1d18ee9078a09942e98c08935726ac13c8aa692fb2b6c13c89e0903f25f440f89e6930b3b7474182b11d3525f613d827f1325257613c8a4a865f269413989bc85cf0b9c19746638e32198a4a8c9bb23722de2495d1c7179e24aa4a2c58f247124e62058fd2925702ec130490d8ea2463246bcf2d1e9a130474146798576133433c484380660dac12748378cee19f42d347c780621f1c1c848339e1e08d47ed470b9fb21c2c7e4481f84f22b8a401c80312f920160c389830219200e13d827914911e860b1810c8f3f235c13b8b508f3728bc13c8b0c8f1b101c3c3d1c701751db6288850316291d961b5824c8e7b3af42638eb88e2f09ac13c89ca8c63167c318471584f609ac13c89d28e231164583470b882e3f92379d0ed235d0a36324828c8dc3100420590588d6f18ac02a4681849e01d412446798b6a32ba339c69d09f919b60798f3a8ca30cfc11882368c6f1aa47af463387ca019a221c4431e6518c6104884a8c5b05dc08582ee8c370ffc2e0861a8c1310cc02d45d18bc61a6a2e0c5c313d20fea2cecd9d084a109c7ce459b8b3216442fb43c1806a019a0c7c18f08660e64004800b22ca0f022cac4330781162615882c3058e3a422c2c585055e0b047c945859d5e0aa474f41c5838a09922b4c69f13f103f62c780fc8a57002c019803723290ef613d824184fe269a0e4c409081e40ba0ddd1170d0d04be6f88df5025e330c29581bd0f96106c6ee412f9bea04bc68f80b706e20dd40ed87710ef21e2c2b481bb1aad04be6fa812f1b0a14ac0de80b71bde2e2c0da8241198607646ab825303921e343c387451b7a107c02283d71bb904be097833f07031c9c39086fe837748942098dca825f06ec67b833f06e205940b68df1029204bc18bca93070106ee1b8837323a2358c1de8df9055a06ec68f833f0e4e1c840b2816d1be21bf43758bf9062e0d146ab8a8f100a052a1dec52b212a06f20ddc52b037a42541b8837323a2358c154852b037a0cfc393872102ca37e40dd8deb09b643946f886fd0dd6303c2a48c1c837737e41b8837323a2358c15480b70e4e1c841ba8df10b660cfc37583bd0dfa2fc45cb883317f206ec3c18343034514ae2958df48ad3094c0e4455f86e20daa295c4211be1149e2cc85910bf914062b691bc853f197c14f431d82220c7227dc5bd073902fe01a80be89eb11b4379449d8a6e0fb41d388030a49126e2379016869716342cc868c82b70d2c0ad4419883239cc72784171ccd123620e841b1c9910662468419084a4182246d037083e408a225c5e10bd6169a1cac4170729110e0ce8ae51f420abc75e443f9f923f7c2608ea887ef166c2c985f887eb16341e143f38b2e163c2fb43f1833224321ddcda10d760e8a1dcc3750ea618ac39842298d6e3df4798822b1c9906f61dd83b9037a0dc41ba822907e207d41f98ac087e334341dc83f1092e357c0de80b706e60dd46b782cf05462e121f9c3b907e2125c6af81bd06e60dd455f8285157908a61dd83f1092e357c65983b9037a353c114837106ea091c0f98d7b062e2b021f8c3b90452020c1f7cd3504950f6e2199200877702dc0ed8d351a190ee66d5837506e248946c9840f1b4908a66d58371045244a46828d93082632ca114cdab1a9e06f411483b91af60dcc1ba8b2b06e22cb41dd8d5f050a2ca21ddc72706e21c8483f86f906d10ee61ba8371165a1c9c390833f068e0c5c59e8d5f20fe1bea1cac38b106a106420a8e7086670ccc76d902f09824192199c73d099a12e4814416f81e60dcc39882f3066605ba022c0450b810dfe1ca85690ade0dfc1d9c3e909050dfe2b7837f0ad60ecc87e8dd2876710046f1437f86fe0e566ce8da886ff332c2128dfe85a311b45c3406b80d60b442c2858305f7424c10042d1834a075c3bc85890f1608020ebc6730349057629584e282b70bec14286950d9a1cd4334815b106e1aca0adc79b0f4a439a092c6bb0152016a08ac6810cf2169a007c451168a003c900811482430494090414f80662e7208acba50ace158400781150e2e30d208ac561001e159c5d2856518be11441fb80f50ec201944c8871b0e52190c2fc40fd8b3e1a32067c11d030e051a007cba5001e056c228844b029e) (ReplayFast.packedGroup 6 0x41b204dc1e307060e2404d85370a920cd44a1409b83c6026c444888510a2150c44a409b8136078c05681a70a7a45dc367871b0ea22cd4936894b129a48cc4a0453d92de150c4af40ad8022007c04881e307060e24428836512be14f4056833581ca138a04dc1e301062414437809b0a8614dc4878851120d026e04d85a30b260e0c816857309e2241c258833510a21a322b9c46f030615ca04dc09d013623fc1b688da8ecf007c008808f0dd30e0c1c3806a862f0c5c517406ba3f601ac80a84131c911b3e2d18593241a1a1a04dc09b10dd19461c38f3f07063cb42058f5080d7102c3284029805201aa328c4251cb518b62da81a48c1343341c845d78e461c6436345898b8a49d2260cedd0982419a291c7230df513be27785228a570e141c38280893b127429588ae8b0b16242c242e585ca07521fbc06507ed174e20590468a5725bc29d8966897f0e1c1c48644893b12742a3855312bd12764558539115111de23b85590aa6251a23bc8a50a9622aa043c08720850f1633f8b3486db18d41b643b98742469428487f086db0e141c380a9089d0cd61c1838905cf418c81684bf20dd0b6e1c2838906110b361c4850f0a2614144b68b8f12a50a06314844683c704748e441a78aaa14f44b34189815a2292075c383070e2062056c0ad023a250c08d891b02d6043c075894710fa1d1c0c286cf031224d4231849c83130e141c3844f0c6a18a44748271129103ae075887c824b09fc4a440eb84fe46cc4a440cf815241ea056c901015a25341a985a30b2602b434680cf128e06244c38a911fe5033e056894d2392250c1c183870a72348480340ad8b46164c056868b0e0102b68e489430b46008c0568911053619c448d86cf050a0e240c38b8f130e250417b8341128e1a5c16d9074815b1d242d180231ece470414e405b861e45ea013c3e1195602b41ba88fd0f2e033c09280270e9e1cc419a877a804f009c1f080ad024a078c47e87970c5a033c1df8375195601440338033006e016c0b1810b0316061c8528e57066a42ec398874b01d6069c1b68236834f0c9411b40eb83ee2ab455c898f156a293c55d851508ea0d640758f1d064a2aaa092c5d313e6440407fce57238d016e02883e100ce002c0f180ad11fa1e5c31680cf06ea32ac07f805b0ece28ca02dc98f19561e5c0288067006a00cc1df8abb00b628a455a405b95722ab43168515240e069c0b5812501522abc02d82f5078a18020d3c81b0f76203c3d280f506ea42947bc8e57034e2aac17391f105de293c17a90fa834f0d1c3668cfa81ff23f41f08797015a0dd465580cf2402471c19a87310e960efc054912d03c618b40288067001603fc01b8039006603d401382751342269c0d38613151d069e10e91f11495009e05680270ef5067613a89a081ff09d44d2405b8a2a11dc374833f028a293a013c3e101fe067402d8027222906761f085d70b5217f207fc0cf03c603fc0c9d263157103fe1f080ad077e395c17a88fd0f2e0dd465589f3019e0cd4398874b0c5a468c07f8a3d00a20e141188233046a064c71f880506d9064e17a90bb064a38fa02dc8fd07c21e5c05683751956395c4f980cf066a1cc43a583b9077e049407f82cd147a078c31c825100b6042487f8281046a08cc0ce865111aa38fc71682af0166069c3bc879103260c541b44281821206745568ab515762ae40d285150efa1ba43c78a4f050211d487587890a55016e47e83e10f2e02b41ba8cab1cae27cc06783350e621d2c02d8a3d0bae04940f1862d077e0e144d88609223207024d8d0bb033a468c84d91c30c260c9414885a710ce2aec55c8aa70b6e31520f1c3e1015a23f43cb80cf077e0dd465589f9024a016c72b89f301fe0cd439883b90e9e1d2c0f182790c82470c0f0832f0f1209cc4d889bf137225e428a86e88f13061c8f841e387c223f43cb89f9015a0dd46558e5713e6033c19a87310e9e1d2c1dc81b904f2078c13989bf0a9e26e20f1c32f04e626c44dc8515060e3b443c481e2866b395c4f987970c5a184419a4a8f9c32387a4e5c27913610cd63cb862d077e0dd465583348c5b429c0928262866b049472b80ff1396087419883350c59292613c8978947b00cc88a431786b20c5a517c317152632a2067c3e1015a27e409288fd0f2e272c8cb805b00a2019c5b98033006a00e412788190c3610cc067890b06d5289e1a38e5c94433f747a582b5200527e6056877ba38e48021dfc77b238e0efa47ec0ad07c217fc2e592011a7a471c0548635221a0a2c8cb88fc9397002c88a48fd971e398c7b34763963a09fc4d045ab8b560b0c2c245ab8b563a141568e748b570aac1628f048a57350456a834715cd10661ff8818815b27e4056871482cf145460640ad93f201441f08067006e00e401a8033004e1aec2e58d3d13960e8c0b38acd0bfa16dc81e824f049616ac2958641062a0c9420c84b1015a23f40ed8f151dea1d8c73b48fd9d0e3d843b18f5a815b07840ef90791c1a02b477344198e2e106439681df1d1116ae1f0805100ce00cc90087970072190c219881882cf0f842d589cb0b9634f407a879700a2019c01b803500660034655838513a6178c5c7874f11fa40f432c84ad021a059c12549cb87c21e5c2d5805100ce40f42e58d3d240200dc019800b0d7632ac127824b13960c34362858f0a56))))) (q (q (q (ReplayFast.packedGroup 6 0x62634f82f0810b021473441358dae0d848a34131a0aa398480d84131c9d04963668185144d044e6908ffb1fe21024803410f83863d6207dc185060621aa075c353060641d2074c7e50f62115c1f687f52309006600c802385b60e0c1c480eb01f603a45c488ab021e138427183c50cca0334483896f06b6008c24e895f02261dbc42783768227044c098817b1111008e07d80e9171204944b5810f078a25bc07588ab120e0d6c1c4838309c6033427086650b46008c1c38bdb123e0a747b38915050a421c3d487991a320be42f888b8824b03ec0748b89021e0f144b7890701d622ac0cf85650b46008c1c3838906da1cdc0928bdb0a5a247c14e86c91ece245434b87a6824b03ec0748b89021e0f144b7873706da03ac455890706b60e241c184e10cca067c2b2849d12be044c365911d109e21243d884ef1039043e00880eb004603ec0748b89128e0494087896e824b03ec0748b89128e03ac4558023002212fc4af85410311043e23b818881d303ec0cf80e90a0e043c48381e31201043e0cf810f024a01943874125821e078c215410f81d203ec07585a30b260e0c1c4810f09c2138c0f18687019a22ac45c84bf12be0c140be8351192e1ee43b785450a79043e0cf850701f6049438740e981f6067c0758023002225b40f1894b01d2148207dc19f01d6168c2c98383071215c4281850b021e252c68888ad09c2138c06681330d0e12fc4b2835101f643e43da85730602019445f410f833e142428180eb07060e2408788a3114a019427084e3078a226433280cd113a22bc29283870712061441c83010f6e208c3cc88a905962f6c14188a11ece0a1444f410f833e140c087835906a2243c1e28900821f067c28483830712043c09a827109c2138c33280cd059a24cc0878389070609c4270866509c60334166853b022633d487c8811026a0b442f7897285a3442444a42cd8a7605fc39c925284e3043c09a817f033e14242818571124a0b442f784f5129104d61e2819f0a0614244928065116617bc43e827d1291043e0bf81350e8e043a09ac19f0a0615c41c18387071213844a18bdb097e14b448d82d10bae0c3c48092171221043e0cf8503021e12fc33f8942821f067c28485a30b260e0c1c383890d1a138c066813517b647242968271194e043c36485531ece24cc48789231232019414280ed0d2e230419082f9243a1ea209ac17f033e14244948967059a04d40418384859b17bc4b18479110909c60668665070e0e245ed91c90a5a329c08786c91ece33d43b5876f0f4a213c378890f1246474c48c419f81d60e0c1c38389114e067c4a084e109c61994066890303c6254c0bf82710cfe256c2a9873906b6494c4a78bdb123a329c1a68f67050a244a138c0eb114e067c4a081e312a605fc1c4838309c6240c06684e10b46164c4ac86871a221cfc25f894f022614ec13883511c6509c622883f70a561ba20f1c389070613842d185930316261c2bb8686833f03ac45385a30b260e1c1c484b1033e254c0c590e5130e1ccc38c874d02fa2564296895b0d0a253c1ac85590cce171c929419f896203ac4538023002215340c4c0e907060e240bcced31d7212e481340eb82f20cd490680eb059a019445a85ef04f6255a075d20d066a078c095818901d60e0c1c485030a0a257c483892d091e019445c819f061e0c047fe8fe0833f22e41c4891505f2067c0848fe0833f0e0c1c481091ff90626906818703c60e0c1c4805b0312140c769895f091e3ad426490268313483419a812b0b46008c2c98011128e06244888509124a0194459827106c60d9448d829d1202425c4658285033e0cda138c335241a251c28489250bde0cd40f18943241a251c168853904e105e619a81790e1e16841db8521024b251c43e8b3b024914862d085a30b260e0c1c485070cea25b42bf8684876f0cd42d081e30b46164c1c4868b076e141c4b689650afe25d4548853e876f04ac075c189028603aa19ac38307120cd20bcc9590b46164c1c183890a4225041db8953124e15fc59d895b0d0a05e23b3c4b31d691c3e38789310a0e2492387c50d119d1ba64408463126d19460c381450c4305a408645a18a06142c4a54521928214444ac42cd92820b34493442b80ca34421b6c61f0c4224f41b688f0870b0e0c1c283890b4210ac29084130dd2391a2d0c385071219442d0840d1cd613b472a46e989da3902290c383070a0e1c1c4852088571094205842a8d9f0f2c72a465187060e141c4902909da403a215c385070e0e2472884ed1cb105e64ab861702f10b464b78503129909c60c2894905a211b440787df100209c43288935231210aa328c36d131909c61f6893506da23a4138887c8b430e141c38389209613b481c452586a62272290d01309da402a215c5250a421c3c276842a8ae741d4239896d0e66450229ec17d022604c21bbc6cb0e761bc219bc38507123bfc2768efa83930c3c34f920e8387006411085930022423a04dc11b066d006600c85930022425c0f980198032026c1c18387034f072480a409b80320e1c04d8421209d026e204801981360f1c7a78383205a00c42da83852082006400f85a10022019c0ec81f503da06947f18f710ef201242e281d70f0a09447c181c3043e0b3c7d9832506ee401204dc383070e19443b386e9013602b6816904d0816) (q (ReplayFast.packedGroup 6 0xfe61fc8b0e9023061c6b5810c901f1684363480586fe18342774801809e07b48c747f586b22dfa3f8c5990b2217ea3f2c50918e91ec6288850718211db6606850b181519362c885f88adf166434542df83d6173416f456b83d619321fcc76d163d0dfe1fc837e87a717342fd42b18b660ac41e9441d8a1a31c2208c1850a161a4c31944038026019a1fcc4030ade15ac20e83f91b3a1ec46ec44038ade15ac20e83f9081e102420184111b3236ba201c56f0ad610741fc8409081e100c1f18dae883b107420884030f961ec46ec84091b5d1ec6210840f1b2d100e201841b081e3722201cdd90806379a208c7b119a210446ec47b1884e103c65d441d8b1e15ac2b790fd07f61ec40058399083a106c21383e3197d10763d88cd1083a0f8c6f347b18f6236bc2138cb68f6310842118cd08f5315a42e691908f4f14b4321479b80fa042c70747998a9e2dfa3c8c26d04f22b2a34dc5bb0d351df605180a701bd1dee2db86c319c10c662a7854318290b5600e826d10da0b5400e82510ef50b5618c85f100ca007416a826d111d0b56169833f05aa21dc3be888708ce287a3c7c18723060394310477d8ede0c623bdc26b10c51dbe3a991408ed70af4099474389420384271405980b2353239fc5e90bbe146a39bc53d028d1cce2d581468e2b0204309821a8e1f0ffc30786fe8de30a7415042b39e460acc77b46ef814e0092374cac704da267236cc1831cb91b2e19e817704b245c2357c275132d1a6e0f891028d2f178c138861d025119d61b2814c8cdf195426c9132832f17340cb85b70d8242b450186110a35173e2e7898a8c6b128c32b80ca8c670c0c337921a802300444024631802220da316c0112395174600885d08c47004431840bf802202fa225c011089504560088114829f00440a7461d80221b622e3c0111761048600881208b8300444bf45ab802220aa2d3c0111059169600889ee8b47004442945a180221a6a2c9c011130515ce00888908adb004459c451f8022147a2a3c011217d150600891b481bf004406f453f8022448229ec011182d14e600890c48a5b00448ac452b8022212a292c011220906ce00881b28a43004484440258022009228dc0110b4d03a62a1861f0c2e1cdc36580e9109e1bba260c4c11c4113d605d85c10d5e2862277c011215a184408a44c7846608d472644c1846608d4739436d8b220db21bbc35906ed09be263826e897f0cfc2d544b7807218ca1cac451072912962b684a4893b1b5437c40d98062036200fc509003d0d462d28350891f00c431644798e8e466a0e2c62b0389006603a8018831f0f5c0c7400f801e33ca23bc00f1b3511860078de0885f003c68d442b801e32f21f5c00f1bc90f160078dda8773003c6f443a5801e36e21c4c00f1bbd0e0e0088251003a458a1b6c59916650d46351885a86371d0493242d3803a09a41694319803a09b492e801c85ab09b400e42d386a200741368864839b1d4c2bd41c3823a460a0cac11d030e477204dc0f5132100760ca809b06da00742158486832b026c16a819507120c64231842b1115065616a809b0636066c0cb81992346429c12f87290c3a1c94445809902d605c41d2833d0e86065413b8864832b061443a88710ac2065416981cd112621b40e182f716fe14e42a58382839b06141b2886d10c20bdc142811116fe07342a6853b10fe0e0e43d91e711050b4e0cd819703323e3c7ba82d31ec506560ca8199067e092218dc2d5078a026c18d827f062a06540cc8319085622ec1dc833f04920e0a1dcc09d03060db40cb81992346097c394861d0e4a05ac0b883a5122e0fac17f897100ca48044c8892f077225521f5c74720ea2dfc3dc87e5086210bc1cf83eb09fe14cc4aa89610d2e03b428d431b813609fc0cd81970332468c853825f0e4a2cc4490431986da065c0cc90a7127d0b5600e809b085625a413f888685a70c6418d82d305aa2082215c1970332429a1e2c09b032e066485383c487ef14446aa43f194020d9a1e2c27b04f2222a1dbc11109350e2600e809b06da0edc1c48886876f007404d836d08f2119449d42a59dfa3c3c1528e7e8713118443c438391a20d0c490436d815218d41f8434987be13fa00ec09b0332468c1a4801d032a089c704806c8137026c461827510d10d6e4638f208137026c00e8e0881370d6c04d91b311dd026e04d835b06da153c29b88fb237e23b21b6c09b06ca153c47d409b813623841ad8351067e0d9447d88d910d20e0c366818106da1ed4417912711ee48344778b7f08ea17bc4724387a0123c7c1588f90870b1b5437e4383832e0c0c17b88f70ad223721bbc54706ed0db61a9819b032e442c17a82f722ae237204dc19b03320d7c04d435b91e609fc4344351832a0664124434d869a12d425c8ea2869b3f7c75384cd1f8d0cde4d2899d0a16268219ac5cd03da44ea190c07721790be68ae8ce885b7314c54c85471891034e01780d285a30b1c0c6802d01a1034e0698390859b3a2c423867509810b2e0b1816b028e0524045836885071414035427180221b6c36f8b3884df132c25b902683c7131c26284b32055070e438886d112621d490b887e810f05fc2a8846f010d043e38a826e813f1e6c13f827b1335008e2d88390803f188c04f4019848a2bba008c023003e004400c82210122043a0cfc7250df9) (ReplayFast.packedGroup 6 0x9c05f80350612213c59d822482a318ac6c18152811b00cc04640b38e36190a04cc269013207b48e3409984ee230c04c85f501660544242882484ef0884111826901320c440f6912302a700cc4764099844202640c5815304d20b54111827703d609940b880a1014a095c2a0857706dd09de13b80b3044202643cf818b04d235dc7ac88670d6213042db80650f3e054c16a88df0bee144c2e688d304ca028429c42778132062c110815304d20b541118d8310b2095c0308520813308840a98269016602640f881eb04ca058c0b880a1014a0c543cf827701660b541108f5904ae144406f88d2862b09a41108153013207ac13280a102e2058c111885904ad0bae35182f28133230c13480b3013207b403291c702a10266059827704421e7c461815304d20b5404181ed0066019413291c704c2237c1f98099091241f43af82eb20f220ca134cf09016707d41108d77016607b485280a1172a219c0b881630be2018412b8383017a455c13a907884672fdc85340b3844217c40a985f3016635dc113871504d20c543a9864308fe367490084c7151e08d411986cf1eb10c5611080b31aee17c42f988e51eb1085e30a851a8167088436f8641248e02cc41e85f113fe17cc13486a50a2a47a2059c6df0c82088492386df0c8208842f881531a0a088c10b8325062a01d442c883d13fe17cc13481d90d4a14545d1836311fa02ca36fc5f10be609a411081530c861d4c352874b0bce076441e86df08ce26a236fc22313fe09a43528515044201d4656821710b2167c18a83250d0e02ca00cc0190d891b6e36f86db0e7d24068ad920891ff2bd43668b20867b0cf436d88da91fb16dc42986868167222405948fb8d4e3b8247bc077089d139e429865909cd23ce204904e91e31ca438e86c6908f02fc003884691c31b6c36f844a919f172c57c45c186e21cc42d9c82b0b810a36395817309fd095630a85c68167233c14690711ea23ed42d980b304a90a3611a8f011ea60a347a7483d8446179c88846498e462382146c0b30c9220f484e828c91df3cb41e48f3691db216404648e99b8210246da48e584d227fc28a86a4865b184419648e18c2a1a8a196c32d04311a9613a91b687f30024861805685f30be41fc42738d461cc20cec72306520bba0bfc2730339014e1ba826104c6014c0bf41d580a60752280c0130a0105fe41b81d482f705fc0bd89a08b831b6c28d4501801217020acc5010d4a146a043c159010d23767cf82af1d7522264c2888924be3d4a3bac1830db21c343ba48db8dbe146a46cc03d16812356423913290eb135c26a902c8d4f133426784c920691a8e35386a30a3514ce128801d06ea0844195887482a3122483e8150824318740908532919711b446548d18c1e1cc2467cedb046a3a0a465c46f248909de13b89ae898f131c7a148c7a1be0c22434c18710d1088e11188c3844235da460c5a70dfd22fe61d8c3915290bae132862d02e201e4175821c8bab02ec2034333a2660cca172c5d505c921d6290817684631d2437d4223846221d411145c1802a17021adc16b02c60522112c27504e60cda111c223044a0d6a11bc89f1cfd08c611b8223846208d41118f77046621d471f46af84e61aba45dc1871ef10b1e7e082c71d410a5614a851a8d2f1a5c80142398b421492112c22504723bca45cc10b020a216a45ac10b020a05da459c06520791e6e03c879a857f0afc791426984ea09a44e348af90b60242456c5ab02ed20160d986f8822b201408a408d85aa02343aec5210eb922ae02e8187115316ac0a440d781ae484a453c7611101229638d87290c85228e311851a831303cc0c448a197ca2f4c2868988913f0aec15f8f4a8313062417885c90bed227613589d08f5f1c9c29945b38b6600b43d7489984da284244ac115101d224e03f807b109122464e3826b132d116e22d89e48d2f0b1c756423f8cbe0a6a117c84d0ad217242fe4017802a005c00985d90d2d08b6117822d1caa08ac7bf422d845a08fc713488f86e209c439847c59cc646043e2488b8e621be42af4889930a0b1c1578fb6910f221c15d82a31d2d221e75282af1f11221615782bb1f15220e7648f45055e3eb2117ce171e7208bc7764881a4ae2d845ad850b16b921f6091811f00491fe63fc845f08ea2c1a3d4c03b0202041c42d887d011e04dc41c462f86e603cc0bb4585861e1a7c3a486c70bbe17a42fa86310a4a18bc3d442b38b0a0acc73c487f8b8e322a43ec2d510b600ec2a0808e90f7062c43cc0f5021921de1c1826680af015c029817690eb00cc1108b408ed316f44ec45b18b6245ba144c4d705121da4011487181521dda437c07d02ed1f8e16387e284b7096c7b646cb95e22b4c17f813286ff0dfc365405986fe01620cbc37f032d173e1bf85ce8f370dfc3cd473786fe1cda277c37f09dd21b61bf8aa090d30dfc4f3478986fe1e22008c37f00210a7e1bf829e82df0dfc0b7486586fe291a431c37f1a4d164e1bf859290c30dfc544485b86fe2d9232cc37f0cb1214e1bf8a02909f0dfc8a2484b86fe2c8a424c37f216d07761bf81dc8cbf0dfc32f484786fe47f229ec37f0a7920e61bf90c0901b0dfc406483786fe44e2362c37f0d8914961bf8524905b0dfc856482b86fe43a2410c37f2171040e1bf810281730dfc05c473186fe1cc20bbc37f02ed))) (q (q (ReplayFast.packedGroup 6 0x2cba496c6a3109921be03c886e91830b54460492980da190a493c5a7219d24861a98b208dc70cc437148f79fda3fdc2059000911f01c447b47f98102223a20dc46b08ce268220ac41b082a105c836431f8ff20c7a448c8911242108c2128fe8924338e42108e368677249c49084210675249e7e68fe908123f5a492c4a11ad9248e13682ff157d24867e5840f1f85234e42d808e91233f347e584271c611ec644887b0919f233c28d85c711a52476309824a844f2474113476d8eda023a3d8ca3f132d1e861368ace8edb01dc1078614807b00f4864476b8c5618b2388cb1f06062b82382c1330f621db21aecb570e2226820d2c35d034908361068fcd0e0a3f12300c7a10c011ac6358876a91ab16e41ce46e38c221b8a27bc4f711a9247e57582f715b513be0cc84ee923b2474589850516152476284850f161113be27785248edb1db4099491b889a2466053918e906b265c2378afe8ecf1834308882c85870b0c7df45258d821af4292885308890b1e1638f06879b0f3414e45298a521392264cbf5068e30720bcced302f213243b344c5898a135234bcf8f055e3ab225fc2c32445107e34b8f1a872b20d41ca841e891b11c4634441f891a40cc20f8e4a856712fc159416182d20582096c2c10259245e0a0813b02ed19263948648879b03041e648298516429481e47ad905222221fcc24b0f5a093a062cfe70cae031406083f90531245630583fe91a32314429460b8c162342164c2c908de11b44d147ad840a0daa2c9c449088e47b40b181710f590db62c9836d013d244e476829c886710cc8b2910092230a340ac427386e609ca447c92b111d243e3a8848681ff03fc8f6489fa2660b322fdc5970b1e17ea447c5c30a6a4892326c5990c991a9625d90668b2712c4352416182c205122c2c74f111d08ae1b98584805308ac0144355830e164a101c203069e0d5243ac4cf10e909d60f68274851300bc144462da34618b2311c58f0c450db62cf836c8a570b5429543fb913e0fea46cc24311b1036600c80d891f70f84520475f83721d7a036c01900d91cf6558827913691a9e16082c31d5508361068417127108367eb84011fb5047e08f820c898b131447d44d589aa1a9c39e4907830e45243ae44d5a05a40c426a8eb6842f0b5410b49058eba023a481c07900fa212247dc4cb11f5106e817901d083640b238bc717120503de07b92149207266c1368ac4912309e444849018066023c201c00b080508de11b8f449067195c41948fd85860ab478148ef920217f2476c24b064a093a472c3611cc6138a469c65909f923362de8d2e91870d8410f433b88163f52106c2d3041a0cea1e6c0c502ed0f261e683c91e8a0a8c7d643c984d20a8c7d283c91f350f361e6823705463e641e58fa2879b09a41e783cd05463e5244fc1df016d2236446842108463332446cdfb084a331a20ec41d18f1219e3a786c687f70fec05b41238036048c64a445d81ea1d84395845c90cb1cd433486b2867334d41274295879635fa106c20d052a0ce210bc52d042d218616985a30d86451a3f2c50f0a2a1f9242cc5a70e6105660ac8730907b168c36248378e961bfa419c655019520a641483cb08850fee0ed8d0880ff01fc1fd47e78bca146a194c32910c51ebe429864e8d971b2c3d78b5d0a262dea3d7c50f0a222d8210cc30104311bee3a0873b1705095639182548dbf1b7c37d8b7b0a0e2dc237dc6fb0a062dd236fcb6f0dbe2daa1f8c3f106dd1e8618382fd169d1b3e67886ce83a306e40e8875f816e20da37dc5110dbf142c5b346cf8fce14b2365cb5916de14545b546af82da1eba355c5370aa2296a260c54f09811a9625582cc86ab0d0c1aa8a8a8d0b0a6c74a456b8aa2152452b44c79632151452e44c18ab6297222ec86515f2146a209c62b08b9101e2d0888e87f30dc40bb422395e2088a1e0c2d30c621bea18ac58d0b321a12171cf6508163daa16dc521004a02e4086426991de0f341e78f24846f3cd4794423587fa101a112c2251c7508ce56b82f715d1007e56e8ad3157a2b8400f8ad8844f2bf457d850315fd0896209888c84471b2c10cc3070265065e2e486aa82ff2a1410c4167953e0b6a0a8c13302ce2ff207bc237113e0af476740b382e21e8204cc37500c6042c1c188608033006404c80f6811b05c417182648033026416a8223044240f41ba862b016600642f1874f0bb21afc292888f06d1006646182210446026481e80b30032089c2f7874f0bb218ac1ba808d214a065c363869f227502360b18171014a0f0408640198c56360c42c85ef06ea0c540468019226102ce04c8221207a230c16a82331eb2054459d822504ea18ac85280a1004e018c1f480b31915054646182331eb2089c0a8809904d2088481e837504462b3435781530a2a05fc3a9818b213e11fc43080bb0c0e028457781dd0bfa16e42638a8f079608d4466423382a20264110903d0c560dd411184c10bb608cc171915107f207fc2b5803310ae190c861874b06fe0da2260c221013240f40a88acd062a44c48528d0705c61e245d14315814a09de019806682a701f49164151918608841118099207a054443382691eb2054c35884c10b6e456c59d822504eb009c6d0833484d3088413a832e82a708841118099118640f40a88f5906ea0b5486890a502c605c405080a5021a) (ReplayFast.packedGroup 6 0x54c0a3407fa1fa01fc0a3442d806a04321e8c4f702ed078e258913303c50e86080835487270e4c266892087273cac25c8e7a863700dc0f99114858f437c90891da840715f487287530909071624191b3090902764bc896514f2027453d82790be2293a04ec31b14de0714538820314ee259453c8b3b14da2584289838d07aa0e4c0e28a71040629dc4b28a79167629b418d8a6f013a0e849028a72813b1f443ef8979063629bc04e81c514e2080c53b896514f22cec5368961085a10c41f687090e2629d413c8a4f08f225e40c087d5107e1f5c3dd81c514e2080c53b896514f22cec536851306f21ad43f0833f0cca0b1c53e4393838a29c41018a7712ca29e459d8a6d071a0c6c53789610a260e7c1e887d10fbe1e543038a6486370714538820314ee259424f8a78838b25e40e2827f14f107164bc8181110e0e4c53e896314f6071417a830b14d2299c34a81cb243507164b18a7b12f209b4532888700da226c2f98a6d0636062c29c800b0036028431681c506690e4e443857f07260c6c2f98a6c872717c453d431b94ee257428a831a840715c44ae8979030615c418d85110a06143c53d8a7314da026c07a8393073e29bc04e820314fa152c47c861f0bde29e2101cb8f0d3a01b444d87490b4a212c3988a6721be29a41b88a6b04060d9c1428d5a86370c6c33144798be2257c53d431b92ca29e423c881310761d1c4bc826d14ca17c453d831b14d23d04348895f0d71259613f897892c717c4443496188be25e24afc30314cd257653b846f12f108f64ed823d1971082e125868104160daa49bc9371cd90bee2e282fa92b74084808840f203d174e21085d2926f24dc92a902e92ab415c82c493b8026002c86d49378846108473745958b960f742ca486d80da24dc81e47e58e620b8443644bda26644dc061810c883b17cc2f8876f051f107414787e5097924e6006801500cd23ce02580aa91a309e45158a0f0a1a28c23a1c7431271226644c8bb4910f0064331ca49149d11b68bb90bc88d31c6c33143f588d211b21ccc3f5073111b65af846d16b911a6233846916f11b8e32f86e30e610bee129804905f51f662a0810c820704e4081464d8c9a193a21fd16d088a1b04468434d869a10fa1e1c5cf078515662cd864e887310e4794454d860233722a5c5590a9a152c53e455996fa156453b458d8b7a2f1a2b7c58d0add0efe1df893a8d63108447942a5910e0a920d5c22d03560f2c114413180d6070409886b1151d089611287d8847708ec56b42ab8a42037c086401f803e2b5a154c2a91dfa0aac78d451d803222020b3c1670a3a2a5c2868c8519b631ea423c10909d51d36423874c8a6b438c1708534928f042c082803311a52446210840b1d85231e6d088c691fb006459b45c780da18f41ba873085133b2c7d7901f0512417a11fc947047d13e689881d504c10c6618c88fc88ab1154516449b8b8e13e44884087810e126a4a8c1710021248625a8e8086330c6429b8c189153248457044c1898222a453149038a8a2a7c55185431539238e13589cc88ab11542378a1c91531544590484784f226ea3a6c99304d62702392c90301bd15262a48c0d0aaa30722a4c5490a9e303a387c5df1129101e2f184068a8b15442a2443387be10ca194c71906510d3e1a78b548c470b5431142b98c1a0ae2010c021108d0dfe1b8837e84ab1ca412a44078e9e101a134c0770e1d08de134823686531c9419443c18e920f02353c05f11511a3e9018b80856f0adc34782a088cb254470989b908ca2d8a1e6c5ab02950ebe03682610c790e164dc827f16f10b1e3a68384858b006447142bf875e0f3215cc25d24910ade1628955056e0afc73c42b785720adc74242c5858e1a9c78a82c51ced2566828806312af017c01242c38586288415c82bd1e35199e3338802858728841618f0e92ab0aec15a82bd1d5d15162ad854481b7013c06d495394ba29842858a5888e3352c23843bd877a2574592477d8efa11324a7c1c70a8d1a8e3518312827f04fc09c8838929b11a4229846b1449252e032810e8cbb0dd408744f98cba13e24a4c6ef0899251e1b8829684bf081c12f44af89c224fc25742d985b248aa4a1c16521c925062e387608a8b15146484593a44a164a49fd20b09d524f60de87c70a311e1e3c392248d2f2ee45f2851113190aa634b82c105523a5a11dcb0504762bfa251c52b0946097e1c1825e88e34204238846d1429232e465827904f6285a49dc9e90b86033a49cc08901160092465c99704fe2c02351c6a30a09115e4658456828b05ac0b18144926f0e0c1314159a2361cac0ac484186e20c5a155c2ab1cfd12367c690df09c5115e2468a2308ae4912377c0a30ddd1a960728674833f1c740cf44c78d56131a282c841062512f62898505190509be234846b134503a60998ae715c62b6456f924101d1078e0f1826e86830d4c1a08c2a83c7078c35284d109791a960f186a5206124d61a08c2e899313241a9834118610b9e5c790b30625056607a84fd0e360562137c2e704de40d425a906891fb0c6460e41598e461ca40ac441d883a0a3a1c3c387097f23f47ab82a91f7510763f2841c897b12f4812441f883e12fc7a582c51cfd064e10c819292670dd481e42ff85fe0c0c17b8c24880b105c2028fea9263213411142ff82660bfc5f6492f8032)) (q (ReplayFast.packedGroup 6 0x1cbc390816f0c8604bc00f803b17d615f449d83e9051a11b40d690c907f505be0f9817503b21cbc390803b0032190c3e581bd012201dc0b7417583b207cc110872f0e42190c3e581bd02ea05be0b78dcf081637ea0bac321244e050c124416f810614640de848f0efe209c00f8497084238146b4923b05621bac2048d8d1baa050c190401f9a6a05bc361803b032215f41468d9d0a3206f409783731f1a1cbc0ba837507f606e4113844d003e17bc087401f86e60dd418f8d751ac20a8c00f422786e211441f4822701ca19fc2af8317052a08ea0dcc721128505be09781910e4200ec0dc857d051a0fec0b7840308da06b20b7c1b907f604bc3908165078e0fa484f893305f208840b741b986e63e3405b81b90e5614120c8c1910e4e1c8439582710be2171a138c271025e16dc39787210ade1a2c03285f7094a1072138c1650e4243940b9872b09ba13f40c882710be21c9c390872b0b8d09c609780650a39099e682816d02860fc210dc077086506461108065042a06f40ec8191025e05bc1e584dd02e61cac27e80e511f61e4c47441918212017416a8065042a06f40ec82210a32123c3bf87a306e63e3439781750e42059439590e504ce06445cc844d017e086a0c8c12f016e1cac9008761051e10740c8426782ca1c84872812f00ba09c435782671ff212249008309083909c616a832101ba053a133c72f02ea1cac357844f1ff2086e88d88fa83231ab483e8d61032235d210ac4df0b1905be25884df1279048e8c08bef2315047e46384aa8157061c16a895880b70d3c02d80aa822b061c16a8149029a01cc08b803312ad02ae5a4834317f1016e37283570869015e0c3806505aa015c02d86c3021a05cc031852105160f841f486c10d8617a416a816f011248841258767040e02043878449087d016e02b818700b60cd403180ab021a03bc47880650c5a043a055c2d500c6017c2d5818700ca041432e817680af019402b80a9021d015e0c3816b02ea20e4031806500b602cc5c883e90d8604540b883e11322156402b80ab121a0b54145881f0c461cfc22b836d1a750456050810e818b061c16a8371023609c402d80c50f12043412b88390d7e045410a85e90db6177c03186c5023e0e0c01286ef0f362314091411f85160d7c08f4215830e046c1b8884f006627d4145411585aa17bc2c286290c56100c05540c584e2150c0778171018a061c02d8105066a175c478811506c6085413386850d3219da10ac271018a0414478818700b60cd42a1817105aa0854005806300c2086c20382132079086e2fd82650435085613880c5020a175c08a854311e205c40c382d50a4214cc10a84070c79045608285430ca22fdc8f740c584e2061c361810d0a86016c0b885b706e20b540628671022a0d2c0368524822b09c40c386c3021a150c08d82d5022a17642f0828a822b16dc1b8811506790e4e1c982bb05463a4c25a8e988a87061c16a835f13ea4524045852088b3457c22c846f16c50a9e29b8543164109c608480dd02360dc40c382d5088e004c1d08271100215a2138c371023621240c380dd01c6111c03882a706be0b543778013074214f438180e50cb6175c13888e1087d196e0918e950cb619da29ec18706e2046c06e844700ea01e4434444785aa14f215cc4470572112233bc2d500da161431e467590a248343448a8120dd198e0138da084f709ec521461f82c605c421645b1941e11bc61d459d8afe2202270c4e121c213922a6c019125e23f428a8aa4866f1d8419b44d789ae16c20c7c18f0a99162e16a877c8afb0f8488a418f8c3e162c7ae8d351e0a076c7de818f0ef203643b88fa10f9638ba0c7c57d1f56167469a8f051f7a162c7ae81db0f0a1d147d3818f1f4210847dd457d9f7a15f4717840b0f963e822cecfbd0b3a162c7ae82531ee601d47de87cb1f422e5412287f908163eaa2c5cd9d1f42198c2c58e2e8cc707b46ce804f1f4207fc30fcfb1082e3ef2303c1ed0b4b013c13b459d8b3a38ba2c5c4251f7915f62ce8fbc8ab307c4864454d9b3a3e82096c4cd025a42c406a454b8e960a2a0dfc313037e398c31b45238e36141202bc0571409144e1c988d6889714fc7b640e186ca1c040b7806501c10e7606e90c681c316dc0b7836505a603843a485e103661bfa070c0e1073a1a942ac439d86ca0b4c070816f073a022c455439d81ca15621c0c677089505be0b7836507021ea41b2816f0116152c04482d3073a1b0c3ae439d81c205bc2a585b70bfe1eac8a7808b06ca0b4c353816304ca043a191c71b0a4509a62a6891e82df34d42c5415781160e72070c36505a61d2c07085730dfd0386428816f01c218a43a5815706ca0b4c38086ff0cea16dc0d982690b960d6c22740e18e96055c1b282d30a9616dc8b586ff1182144c2d181b30b9615f4127808b04d2113c19180e10ddd15f6428816f8906242c0b7454b86ca1c02289c1f321b90c8e2db856f0bf905be6ce88010e960d94289886103ea0c4c8d08373030e03cc084914911e605dc191816e8a271d2c1b288c10e96055c1b282d30e020e0419186ff0b6e20342d1857322b6100c49683ff04460cea0d2c5af0349144616a800d002a0a1c39944958dae1252281c5970b1e2d1c40241539a0e054a27bca8712223ae42078eb088f300cc42744318df21b4c368844a82a7) (ReplayFast.packedGroup 6 0x61c084804502d6051c0fa8478808b2e248d98007008a0fcc7c342bf85aa018402e8372808b04145a2818721ca1c74101844f087601840134039830e43bc01c839923ea45dc15582030e3a041421d804500ba029c15f844e808b061c87783991a5a16f4272803923ea080c1558105087648148d9920d008a0b541b9843701521f140fc88a1111110ee16a843b00a20dca1ccc0e50f3905de290817685570b540c391f522ee039443c878f0e321c74086803301e203bc155814f231623d41f282030732223a292c7f10d32219a28cc0f5030e10b41b945118c9a13f63a5849683f70abc0fd44ef82fa0272003c0071169111e003844689db001c45c44e7800e224a09fc007027d0f4600383d089bf001c4374479800e11e226dc0070fc90f0e00383c28207001c08144d3800e1b8a268c0070e4912ae00388d2894b001c4674497800e1eba11dc00704751226003876688db001c48a4463800e245a22fc0070c15116e003883c85b7001c16d444b800e139a224c007117508e6003823880b3001c02c4445800e173a21fc0070e6d10d60038868853f001c14f4429800e218a203c00710b50ffe003865887f7001c42943f1800e213a1f1c0071ef10f06003884883bb001c0ee430d800e0c321dfc00710710eae003880c8523001c3624225800e20b205cc00701710676003873082ef001c0bb40b7806e0b4a04ac4d3016d00c615e803080b7001c16a805b033a15a434f85cd0756168c40683c080b7001c0ce85691ece0c3c34f82d50522016c1df86571062003400d85cd088a16dc360851b03aa182c04a8d9d04490f3600381ed12720a7443184130fe10efe187869f077d0a46187869f05220efe43383aa85233d9c148856905aa16dc1df853f10010efe00385cd11b620b21d6c03519a506767b383bf0cae06741b3829d194a0eb20cec69f077e1b042b485cd1ece195c16a85b70a3603cc18780c5033a20ac1b7884b045607b417643bf861e1a7c363874906de03141b443ad830e14421d5c28b13e218f21cec279137d0e1e39185b284bf001c4a3400b8016097a1bac06509090dce00381871159097e00d825e86e3001c03082da86db253c31642a581ee336415243578b720f8c8ad434f81e600421a5c5530fe90d0e1df8482867b001c3a58858865303ac33f86d50da212ba15fc00700720f9469791f70806213c2c785bd0a520ffa12ec00704ba0afa190c2d5120d0ae600388ae8563132c266803084a70ac4824840920b908fe8f68715057108f631491ed123506f611f87a0816f134401840478d02434c12740298c563842003cd9d000d007e02e80610049001e00f81bd016e0dc4397872106ea34d40038083084a0c8481e863d03b2190c11e8d23244a03646ac877904a61e140148745008e16546e24321800e020c0de837106ea092c912823c803f007c44681bc863f2ea412641f183e2242218dc50b0ae90c5e57d8279141d0c2604f876b0e2d0c1e26a8875098a134c83742f993e60bca177c01913962ab2169c50100cd0b3e04f866707790b060478681012505be1e5816e825b0b0409641998332112a158c4170ba50ab600f8820852b03bc1ce428d8e4e0ca2138c3e10635099e3b680928043006c010423f860e248a11dc5b709dd03ae33f89e2815f2624057876f23c102be05787b11312061411f86b7223e0c0c1338271143619a4075841110461ee444c8a13102e0fdc5078499223e15c4057921113fa056c11d89ec84e3099c181892f13122eb40708451141a2602133c303125e26241368267177e2eb40708451141a2a0a133c26d06061d1c1a9866901d610443ba88230f6e22645d98bb7107619a46018b9b0d2a1aca11fc7b10be22622057c0af13b908ee88f91e1030a08ec4ee83030cd2486c20888230f722264509881707ee300c507423b84da02bc181866906a61044411877511322edc6018bb2844f2ffc5fd846313b9075e169818707990756072875c83930fa456641b9927208fa0c8c1870e65063e00c873c82eb00cc188806682e712c444f416d849e230c125404980322ae2018cd9d1d7a00c476784171dc500c60188d9d1d7900c602481f500620fa476e816d1d7e23ec43d848a82db01240f98e8503da3a3406c87790eb200c41e5816c82df13b461b404980620fa40138ebf0092232a018c3e91dc6367475e80310c0e109470540319dc6367475e816f07d2190431f8ee31b3a3af40b98ebf1d1a05d42d68031229a3a12024c3cb1db900c620185c50092006416a81db0062123c0eb877904a2094c3ac8e8f0c26087c2038edd07962c0c1d687c682eb171402480191a0607640f981f50bba179c7428eab091e102c3bc8ec70f0a16243f782cf1d1e063c32f914282e73b8c1ed816f88163b1a0b6c3e90916121421483ab1d1a0cd40e4815482cf116c22f8475180d05960b882ef03a904be3d4801f837204bc0a1801f0e4e1cbc390872b111504be00f816702ca04bc0b78083092e0e1c1ba81f882cf0dd40b78721003e1c9c37e8bb90a9e0b620b2c083025e125c0b7801f0e4e1c841ba81650dfa2ee416c81f90a9e38046b282ad1b0d0596041812f092e091c133412f82de0dd408780650e4205948728175003e00ec1cb812f02e61c9c397872102da1cac26d84fd0df214c407288411116059c6c341758b7217d4855416f8212)))) (q (q (q (ReplayFast.packedGroup 6 0x3c002842f1a4a16542058d16801f000401f8d73005e0f1c01580050c0e34dc16a8033000613340ef805900ba07cc68985b505760364600877901621f24012814f00ea003a02cc001007e00ac1d282d50066000c066893b120900fe01783c7000200ac0028607004616dc1d282d50066000c266838b019a07d4361810b09da0fc449c8acd0bfe21fc31f817706120574074402f8002000c00284cd005e15942b085170ffe1f0c1c885ad1b8d003e6a9806f1b6d001600180010056008c0028d910b7a00fc85584fb078e13641014005800600ac0028477001e00cc4ef801900b21f743c180b504e2343a05ac1d9005a068415d81f51ae1016623b802b05aa00cc07c852121a600e421d8482801f00141ef8476800b000c01580230b7a00fc04b8005078e1fec4ec83c4800700040158023000601640078ce719d616f404bc3d7215501660838003012e00ac16a80b5018604dc02c8540818700ac85e80b58056008c038807700e60f8c91b85670ac615942b0852f18ba28d463d849f04fe31f204bc001031a008a001c0b5001e000467583db037e33ba000c00107d60fa40008df7000636b41e5802b0aca15843038d47012e1f3c3ff80b51a02133428b40b5825e00aa000c003000202d46cf84211bd902d600180b508ee108423040b58046195416a85b7073e00ac05a80c324861e4c658913304aa1d82061c02b073e008c32a83e9027a069c89780c31272061c12b41a78056069c03880730891069e16a802b0066008c2db839f172a322c43f80e10d3a130a09ec2d5006644dc15680bf217a04dc09e8c8b00960f4205ac02b07d2181c00084b1034e16b421080b51be6350c01783cb0c12025a0d3c4b105aa00ac01980030ac615846998da7012e1f3c3e688090fb603e4869812b038a157420786ed1b2a35f421b852108c502d667e802309ba37b2001c003000b008c2de90ab0055000e015803f004600041f28769078900060118003000216f469783888003000c0008da2800700040118005096212cc25c83b10005001600085650ac200143f5875b0ffa025c6ce8d330a2e00ac1e38606800b000401580b5025e00ac67387cb001d000e01580231982339a000c5670ac615940d384b507960004249849100060012000c5670aca1fac3f6875b0f860df41d485830001069e0d384bb1be5069e13e80b5034e00aa13ec7eb0eb6025c01583891a7e0fa43034005800a161c30483a8832300e442e40e98ace158c2b2856118f611fc62e402b81d200ac21284231bf905de2db8641044a07742fe40e9832203a40bb42038ff636ea0bbc177005506460158da7084e36b20c6d0951b2100ae664802b196a108466740e9919a008a015c0230b7a34bc21540239b3a0b540c8802b01d2158c2b08023196a36b46d386e70406103c6ca807723ca10cc3c982211b2204ac13e855d19ce201c40587590f06025c0c68d331a1e2dcc123811484fb158c2b0812b026e04f42ae83bf100e1f243f480f90c8e02fc6cf42038406008e13e8023055604bc67e42ab9bfa0644074840b1ba201dc2198dc307d2181c6a180970eb21efc26b83cb1be5008e0c882ab005e10846fb80231b8e0f6c2048dd6855709f409784211a0109f60158ccf08423322101c4a701d103e603b807501f106fe2058d00835337dc2058dcc834f04bc67c419187d611846ce842108ed00ae015817787d6109c230402b805610946ce802b084e369a04bc5670aca025a015c02b1b5a16e40158d2f1b5900ae0158df7081a375c01183db1b8d008e07484cb0aca15841e587c1004503e66a8806f1b2903be097887a81d3381c0748cd51b3a10946d940e981de03a46d940ef8842380a074c7cb0771034e35881a681a30fa424540ab825e022c190407f80c6017c2a0875c80f70d045f98347181d00e60c3807f22ee047438c918b01a201ec01c80dd088d00e601c8b3b00fe45dc3a880ab0e32462c8fa847b01a201ec1fe8851128a0f94275809f077a13142aa867481a301fc08e91770e3214c48c5803923ea11ec3a880ab030e18bc2248313055612f42cf9085086901fe068807f01ea1a8427f80ab004d034603f80f5015603bc0bb835f0072034c43d805f01a247d2069c07f030e039489e80f921c903461a483df05ca1a740df407f80722d1423d8b8901562cec428807f0962034407481910aaa034a0c8cc2104fa27aa069c13310a212c43448a810cea41cc28386171825034642884b10d12034406983bd021e200c16784f50a0e414c8838c7d07da3182069c85109621a2433a906f0cd6293413f8c9881a315541de407f81de05dc5c48039168a11ec1108851078e061c09582d50352039403f805f00c60f940c884f709c62d3447a8247019216a40588f2701a6034415788dd1f3a103c7cb41a9807202ac59d809e82ef34d40bb40d1805a03440d4417782ee04bc08a803882ef093c077411985aa0e0c103817681df00e40558b3b051502ae03280388147362c08c80aa80d7234403540458e9a0d3428983930546221474d40398072061c16a90e517121c6c02280a30012004c02e804f077e1d74426813704462242051c1870406011405190e50e3a1c6442882d50a320dcc086881101e603bc89f8033029e0094227808900ea34f42cc868486e70b54071810106e5028e0c382d502e2012c05187d8808b) (ReplayFast.packedGroup 6 0x10741d180f502a20adc0828141021900b675b902d1e5a40bc0169030805717c435b8097004a04bc2f385f1015200ac3c940a985aa17742f38025025e138c32a851b096200cc00285f10d6e00640f981d909ee3c9c19d82bb01ae07ec90980b10f02444c06a812b1a8a099c0908719070e169c418914112063e72016c02d0dce0692012c395015220640f683db004a13ac061402585aa00d402e84e7020e009449580cd01710016002812f015200140f680350be21adc0f985e70be617741ca8819126e19041ed80c3127e138431683ff2286092c07840c3872a190449b85f10d6e179c16a841d0186167c24d40c3926e206400c81f30bce17c42f985dd22861dbc12586ca800b00640f985e70be217cc2ee82d50186008c27580c90a361dbc00281ed0d96107407a83a3021a061c07c81058f260bfc19d40f9923a2062064c76f0b3e13ac16a89270be21adc00c81f30bce17cc2ee806100ba0014365841d02b2250407a84a907fe440408680250c82061c5cc820a800b018416a80c9000a1e4c03b875c818707b405485e70be2030c03a802b21a5030e05480330bce17c42ee82d5214e00ac6a292430f26048400280f910f6030a07cc0050be603e4057402b805606ea07cc38f071a0f3c2f886b7003207cc2f385dd03b20b5427b8f270676094c24782bb0c8207ec6008781000602c4889861501aa18741c385a70a8a20c47dc840b1f5102a60f985f10be60e5405489370c82092c0f690a701e345042a640eb8842105c7a340e98096118a06cc8ed053d033621b88f28193367449b4031857600c2061c8f508390306129895a815b059c11340a98bba16dc1ca88190d6e19041fd9142812f13f4344408584f21e8200ec28b021e0814124401b803602146ce80ad1166006c6ce90f5064a12343418657003a14ac17480408037195c327801b0dea01b4112401b8cae0d8414e80c100360a6465386f70dea066c054884b0082136c345850305d216fc04b816d0f7a0432054c65706c20a74060801b05321ca4054858f0b7e025c125816d04b6097408582f08153195c1b08299010a066c115868a810b1bdc37a80a90cfa021442580b50186032404b824a8193021402d80a8818702a4042805b015219f432b80850d3e0d8414e800d0182211484b40b58cae0c941bd801b03310216054867d0dea03ac32b829b001a0e6c66c8361036e1bdc00a90df0c3219cc1e18325058e3e34003833f2282025c49b8179016a08a40d5822d02de22fc5078085152902d604e8b4b16b226d45b48b4316d60bdc29d847516fd02a60548657016a1a2c6ce848c816b02a432b829b00360b1c2c785bd012e1062054c5b71b3a195c34580ad0152025c00c859d126d02b61b08ca711c902a635480411b4242cc7318657019202a42568661230102a632b86f70dea368422286a90082066c341851f2201025e003809706c2024a04bc657000e473a04ac75f03a501be16a852c803b094400e853e805f0fa44524007800e00ac070806d0516152c321802f07d205da017c02f01c200ac2a58495000e1a0c81e80e505aa1bd40d9814d0b9a01ba017c02b01c2001c16a806d0516152c28885a3005d02462b9883680df39f44d9817106aa0d6a000c0011039010637b86f5033900ae01580e1008204140c38096808300ac02080070dea1bdc070818705aa01bc0ce809108c6025403a80770c2a1724001409581e20dc2048c07100c20242020c02b008204dc06e8187088e0404203404186b644fc15f402b8082025409c800701ba061c16a8065005610fc2738818812b038c02e81d680df0384036402f844a125a003c0e1000e00bc16a89270c79001e017806f000e025402080dd01c61dac1c181c706e502560378a0b000d01be0c3802f06ca01840cf8c2306d9001e003802f05aa33fc037826104c6071c4a8406f85aa00bc04a806f0e02061c05481530b2e163c03285f6812b061c16a811b0e060d8c108809502921c7c2a040a98272037407183830781025e03082b8812b1b5c66b406f8e9210c2003c007021200bc020cd6b030e051c0b582be800f1c041b1800706ca00bc143830b052d001e003870106ca01bc020810910a2006431e82c50152119472940078e0204ec003406f805e0b54493404183de00ba01fc193007e016c18082f7155100be0178109005e03840378019033e0c8c020854b033a1b4436b8ca5054226aa037c0e10a96038401786f900de0374071886c80df0b541968aef00260e82017c01901c20a2c0178363067e0b54428806f0b46278a037c28b0a9624a42288059207a0b540c9914b0df20eac2b9864b06ae48c427586ca80b326e413c8ab480a3168c425403f954e064c17e805b167d00be0c3819f005e00fc0a2826302c20c8c070916909be08741d5828a807f00bc0cf80e1141100be070903c805708540a34023898a135418380951db1003e2d8846708d628b2002c0d30159000e2db83fb0a35000600080030046368c2de8004800300ac00180011b7e0e2410d81a8800b000c000802b1b7e0e2404b8da2800700ac019800f00a20f8400180cd0afa23ec07a8257030e07d443d81ed074648048e381d905aa09c42e580230b6e001426685630ac200645528bb90f2e00bc0fd804721a6490c3c9824517320954320819d0b820cf4252829f0dba359c2a28a9c805f)) (q (ReplayFast.packedGroup 6 0x140401f800d0a8e018c005808d1a6a00cc028852712260c4c47785b70496367408491c70c6e0be4002852702e613ac05d831700d61eb456d400d807e0014005805105aa24e42f285db001a0b7c05088a2801b001449c83e910ae18ac5d690d9001a15f4438800b021616042ed83c7004234d42808d9d0212023402882d50a46020c063837f06d604ac0088847004602941448d3b0a9102961ae827908a9020e00680cb052a21f41b54021807e0014005810b0c5614046ce8109011a014416a809905a6151c1f485e50bb643645c98249049e0824041851b01420084419811704bd0286149831280432e4c23486a304b2008204cc033006e093a01fc00500a500464199172801700140528641013202943a5871b000a18ac16a80110152173400580e7233e0d3c0508d35016644c48cb82070412210c05b40118172002e00280a50c8203fc01f874b0ea61c6c028862b05aa140469a833524020994853800b0ec205c4059820509a202fc382801101421a24234836b056d02e605286410e3618ac073919f109a17346ce80a1016644c41038209016e00cc39640b78c56039c00282d505a60d443f340a1806a02e201fc0a50c8200fc6ce870a807f029438d80050152028400c803e8153014449840a18c561404052871b05aa0cd48cf834f0152028405980df075902a6315850105aa0cd41a780a51a6a1d2c8cb836b008d0296002862b21b202941f480b6814b4364002862b014a0fa401a82d2814b029486c8d9d0152001402883e901aa149c49c80b3214a0cd48ad90bb0c5e05cc0c584eb051e222486b821915b502a686c800500a218ac2db83e922b602cc13240a5814a4364002862b07d206e2052c62b21b200141f482d301e624e401a810d02c61ef489882e9033a0cc421440518c560b543a780050bb217bc2f18051014a2254076869f109616143089131214e0f340b240a5800a014c16a862b05221afc2c2845b00a227ec01280050e9e02943b286110ada0dac12781b521ba112a052c62b052227ec2f7920d014a18444f481c4814b17642f182d50c560a4430e808d13f617bc3a784a5068501464fd80250bde1764002862b05aa0144046845b0d7e0a442c280f109f2184405480f9030e04141aa869b014a040c1274105866a0b4c165826481f30dac19c40f1861e01462f1874f0c560b54076869f00a2212c43386530d1903b62f780050c560cd4169861f04c903a6005892a80b701940294059800a05da029c059066a02640298059105205ac0b1817106260fa421683f080b301b402c854b207a016c0e782d500a602641f48acd0006149c1ab893905a609d401a8173031e1274257405b8132014c0e4882902c60a2c81e91c7013201642a582d500da192c36b82730bca15dc241405380b2152c145903d05aa01b400385e30bb2168c0288239044a014c118821306cd0166145903d05aa01b40748059031e03b42ec805b09f21404268823b09d503b6036903d0132140425b405981d20a2c3a7801901da450402c40ed851603a4076809901e20bbc3a3818508a215e440987d3071a0f52078c0e90bde0a2a076c50f0bde0bba074c019007e03b404c8451051600640748ab9157603c4090809c81e3006455d8663028e2aca074c0ed003203a4078827901f2198c4db40f980320514349809905160064240803905de0274277850d1c4503b600c86fb013211441458601020a03e407680e901e209e44db813d00b2120401c82ef013a13bc2868d80827b061438340ed81f2041400c860115722aec55980ed027a02740a3c039028b016420889aa827b0264228828b00320d2c87d80590f6e120423f87f305de13cc55741218696048207cc28b003203e4090c76f00b1041600c8aa904f226b207cc571013240f442a91c7076503c600c839c81d309e419740998516006404c89290ea6116481e802723d90266145903d13f60a2c49487530a96215c452806d207a03a404681b105ea0b5400c80271b3a042427f80f101f226ac08282df1a76220c15480bd114e0da474a832b10660262082c8a509fe24a43a9801905e620543bd88470dbd03e618980e881e3263c55c8ab51566060447340e9851640f416a806d003227ec6ce80e90bb603c43008a8509f23f6c03f90a10ead03c6074828b0bca40f44fd88a51252152c03685011aee0b5400c919f069e0dbc4d58ce1058503a6013828b114a40f44fd89290ea647b43b08d9d1aee006417788a7046e3f6481d81e105b9035e1ba882481ab057c310402f845e00bc42640cf8f2222744d040c983c20aec90940c38f5a02ba05ed1730b6e1d2c3d340b9817a151a026c54f1631012e6a2804d01d100960028024805b132418c85370a9e24d2012c5ef004a11fc06640258bde18fc2f185d901721d3c16a8483111e0094061802d0d3203242e84025817218fc2f78483111e0b5401e874f006607fc49c90d3018a1484025842908c6009422740cd8906100c01c90d28193030c22f860f086e450c34f826303a1030e22780cf123102e61ee85f1147902a60bf821c812f18d4343402b815e00ac2848515147609b45ea402d833a1874236402b80561434522402b946e09b45e840059b3a07d4002402580ee1fe42744005803207cc2f385f10be617740ec82d50c72001401281ed025e00ac26a84eb0192146c301876f005a) (ReplayFast.packedGroup 6 0x2161708085001a023410f86410c7e14d426940ad810a001429391731a6a029c1598005001a1d32053cd35017600fa046cd35007e1a04127808d000a030c69a803f014e28f412740a79a6a00fc12780c3000a02b4314844d014e09da056c085001a34d406180050a4e45cc0568d49083d02b605680a08187030c0168114818734d401f825f049d02ee1278681011b00b485e40859a6a00fc023c007008d015e016805680bf009400b402980520152028c8f7080a3fec2008ff0809b02140038001810a000401c808c8003021405d854f018601344d0818105aa2b84000870d0d9223fc8c589251af203140248633035a070c02f814e8003030c05d854f0ec6014405d80c30a9e013406388a90e7626840c080490e22442c3d980010d2a1a4c5768c031625031e38980c30176153c4548ae10ec626840c080c700921c440e5910a818f153c028c051019d030e01c80848177021401c8085009a269c590846f04822c9459089a705aa070c0ca833f04da2b4431580bb2462014c17a8d830116075205dc0a5162e142c28480490bde2c12042c085098202ec4bb876f018502ee04284c10ab6269c3b7827f164902162bf80bb018e131c064833f02f61b542ab8b0b116e021402487110e820de43db883b0ec61d2c36790cf033a199434886b2819315fc05d84c713421b5441b827f1639031e05d857f14b902ee35585510ad6021436a80c70e96433c3418a53016e19944bb846f010a012405d849901f62962063c5710d5615442b5897708de021436a80c914aa02ec24c84a112a6031c33789370f26034a064c6ab0ad602141e385fe817725dc36a80bb018f433c061c27f14bd02ee44b86450daa14c40af816901760bd4042804912ee060c332886b05ce296205dc10d00be037a051c02d014502d628591ff22a60c6a052c11d0175028620f874c805b00b405a80a1013b09240a1824a805b02d405080dd01c6061c0168119026e04e4127402d81ca038c016814311aa029451c402d814a489405a80a1013a039401c80c3011248a409180070b1e167c07e8157194a044c01684bf0e99030e050824f016b027486e40a98446032a052c0a106be14f4097824c8143014c04ec065013a03940718397000a00e424580a102860e52050c187025e052a04ec16b02d20afa00bc3e9002d021e002823c801f17bc00740858cfe02a2039c27911c5012640180490ede2c7a024c049164e1ce40398a6106b2021c4d24049900601cc53089a50e8e021402486d706c220da042caf7068a0eda039c803013a001c59388bd00e62694042862b01421e6411180e7069d02860818b26813b11bc4d24073934a060c0038b270e7211bc2a783a710361eec17a921b026501c60fa833a80d3434c20183e70063024c8698403078e01c403983c10442097c3c99243013a00c403484f101421334762840107d23b32050d04f07d21b82034c0930f26097c869807300e20f0404e807500d208846a28fcd1efa3aec892802703c20324807877905f61e2c7b4820104a2463a018c2210061027612f90d3013a0294201409d8126434c0388073078201d403482210f26351404e85af025e09dc01381e1016a068c3bc878b03fe030c31d80a1039a062c412862f05ad030e3028f7b201a080417d825110020b8a05ac1e1078e102c20b80b50cf20fa476040b587d24112052d0d307d2031a04ec2bb09ed00c61e38027013a0a8c01882bb03c23aec74e87c7118e195c2588332813b0fa410640598c7e0162022c16d23c60ed201ac09d0c7900be41280179712122c007c005001e178c5c984031b3a0b5402880170c5218940a240178d7e178c00285d90e9e0a442e08bef0241003e69a803f002e003c0028d9d0bc617643a782d500a2092c017860d11e214b405a88950caa011438b402f8496178c00280d5005e014400789391b3a17643a7823b021603644e980c30e99005e69a80050149003e0848005002e14942f1874f006a019c88a81011322041c1df840312723674881800f01ca046c093849d025204d40294127895e049c1b5411b800a367408480170a4a178c881800f01ca001403dc04700a5003e01a8067009e15a488a81011322041c1df893910ba064408d813f000e078c3788c0d181e09a4007807b0f31005e002803500ce041c1df84031b3a178c2ec874f0d7a051c2cf848908be0eac10b801701ca03f20a3c5d90e9e0b540018629028b18fc11a413d8e9e243a090c24b00a503fe1f080fe822f10544aa410b84761b1a082c00d1001040e1a98132813b014c04e83110f3d02761628105013a040a082c05306a607a408280530032471c2328a1f00ca237a04ec2c500321d0408282f5000e016c04e84ef11be0fd428a81e70af1041600c83848207006434740ffa3da043a07cc5b700d503d6127851c81e3006c3bd40ed8b9601aa06fc4e701bd035602783d3001a463a065cd9d21a9031e03b820c817f165c2c7806a817703d454640b9a21e077205bc1dd00d502a63a4849c814b093c029404d854e013458d40a186ba0a04164408d937a2c842aa8b0a8107106c41a406b8bfa00142fb402396820eba010d1ed0b25004686788190daa170a006c00b007e34d4006862b0a02151c0198051000a018c29389130212023418988ef0b6e00446ce802704ea05cc27583170f5a25f2008c0050c56))) (q (q (ReplayFast.packedGroup 6 0x2e023800a801300140c38009005a04342a1805280133674007803f080600f401682d5004e00243ae402784ee019c0e080370f0e0482007c017007e00c40078403007a061c02785a501b6070439684370c3604740e183e3004d00fe16a803d00fe0fa46ce8056807b00f42f7800e807b061c016917b0445003e00b80310c52003c002802500662322018cd490906005200bc1cd1a620014018848108fe033400b8223090211fc06680170a4e100c00588f3100200e40c5822f22ae18bc2dd832700f500c6240847f000a03342018017017e0ff40e04015807e0054018804500a2030c2db803306420b04121803c808b003469a801500620014050403d800a0162018c0a7002b030c00d803f008a0134210838b018234d400282210062012c09780e1027609dc1e385ef002a00f2026c00520ba01340ed81051edd011600d8d3501d63d2201ecf4720be1f8c765401d803a0034057402b8d2a2192013c28f0195008e16684b1023e0182010c441047e0d7c010401b9b3a006c01180268037019400d810f00360194015805102120114423871680573f1403288011eca077c452801b109a40743b081cd005617bc0de833680570734400802b001e00f402a401b800a07d47e2806503f220040f98f29056a0aec15e82a31fda3acc8118f990b6e006c7c68ce10bea0622032c00d003101164f080452046133c759406188860ac44444059863e092201ec051000a00f4452800b006615f442682230bde08cc49c874d1fce0f2202bc20d00ee1cb2028c019008f1b0c02380f10109011e36180050b6e0c4c079804705aa251408282ea808f16dc00286c3062603cc16a874b008e125c5a3862b10020baa023c0050d860c4c2db80f311de0b5433d83e9017900568b98689128a40fa009c45700a100462e6806b01c2163c2dd805703d600448c780131a8a05b2008c0590022005402b81eb00c227a43a590d90afe120a008c015008e16e4122801100ae07ac030c30f0bfd005602b81eb0b7216441898a051cae026c2f1801503c60ca404f405783da015c02cc5e50031015e02b8003001602ba02bc0571195011e2dd804680af0064001c05700061d2c32180050825015e02c800704be01840018057078e0014293806f0b7218ac39487970ec20734426822300561c2a030c0031759015e001874b0c860b542ec85e3000e01643a583c70c4a015c12f880e80bb398c282405980b2003c00183c70e96190c31390a9000a01ac0f885b9011a014a02cc00305aa1d2c1e38643114a189431380570d8e190c3128857215200141e380b70b72100c11a40578c6203e2001c003078e001c0028900800734d41e380031a6200fc008824a8007017c02c86f5010a016437a874b0c7e017c05f82d50006172c2e480050b6e456c2bf845d109a088c42f80f50195015643380251149011615889e0805f16e41ec80ec8047001400cc01d00ca006200fc2550c92065a00cc019003e008c019801d07d200e42bd90d324861c7403a8877021d008e01985cd03da00e40c5866d0955007e00e801f003234d41f483b50072014c1fc810e803f019400ec019003a007c3038d9d0072434c3c9818b01de100c89188fb004607944474023815e121406b894d1142411200fc03904bd007600e80191b3a008c0f981ed005e01148e38055003d0116242808c803f00bc2cd80bf0032008c00e81f3049607d40f6818b1b3a007c022917305aa0174030818b0072015c5a2401f810201e403e801e80af082c16d8437026100be00c8023003a07cc125805d00c207d40f6818b00720b546ce87510bd617843fb80d7238e00bc08586990d3a16848a1820f0a7202bc5e98283131900be125860d11e210f41c0820b05b5008e01785fe803b01b400e401f889e0f8c47d401d8032007401c80931b3a18f48f1878d04c100765c481548033031401980bb01a2367400c85a90b7616dc02b81ed03ea17ac2f68023025e007c00e808f0f26448c91f9044803b03dc00e8c1b03f1007e09780f70066008c0ec82d500ea434c09581f901d210e476a801f016223aa02bc0d1017600642c780c5006636742be810f23da014684280c08033031405d80d11b3a00640f6914f0c0e015c3c980311a6a10e200cc0d1017603140198d9d00460064028809d025e34d4124804b00ce05d42b4801d011e1e4c8918ed5087201c415d81f8803b092406080e90039027606280d1017636742fa810f224624ac06040518032031401980d10176008c6ce80510156434c04e8d350491027600382470182045c0748697013a2d32055d1231295014600c80c50066034405d80231b3a17fc097859b03e607d4295824903122f945dc80af0a2a00743c99044803b0d7c15281f880330314019802300ea091486980c7003217fc0fa80aa80330194062807521a6001c0638755025600cc06880bb0046091446c801905aa367408787ab0bf20074495862d0a0204bc05c90450872014476a80b10e860b4409683152045031e062807521a6015c0628033018e019c08782ed0a01031e0628033004601d40fa90d3048a02aa062c0d1018736741ca40bb88e2019406880ff08ad02b68418baf04da281a046c5d50495021e00286bb010d021606180ad000a0c4c69a803f049e0b840028527017e00fc3408249010a00e40e687530c7e067492183310539) (ReplayFast.packedGroup 5 0x9ac0004015863a07dc1f7400f99da47fc067850d16760072001c00104d625ea000c001002201240298003000e0d7c01c88b1132a033c3348015001e104409288230dd21c5c052899e802b000400180071162014c1af89950d9a004402486690072033c19f86d90e2e003c208826d10461ba40528ac88007294413689768003006c087833f002e05ec06780110092000400e801f0cd2000c4584001819e0004010835d0029008600880490042142c37483bb04461144506400188fa0002010c011001e032a00fc0110092145401086e90d26007a010c3bb0151007e00781fc802f006c00b810e8037006c458810f0ede004402487350cd20c4c17a80cf02f6154c5a980b5003a1ba43b9835d0695006e008810f06260bd4024833f00a60d844ca81112356033c0bd8ab70e2e21cc374801380622eb422888e68023006402f874f002a436485485ef003a0044135827908a62722008c0150bde00cc00e400180b636741f0862900c6009c00092430729000600883e10eee02cc69a82810002028c010824a80030f843bb800106b5004631480130bde0044017858a8023004c00888d4802700440168629072a2e6404740118076010c1ca400184be00e400883e904be00dc000401180020044002801500260d74135800d0de5004e12f8001000a014c1af8245114a00b44f4808700ba36740028051108e0b3438b40118bde178c01285d910ae0042000c25f000e00b40a08013035e014c087824513d2207c00d801f00a2000200fc10f13d204f40114001877a1fdc22b8d150a9e000413c827a8037004c12f8053103e043c12289e9000e0ef40d7802d100619a401c8457090e007c68a90610842006a00fc013021e014c12289e904be00e4243814102760c4c31780890116007c003802d007e1a22009c25f000e004c18880390ea9004e1888012804745dc243401384be00d4045835f048a001c016814100a207ac011909f008227a431180131a5616e425184e4804707ac0288035048e097c122802d1a6200f4014848b04c20f740fc802309d62632020c0ad05b207e45f2815b061627da01fc94513d20e0c00985bd012d00f68bb825e806b097c8bb8034806f001409d814108f100ce1e3808304de114c235849f133100c616a86ce804f0b544a4401f85aa1482008c005061a00c2007c30106060122005c0071a8a001400582d5012209da005c00505aa003c00392431a8a024c0058011219e452c2d1828d0a090046023800f85aa012c019800904ee29fc049879300d215cc12390cf1e4e0b5427d85bd0cfe1b3c33d801f0081002e3a5800f0dea002c04a400f85aa433c2b985a30021)) (q (ReplayFast.packedGroup 3 0x14c04c80091a6a0b0412740038022043c04280018e9a0004135800104f2014c001800106be00e406780070022275c4e289d50822056c03988731385000e0008279021e00040088003002e2754182800b13ae1cd423987b71076003c01589c2801f00444ea830513ae19a40be873508e61edc41d87b9102e1ed44178377139e004c00783bb00e5004e00889d513ae1cd4189800f00e61dbc60189d107ee1c5a005c00100222754182810f00a60d843a0847302fa1edc41d800b00261c5c335800f10e601ca009c01113aa21cc2bf89cd00262742005c9d5060a1d0423987b30f4a0d844e2800b067e270c1428014802f) (ReplayFast.packedGroup 0 0x19000a0034001810f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26279 : (runProg 6 (evenMask 217) (s26279,get4 s26279 0) p26279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h72 h76 h88 h90 h96 h102 h108 h110 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7716 u118 118),(R u1 Z3 1)⟩,⟨Z1046,(R Z4842 u72 72),Z1046,Z1046⟩,⟨(R u38 Z1925 38),(R Z5548 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z2699 116),(R Z6698 u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4028 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1205 24),Z5090,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2073,Z5857,Z2073,Z2073⟩,⟨Z3005,Z7047,Z3005,Z3005⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4396 u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u32 Z1405 32),Z5274,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2241,(R Z6163 u118 118),Z2241,Z2241⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7222 u108 108),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4758 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2505 u108 108),Z6502,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3495,(R Z7472 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7752 u118 118),(R u65 Z31 65)⟩,⟨Z1076,(R Z4878 u72 72),Z1076,Z1076⟩,⟨(R u38 Z1941 38),(R Z5585 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2815 63),Z6916,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4144,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,Z5188,Z1289,Z1289⟩,⟨Z2116,Z5915,Z2116,Z2116⟩,⟨(R u127 Z3056 127),Z7107,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1470 u31 31),Z5309,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2317,(R Z6218 u110 110),Z2317,Z2317⟩,⟨(R u127 Z3252 127),(R Z7246 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z885,(R Z4780 u72 72),Z885,Z885⟩,⟨Z1770,Z5439,Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z6550 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3579,Z7596,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R (R Z7787 u108 108) u110 110),(R u65 Z69 65)⟩,⟨Z1107,(R Z4895 u72 72),Z1107,Z1107⟩,⟨Z2016,Z5775,Z2016,Z2016⟩,⟨(R u116 Z2902 116),Z6992,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,Z5210,Z1305,Z1305⟩,⟨Z2145,Z6078,Z2145,Z2145⟩,⟨(R u116 Z3108 116),Z7145,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z711,Z4652,Z711,Z711⟩,⟨(R u32 Z1501 32),(R Z5328 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2355,(R Z6278 u110 110),Z2355,Z2355⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7268 u110 110),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z940,(R (R Z4799 u72 72) u90 90),Z940,Z940⟩,⟨Z1814,Z5483,Z1814,Z1814⟩,⟨(R u113 Z2577 113),(R Z6586 u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3633,Z7642,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z3978 u72 72),(R Z7832 u118 118),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1177 u88 88),Z5071,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2038,Z5825,Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z7015,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z4322,Z492,Z492⟩,⟨Z1371,(R Z5231 u90 90),Z1371,Z1371⟩,⟨(R (R Z2183 u108 108) u110 110),Z6126,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u127 Z3166 127),(R Z7169 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4698,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1535,Z5380,Z1535,Z1535⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6422,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,Z7342,Z3395,Z3395⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4819 u72 72) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5504,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2682 116),(R Z6639 u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3683,(R Z7674 u110 110),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R Z7729 u110 110),(R u65 Z19 65)⟩,⟨Z1053,(R Z4847 u72 72),Z1053,Z1053⟩,⟨(R u38 Z1929 38),(R Z5564 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2719 49),(R Z6899 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z281,(R Z4036 u72 72),Z281,Z281⟩,⟨Z1256,Z5101,Z1256,Z1256⟩,⟨(R Z2081 u72 72),Z5861,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z3014 u90 90),Z7058,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4414 u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R Z1418 u12 12),Z5292,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2247,Z6186,Z2247,Z2247⟩,⟨(R u63 Z3234 63),Z7228,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4765 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5421 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6519 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3514,Z7571,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R Z7757 u118 118),(R u1 Z41 1)⟩,⟨(R u24 Z1080 24),(R Z4882 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6941 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4172,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1293,Z5195,Z1293,Z1293⟩,⟨Z2125,Z6038,Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z7113 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4572,Z669,Z669⟩,⟨Z1480,(R Z5313 u90 90),Z1480,Z1480⟩,⟨Z2339,Z6234,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7250,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z889,(R Z4784 u72 72),Z889,Z889⟩,⟨Z1787,Z5447,Z1787,Z1787⟩,⟨Z2541,(R Z6556 u110 110),Z2541,Z2541⟩,⟨Z3593,(R Z7608 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R Z7801 u118 118),(R u1 Z104 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4901 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2025,Z5779,Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R Z6996 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4276,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1310,Z5217,Z1310,Z1310⟩,⟨Z2149,(R Z6087 u110 110),Z2149,Z2149⟩,⟨Z3124,(R Z7153 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z720 u110 110),Z4664,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1506,(R Z5339 u90 90),Z1506,Z1506⟩,⟨(R u38 Z2359 38),Z6290,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),(R Z7276 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z951,(R Z4805 u72 72),Z951,Z951⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6604,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3642,(R Z7647 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,(R Z3990 u72 72),(R Z7839 u110 110),Z194⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5075,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u38 Z2042 38),Z5832,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2978,(R Z7023 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R Z510 u90 90),Z4344,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1382,Z5237,Z1382,Z1382⟩,⟨(R Z2187 u110 110),Z6134,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3195,Z7191,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4710,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5398,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6442 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3420,(R Z7360 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4824 u72 72) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5508,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2687 116),Z6651,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3697,(R (R Z7683 u110 110) u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7741,(R u65 Z23 65)⟩,⟨Z1063,(R Z4862 u72 72),Z1063,Z1063⟩,⟨(R u38 Z1933 38),(R Z5573 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2744 113),Z6905,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4044 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1274,Z5135,Z1274,Z1274⟩,⟨Z2104,Z5865,Z2104,Z2104⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4444,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5297,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2254,Z6198,Z2254,Z2254⟩,⟨(R u63 Z3239 63),(R Z7233 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4769 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1736,(R Z5427 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3553,(R Z7584 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R Z7762 u108 108),(R u1 Z45 1)⟩,⟨(R u24 Z1087 24),(R Z4887 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2002,Z5704,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨Z1297,Z5201,Z1297,Z1297⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨Z3087,Z7129,Z3087,Z3087⟩⟩,⟨⟨Z694,Z4584,Z694,Z694⟩,⟨Z1491,Z5319,Z1491,Z1491⟩,⟨(R Z2344 u110 110),Z6254,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3263 127),(R Z7255 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4789 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1796,Z5452,Z1796,Z1796⟩,⟨(R u49 Z2549 49),Z6566,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,Z7617,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R (R Z7813 u110 110) u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5058,Z1129,Z1129⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R u113 Z2940 113),Z7001,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4302,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1344,Z5221,Z1344,Z1344⟩,⟨Z2153,(R Z6096 u118 118),Z2153,Z2153⟩,⟨(R u127 Z3151 127),(R Z7158 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4678,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1512 32),Z5351,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u38 Z2363 38),Z6311,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3296 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z965,(R Z4809 u72 72),Z965,Z965⟩,⟨(R Z1840 u4 4),Z5495,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2633 113),(R Z6615 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3652,(R Z7658 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3998 u72 72),(R (R Z7848 u108 108) u118 118),(R u65 Z221 65)⟩,⟨(R u24 Z1192 24),Z5081,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u38 Z2046 38),Z5839,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2987,(R (R Z7032 u110 110) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4356,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5245,Z1392,Z1392⟩,⟨Z2212,Z6142,Z2212,Z2212⟩,⟨Z3200,(R Z7197 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),Z4722,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5404,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z6455,Z2454,Z2454⟩,⟨Z3458,(R (R Z7388 u108 108) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u116 Z1011 116),(R Z4832 u72 72),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1911,(R Z5520 u90 90),Z1911,Z1911⟩,⟨(R u116 Z2691 116),(R (R Z6674 u108 108) u110 110),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3716,(R Z7695 u118 118),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7746 u118 118),(R u65 Z27 65)⟩,⟨Z1071,(R Z4866 u72 72),Z1071,Z1071⟩,⟨(R u38 Z1937 38),(R Z5580 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2773 38),Z6909,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z300,Z4124,Z300,Z300⟩,⟨(R Z1283 u90 90),Z5153,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2110,Z5872,Z2110,Z2110⟩,⟨(R u127 Z3045 127),Z7101,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4468,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,Z5303,Z1464,Z1464⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z7240,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4776 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1761 u102 102),Z5431,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2531 113),Z6542,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3566,Z7590,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R Z7774 u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1091 24),(R Z4891 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2009,Z5769,Z2009,Z2009⟩,⟨Z2859,(R Z6980 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z4240,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,Z5206,Z1301,Z1301⟩,⟨Z2140,Z6070,Z2140,Z2140⟩,⟨(R Z3096 u52 52),(R Z7133 u110 110),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z703,Z4630,Z703,Z703⟩,⟨Z1496,Z5324,Z1496,Z1496⟩,⟨Z2351,Z6266,Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z7263 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z917,(R Z4795 u72 72),Z917,Z917⟩,⟨Z1808,Z5469,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6575,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3618,(R (R Z7628 u110 110) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R (R Z7825 u108 108) u118 118),(R u65 Z129 65)⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨(R u38 Z2034 38),Z5819,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2952 113),Z7010,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z484,(R Z4314 u90 90),Z484,Z484⟩,⟨(R Z1363 u31 31),(R Z5227 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2170,Z6106,Z2170,Z2170⟩,⟨(R u127 Z3162 127),(R (R Z7163 u108 108) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 Z1516 32),Z5375,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2367,(R Z6342 u118 118),Z2367,Z2367⟩,⟨Z3318,(R Z7292 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z970,(R (R Z4813 u72 72) u90 90),Z970,Z970⟩,⟨(R u116 Z1847 116),Z5499,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2678 116),(R Z6624 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3661,(R Z7668 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4018 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5085,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2050,Z5848,Z2050,Z2050⟩,⟨Z2994,Z7042,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1396,Z5269,Z1396,Z1396⟩,⟨(R Z2236 u108 108),(R Z6151 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7217,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z758,(R Z4752 u72 72),Z758,Z758⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5412,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2479,Z6490,Z2479,Z2479⟩,⟨Z3488,Z7445,Z3488,Z3488⟩⟩,⟨⟨Z1025,(R Z4836 u72 72),Z1025,Z1025⟩,⟨(R Z1918 u102 102),(R Z5531 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2695 116),(R Z6686 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3724,(R Z7708 u110 110),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7717,(R u1 Z5 1)⟩,⟨Z1048,(R Z4843 u72 72),Z1048,Z1048⟩,⟨(R u38 Z1926 38),(R Z5549 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2700,(R Z6699 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z247,(R Z4030 u72 72),Z247,Z247⟩,⟨Z1235,Z5092,Z1235,Z1235⟩,⟨(R (R Z2078 u72 72) u102 102),Z5858,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3008,(R Z7048 u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z594 76),(R Z4400 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 Z1407 32),Z5275,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2243,Z6166,Z2243,Z2243⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7223 u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4760 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5417,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),Z6510,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R (R Z7479 u108 108) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,Z7753,(R u65 Z32 65)⟩,⟨(R u24 Z1077 24),(R Z4879 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z1942 38),(R Z5586 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2826 63),Z6925,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4152,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z5189,Z1290,Z1290⟩,⟨Z2119,(R Z5935 u108 108),Z2119,Z2119⟩,⟨(R u127 Z3057 127),Z7108,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4512,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1471 u31 31),Z5310,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2318,(R Z6226 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z7247,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z886,(R Z4781 u72 72),Z886,Z886⟩,⟨Z1771,Z5440,Z1771,Z1771⟩,⟨(R u113 Z2537 113),(R Z6551 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,Z7598,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z7796 u118 118),(R u65 Z70 65)⟩,⟨Z1108,(R Z4898 u72 72),Z1108,Z1108⟩,⟨Z2019,Z5776,Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u118 118),Z6993,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1306,Z5212,Z1306,Z1306⟩,⟨Z2146,(R Z6082 u108 108),Z2146,Z2146⟩,⟨(R u116 Z3112 116),(R Z7148 u110 110),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z714,Z4656,Z714,Z714⟩,⟨(R u32 Z1502 32),(R Z5333 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u38 Z2356 38),(R Z6279 u110 110),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7270 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z941,(R Z4800 u72 72),Z941,Z941⟩,⟨Z1815,Z5484,Z1815,Z1815⟩,⟨Z2594,(R Z6587 u110 110),Z2594,Z2594⟩,⟨Z3637,Z7644,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z3982 u72 72),(R (R Z7833 u108 108) u110 110),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1179 u88 88),Z5072,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2039,Z5828,Z2039,Z2039⟩,⟨Z2961,(R Z7018 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z496 76),Z4324,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1375,(R Z5232 u90 90),Z1375,Z1375⟩,⟨(R (R Z2184 u108 108) u110 110),Z6127,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3175,(R Z7172 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4700,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1536,Z5393,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6430 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,Z7346,Z3412,Z3412⟩⟩,⟨⟨(R (R Z994 u4 4) u52 52),(R (R Z4820 u72 72) u90 90),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨(R u116 Z1856 116),Z5505,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2684 116),(R Z6640 u110 110),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3684,(R (R Z7678 u108 108) u110 110),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,Z7733,(R u65 Z20 65)⟩,⟨Z1057,(R Z4848 u72 72),Z1057,Z1057⟩,⟨(R u38 Z1930 38),(R Z5566 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z290,(R Z4038 u72 72),Z290,Z290⟩,⟨Z1259,(R Z5103 u90 90),Z1259,Z1259⟩,⟨(R (R Z2082 u72 72) u102 102),Z5862,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z3015 u90 90),(R Z7063 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4416 u90 90),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u76 Z1428 76),Z5294,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2248,Z6190,Z2248,Z2248⟩,⟨(R u63 Z3235 63),Z7229,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4766 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1712,(R Z5423 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6520 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7573 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7758,(R u1 Z42 1)⟩,⟨Z1082,(R Z4883 u72 72),Z1082,Z1082⟩,⟨Z1998,Z5692,Z1998,Z1998⟩,⟨(R u127 Z2841 127),(R Z6944 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4176,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1294,Z5196,Z1294,Z1294⟩,⟨Z2133,Z6042,Z2133,Z2133⟩,⟨Z3068,Z7117,Z3068,Z3068⟩⟩,⟨⟨Z671,Z4574,Z671,Z671⟩,⟨Z1481,Z5314,Z1481,Z1481⟩,⟨Z2340,Z6242,Z2340,Z2340⟩,⟨(R u127 Z3259 127),Z7251,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z902,(R (R Z4785 u72 72) u90 90),Z902,Z902⟩,⟨Z1788,Z5448,Z1788,Z1788⟩,⟨(R u49 Z2546 49),(R Z6562 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3595,Z7611,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R Z7806 u118 118),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4902 u72 72),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2027,Z5780,Z2027,Z2027⟩,⟨(R u49 Z2927 49),(R Z6997 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,Z4288,Z455,Z455⟩,⟨Z1311,Z5218,Z1311,Z1311⟩,⟨Z2150,(R Z6088 u110 110),Z2150,Z2150⟩,⟨(R u63 Z3127 63),(R Z7154 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4668,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1507,Z5345,Z1507,Z1507⟩,⟨Z2360,Z6298,Z2360,Z2360⟩,⟨(R u127 Z3292 127),Z7277,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z952,(R Z4806 u72 72),Z952,Z952⟩,⟨Z1820,Z5490,Z1820,Z1820⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6610 u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3644,(R Z7648 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3992 u72 72),(R Z7842 u118 118),(R u1 Z200 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5076,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u38 Z2043 38),Z5833,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2981,(R Z7025 u118 118),Z2981,Z2981⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨(R (R Z2188 u108 108) u110 110),Z6135,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3196,Z7192,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4712,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5399,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6446,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,Z7370,Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1005 116),(R (R Z4825 u72 72) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1871,(R Z5509 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2688 116),(R Z6654 u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3699,Z7689,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7742,(R u65 Z24 65)⟩,⟨Z1064,(R Z4863 u72 72),Z1064,Z1064⟩,⟨(R u38 Z1934 38),(R Z5574 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2745 113),Z6906,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4046 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1277,Z5137,Z1277,Z1277⟩,⟨Z2105,Z5866,Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z7097,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4448,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5299,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2256,Z6199,Z2256,Z2256⟩,⟨(R u63 Z3241 63),(R Z7236 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4770 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1753,(R Z5428 u90 90),Z1753,Z1753⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3560,Z7587,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3849,(R (R Z7764 u110 110) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1088 24),(R Z4888 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2004,Z5763,Z2004,Z2004⟩,⟨(R u127 Z2850 127),Z6974,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4228,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,Z5202,Z1298,Z1298⟩,⟨Z2137,Z6062,Z2137,Z2137⟩,⟨(R Z3093 u52 52),Z7130,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z695,Z4588,Z695,Z695⟩,⟨Z1492,Z5320,Z1492,Z1492⟩,⟨(R Z2345 u110 110),Z6255,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3264,Z7256,Z3264,Z3264⟩⟩,⟨⟨Z913,(R Z4791 u72 72),Z913,Z913⟩,⟨Z1797,Z5466,Z1797,Z1797⟩,⟨(R u49 Z2550 49),Z6567,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3614,(R (R Z7623 u108 108) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7814 u110 110),(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),(R Z5059 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z2031 38),Z5785,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2943 113),Z7002,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4304,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1355,(R Z5222 u90 90),Z1355,Z1355⟩,⟨Z2154,Z6098,Z2154,Z2154⟩,⟨(R u127 Z3152 127),(R Z7159 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1513 32),Z5360,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2364,Z6315,Z2364,Z2364⟩,⟨(R u127 Z3298 127),(R Z7286 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z966,(R Z4810 u72 72),Z966,Z966⟩,⟨(R (R Z1843 u4 4) u52 52),Z5496,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u113 Z2634 113),(R Z6616 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3654,Z7660,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4000 u72 72),(R (R Z7851 u110 110) u118 118),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5082,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨Z2989,(R Z7036 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4358,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,Z5248,Z1393,Z1393⟩,⟨Z2214,Z6143,Z2214,Z2214⟩,⟨Z3201,(R Z7200 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),Z4728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5405,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2476,Z6459,Z2476,Z2476⟩,⟨Z3460,Z7422,Z3460,Z3460⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R Z4833 u72 72),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1912,(R Z5525 u90 90),Z1912,Z1912⟩,⟨(R u116 Z2692 116),(R (R Z6675 u108 108) u110 110),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3719,Z7696,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z7747,(R u65 Z28 65)⟩,⟨Z1072,(R Z4867 u72 72),Z1072,Z1072⟩,⟨(R u38 Z1938 38),(R Z5582 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2775,Z6910,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),Z5179,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2112,Z5883,Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R Z7102 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4488,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,Z5306,Z1465,Z1465⟩,⟨Z2303,Z6207,Z2303,Z2303⟩,⟨(R u127 Z3249 127),Z7241,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4777 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨(R u113 Z2532 113),Z6543,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3572,(R Z7592 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R Z7777 u108 108),(R u65 Z66 65)⟩,⟨(R u24 Z1092 24),(R Z4892 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2010,Z5770,Z2010,Z2010⟩,⟨(R u24 Z2875 24),Z6982,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4242,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2141,Z6072,Z2141,Z2141⟩,⟨(R Z3097 u52 52),(R Z7135 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z705,Z4634,Z705,Z705⟩,⟨Z1497,Z5325,Z1497,Z1497⟩,⟨Z2352,Z6270,Z2352,Z2352⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7264,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z922,(R Z4796 u72 72),Z922,Z922⟩,⟨Z1809,Z5470,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6579,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3619,(R Z7629 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7826 u108 108),(R u65 Z130 65)⟩,⟨Z1168,Z5068,Z1168,Z1168⟩,⟨Z2035,Z5820,Z2035,Z2035⟩,⟨(R u113 Z2953 113),(R Z7011 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4316 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1364 u31 31),(R Z5228 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨(R u127 Z3163 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4692,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1519,Z5376,Z1519,Z1519⟩,⟨(R u38 Z2368 38),Z6406,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3320,Z7320,Z3320,Z3320⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4814 u72 72) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u68 Z1848 68),Z5500,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2679 116),Z6631,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3665,(R Z7671 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4022 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5086,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2061,Z5853,Z2061,Z2061⟩,⟨Z2997,Z7043,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z555 79),Z4366,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1398,Z5270,Z1398,Z1398⟩,⟨(R Z2237 u108 108),(R Z6154 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3225 u118 118),Z7218,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4753 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5413,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6494,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3489,Z7446,Z3489,Z3489⟩⟩,⟨⟨Z1037,(R Z4837 u72 72),Z1037,Z1037⟩,⟨(R Z1919 u102 102),(R Z5543 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2696 116),(R (R Z6694 u110 110) u118 118),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3725,(R Z7710 u118 118),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R (R Z7723 u108 108) u110 110),(R u1 Z9 1)⟩,⟨Z1051,(R Z4845 u72 72),Z1051,Z1051⟩,⟨(R u38 Z1927 38),(R Z5561 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2706 49),(R Z6710 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z261,(R Z4032 u72 72),Z261,Z261⟩,⟨Z1236,Z5099,Z1236,Z1236⟩,⟨(R (R Z2079 u72 72) u102 102),Z5859,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z3012,Z7052,Z3012,Z3012⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4404 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1409,Z5276,Z1409,Z1409⟩,⟨Z2244,Z6170,Z2244,Z2244⟩,⟨(R u63 Z3232 63),Z7226,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4762 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6514 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R (R Z7481 u108 108) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R Z7754 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1078 24),(R Z4880 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z1943 38),Z5636,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2834 127),Z6936,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4164,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,Z5193,Z1291,Z1291⟩,⟨Z2121,Z6030,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7111,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4564,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,Z5311,Z1478,Z1478⟩,⟨Z2319,(R Z6227 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z7248,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z887,(R Z4782 u72 72),Z887,Z887⟩,⟨Z1772,Z5441,Z1772,Z1772⟩,⟨(R u113 Z2538 113),(R Z6554 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R Z7600 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7798 u108 108),(R u65 Z71 65)⟩,⟨Z1110,(R Z4899 u72 72),Z1110,Z1110⟩,⟨Z2022,Z5777,Z2022,Z2022⟩,⟨Z2912,Z6994,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z4256,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z5215,Z1307,Z1307⟩,⟨Z2147,(R Z6083 u108 108),Z2147,Z2147⟩,⟨(R u116 Z3115 116),(R Z7150 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z718,Z4658,Z718,Z718⟩,⟨(R u32 Z1503 32),(R Z5337 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u38 Z2357 38),(R Z6286 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7273 u108 108),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z948,(R Z4801 u72 72),Z948,Z948⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6594 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,Z7645,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z3986 u72 72),(R (R Z7835 u108 108) u118 118),(R u76 (R u68 Z187 68) 76)⟩,⟨(R Z1180 u88 88),Z5073,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2040,Z5829,Z2040,Z2040⟩,⟨Z2965,(R Z7020 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z498 76),Z4330,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1376,(R Z5233 u90 90),Z1376,Z1376⟩,⟨(R (R Z2185 u108 108) u110 110),Z6130,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3177,Z7177,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4704,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1546,Z5394,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6434 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,Z7355,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4822 u72 72) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z5506,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2685 116),(R Z6647 u118 118),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3686,(R (R Z7680 u108 108) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7734,(R u65 Z21 65)⟩,⟨Z1058,(R Z4860 u72 72),Z1058,Z1058⟩,⟨(R u38 Z1931 38),(R Z5568 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2739 113),Z6901,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4040 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1260,(R Z5113 u90 90),Z1260,Z1260⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R Z3016 u90 90),Z7067,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4419 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1429,Z5295,Z1429,Z1429⟩,⟨Z2250,Z6194,Z2250,Z2250⟩,⟨(R u63 Z3237 63),Z7230,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1723 38),(R Z5424 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2525 113),(R Z6526 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3519,Z7577,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R (R Z7759 u108 108) u110 110),(R u1 Z43 1)⟩,⟨Z1083,(R Z4885 u72 72),Z1083,Z1083⟩,⟨Z1999,Z5694,Z1999,Z1999⟩,⟨(R u127 Z2846 127),(R Z6969 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4184,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1295,Z5198,Z1295,Z1295⟩,⟨Z2134,Z6050,Z2134,Z2134⟩,⟨Z3071,Z7121,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4576,Z683,Z683⟩,⟨Z1482,Z5315,Z1482,Z1482⟩,⟨(R Z2342 u110 110),Z6246,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3260 127),(R Z7252 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z903,(R Z4786 u72 72),Z903,Z903⟩,⟨Z1789,Z5450,Z1789,Z1789⟩,⟨(R u49 Z2547 49),(R Z6563 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3596,(R Z7613 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R (R Z7808 u108 108) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4903 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2028,Z5781,Z2028,Z2028⟩,⟨(R u49 Z2930 49),(R Z6999 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z4298,Z459,Z459⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨Z2151,(R Z6094 u118 118),Z2151,Z2151⟩,⟨(R u63 Z3128 63),(R Z7156 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z722 u110 110),Z4672,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1510,Z5349,Z1510,Z1510⟩,⟨Z2361,Z6306,Z2361,Z2361⟩,⟨(R u127 Z3293 127),(R Z7278 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z960,(R Z4807 u72 72),Z960,Z960⟩,⟨Z1823,Z5491,Z1823,Z1823⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6611 u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3645,(R Z7650 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3994 u72 72) u90 90),(R (R (R Z7844 u108 108) u110 110) u118 118),(R u1 Z211 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5078,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u38 Z2044 38),Z5835,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2984,(R (R Z7027 u108 108) u110 110),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z531 15),Z4350,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2191,Z6138,Z2191,Z2191⟩,⟨Z3197,Z7193,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1550 u96 96),Z5400,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6450,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R Z7378 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R Z4828 u72 72),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u38 Z1873 38),(R Z5514 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 Z2689 116),(R Z6659 u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3703,Z7690,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7743 u108 108),(R u65 Z25 65)⟩,⟨Z1069,(R Z4864 u72 72),Z1069,Z1069⟩,⟨(R u38 Z1935 38),(R Z5577 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2750 u118 118),Z6907,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4048 u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1280,Z5150,Z1280,Z1280⟩,⟨Z2107,Z5868,Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z7098,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4456,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2259,Z6202,Z2259,Z2259⟩,⟨(R u63 Z3242 63),Z7237,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4772 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1759 u102 102),(R Z5429 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3563,Z7588,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R Z7765 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1089 24),(R Z4889 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2006,Z5764,Z2006,Z2006⟩,⟨(R u127 Z2852 127),Z6975,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4232,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1299,Z5204,Z1299,Z1299⟩,⟨Z2138,Z6063,Z2138,Z2138⟩,⟨Z3094,Z7131,Z3094,Z3094⟩⟩,⟨⟨Z697,Z4624,Z697,Z697⟩,⟨Z1493,Z5321,Z1493,Z1493⟩,⟨Z2347,Z6258,Z2347,Z2347⟩,⟨(R u63 Z3265 63),Z7258,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4792 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u49 Z2551 49),Z6570,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,(R (R Z7625 u108 108) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7817 u118 118),(R u65 Z127 65)⟩,⟨Z1141,Z5063,Z1141,Z1141⟩,⟨(R u38 Z2032 38),Z5788,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2946 113),(R Z7007 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4310,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1356,(R Z5223 u90 90),Z1356,Z1356⟩,⟨Z2155,Z6099,Z2155,Z2155⟩,⟨(R u127 Z3153 127),(R Z7161 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4682,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1514 32),Z5362,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u38 Z2365 38),Z6326,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3316 u96 96),(R (R Z7288 u110 110) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z967,(R Z4811 u72 72),Z967,Z967⟩,⟨(R (R Z1844 u4 4) u52 52),Z5497,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u113 Z2635 113),(R Z6622 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3656,(R Z7663 u110 110),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4002 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5083,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2048,Z5841,Z2048,Z2048⟩,⟨Z2990,Z7040,Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4360,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,Z5254,Z1394,Z1394⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨Z3210,Z7215,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),Z4732,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5406,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2477,Z6466,Z2477,Z2477⟩,⟨Z3463,Z7437,Z3463,Z3463⟩⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R Z4834 u72 72),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1913,(R Z5528 u90 90),Z1913,Z1913⟩,⟨(R u116 Z2693 116),(R (R Z6682 u108 108) u118 118),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3721,Z7704,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7749 u108 108),(R u65 Z29 65)⟩,⟨Z1074,(R Z4876 u72 72),Z1074,Z1074⟩,⟨(R u38 Z1939 38),(R Z5583 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2806,(R Z6912 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),(R Z4136 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),Z5183,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2113,Z5903,Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R Z7105 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4492,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1468 u31 31),Z5307,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2304,Z6210,Z2304,Z2304⟩,⟨(R u127 Z3250 127),(R Z7243 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z864,(R Z4778 u72 72),Z864,Z864⟩,⟨(R Z1763 u102 102),Z5436,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),Z6546,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3575,(R Z7593 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7780 u118 118),(R u65 Z67 65)⟩,⟨Z1094,(R Z4893 u72 72),Z1094,Z1094⟩,⟨Z2013,Z5772,Z2013,Z2013⟩,⟨(R Z2880 u52 52),Z6984,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4246,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1303,(R Z5208 u90 90),Z1303,Z1303⟩,⟨Z2142,Z6075,Z2142,Z2142⟩,⟨(R u116 Z3099 116),Z7136,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z708,Z4636,Z708,Z708⟩,⟨Z1499,Z5326,Z1499,Z1499⟩,⟨(R u38 Z2353 38),(R Z6274 u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3269 63),Z7265,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z934,(R Z4797 u72 72),Z934,Z934⟩,⟨Z1812,Z5471,Z1812,Z1812⟩,⟨(R u113 Z2575 113),(R Z6582 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R Z7632 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3885,(R (R Z7828 u110 110) u118 118),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1171,Z5069,Z1171,Z1171⟩,⟨Z2036,Z5823,Z2036,Z2036⟩,⟨(R u113 Z2955 113),(R Z7012 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4318,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1366 u31 31),(R Z5229 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2172,Z6118,Z2172,Z2172⟩,⟨(R u127 Z3164 127),(R Z7166 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4694,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1525,Z5378,Z1525,Z1525⟩,⟨Z2371,Z6407,Z2371,Z2371⟩,⟨Z3324,Z7331,Z3324,Z3324⟩⟩,⟨⟨Z972,(R (R Z4816 u72 72) u90 90),Z972,Z972⟩,⟨(R u116 Z1850 116),Z5501,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2680 116),(R Z6634 u108 108),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3670,Z7672,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4024 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1201 24),Z5087,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2062,Z5854,Z2062,Z2062⟩,⟨Z3002,Z7044,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4368,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1399 32),Z5271,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2238 u108 108),(R Z6155 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3226 u110 110),Z7220,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4754 u72 72) u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6495,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3491,(R Z7451 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z1038,(R Z4839 u72 72),Z1038,Z1038⟩,⟨(R Z1920 u102 102),(R Z5544 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2697 116),(R (R Z6695 u110 110) u118 118),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3726,Z7711,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R (R Z7728 u110 110) u118 118),(R u1 Z18 1)⟩,⟨Z1052,(R Z4846 u72 72),Z1052,Z1052⟩,⟨(R u38 Z1928 38),(R Z5562 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2707 49),(R Z6711 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4034 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1248,Z5100,Z1248,Z1248⟩,⟨(R (R Z2080 u72 72) u102 102),Z5860,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z3013 u90 90),Z7056,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4408 u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u32 Z1412 32),Z5288,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2245,Z6174,Z2245,Z2245⟩,⟨(R u63 Z3233 63),Z7227,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4764 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6518 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,Z7567,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7755 u110 110),Z35⟩,⟨(R u24 Z1079 24),(R Z4881 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z1944 38),Z5639,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2837 127),Z6937,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4168,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R Z5194 u90 90),Z1292,Z1292⟩,⟨Z2122,Z6034,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z7112,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4568,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1479,Z5312,Z1479,Z1479⟩,⟨Z2338,Z6230,Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z7249,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z888,(R Z4783 u72 72),Z888,Z888⟩,⟨Z1786,Z5442,Z1786,Z1786⟩,⟨(R u113 Z2540 113),(R Z6555 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7799 u110 110),Z88⟩,⟨Z1119,(R Z4900 u72 72),Z1119,Z1119⟩,⟨Z2024,Z5778,Z2024,Z2024⟩,⟨(R u49 Z2920 49),Z6995,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4274,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1308,Z5216,Z1308,Z1308⟩,⟨Z2148,(R Z6086 u110 110),Z2148,Z2148⟩,⟨(R Z3120 u108 108),Z7151,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z719 u110 110),Z4660,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u32 Z1504 32),(R Z5338 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2358,(R Z6287 u118 118),Z2358,Z2358⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7274 u110 110),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z949,(R Z4803 u72 72),Z949,Z949⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6595 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3641,Z7646,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z3988 u72 72),(R Z7836 u108 108),(R (R u68 Z190 68) u72 72)⟩,⟨Z1181,(R Z5074 u90 90),Z1181,Z1181⟩,⟨(R u38 Z2041 38),Z5831,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2977,Z7021,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z500 76),Z4332,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1381,(R Z5234 u90 90),Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z6131,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,Z7181,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4708,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5397,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6435 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z7357 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u116 Z1000 116),(R (R Z4823 u72 72) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5507,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2686 116),(R Z6648 u118 118),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3688,(R Z7681 u108 108),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7739 u118 118),(R u65 Z22 65)⟩,⟨Z1059,(R Z4861 u72 72),Z1059,Z1059⟩,⟨(R u38 Z1932 38),(R Z5571 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2743 113),Z6902,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4042 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1273,(R Z5114 u90 90),Z1273,Z1273⟩,⟨Z2084,Z5864,Z2084,Z2084⟩,⟨(R Z3017 u90 90),Z7081,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z618,(R Z4420 u90 90),Z618,Z618⟩,⟨(R u76 Z1430 76),Z5296,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2253,Z6195,Z2253,Z2253⟩,⟨(R u63 Z3238 63),Z7231,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4768 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1724 38),(R Z5425 u90 90),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2526 113),Z6530,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R (R Z7761 u108 108) u118 118),(R u1 Z44 1)⟩,⟨Z1086,(R Z4886 u72 72),Z1086,Z1086⟩,⟨Z2001,Z5701,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6970,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4188,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1296,Z5200,Z1296,Z1296⟩,⟨Z2135,Z6054,Z2135,Z2135⟩,⟨Z3075,Z7127,Z3075,Z3075⟩⟩,⟨⟨Z690,Z4578,Z690,Z690⟩,⟨Z1490,Z5317,Z1490,Z1490⟩,⟨(R Z2343 u110 110),Z6250,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3261 127),(R Z7253 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4787 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1791,Z5451,Z1791,Z1791⟩,⟨(R u49 Z2548 49),(R Z6564 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3602,(R Z7614 u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,(R (R Z7810 u108 108) u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5057,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2029,Z5783,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z7000,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,Z4300,Z478,Z478⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨Z2152,(R Z6095 u118 118),Z2152,Z2152⟩,⟨(R u63 Z3140 63),Z7157,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4676,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u32 Z1511 32),Z5350,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u38 Z2362 38),Z6310,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3295 127),(R (R Z7283 u108 108) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z961,(R Z4808 u72 72),Z961,Z961⟩,⟨Z1829,Z5492,Z1829,Z1829⟩,⟨(R u113 Z2632 113),(R Z6614 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3647,Z7653,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3996 u72 72) u90 90),(R (R Z7845 u108 108) u110 110),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5080,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u38 Z2045 38),Z5836,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2986,(R (R Z7029 u108 108) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4354,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5244,Z1390,Z1390⟩,⟨Z2192,Z6139,Z2192,Z2192⟩,⟨Z3198,Z7195,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5401,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6454,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z7381 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4831 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1897,(R Z5519 u90 90),Z1897,Z1897⟩,⟨(R u116 Z2690 116),Z6670,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3704,(R Z7693 u110 110),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7744 u110 110),(R u65 Z26 65)⟩,⟨Z1070,(R Z4865 u72 72),Z1070,Z1070⟩,⟨(R u38 Z1936 38),(R Z5579 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2767 38),Z6908,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4122,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1282 u90 90),Z5151,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2108,Z5871,Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z7100,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4458,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5302,Z1452,Z1452⟩,⟨(R Z2264 u12 12),Z6203,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7238,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4774 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1760 u102 102),(R Z5430 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R Z7768 u118 118),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1090 24),(R Z4890 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2007,Z5768,Z2007,Z2007⟩,⟨Z2855,(R Z6978 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z4238,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1300,Z5205,Z1300,Z1300⟩,⟨Z2139,Z6064,Z2139,Z2139⟩,⟨(R Z3095 u52 52),(R Z7132 u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨Z1494,Z5323,Z1494,Z1494⟩,⟨(R u38 Z2350 38),Z6259,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3266 63),(R Z7260 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4793 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1800,Z5468,Z1800,Z1800⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6571,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3616,(R Z7626 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R (R Z7823 u108 108) u110 110),(R u65 Z128 65)⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨(R u38 Z2033 38),Z5818,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2947 113),Z7009,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4312,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1362 u31 31),(R Z5225 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2156,Z6102,Z2156,Z2156⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4684,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1515 32),Z5374,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u38 Z2366 38),(R Z6330 u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3317,(R Z7289 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z969,(R Z4812 u72 72),Z969,Z969⟩,⟨Z1845,Z5498,Z1845,Z1845⟩,⟨(R u113 Z2636 113),(R Z6623 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3660,(R Z7665 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4010 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5084,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2049,Z5843,Z2049,Z2049⟩,⟨Z2992,Z7041,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1395 32),Z5256,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2231,(R Z6150 u108 108),Z2231,Z2231⟩,⟨Z3216,Z7216,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),(R Z4751 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5409,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2478,(R Z6486 u118 118),Z2478,Z2478⟩,⟨Z3465,(R Z7442 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1023,(R Z4835 u72 72),Z1023,Z1023⟩,⟨Z1917,(R Z5530 u90 90),Z1917,Z1917⟩,⟨(R u116 Z2694 116),(R (R Z6683 u108 108) u118 118),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3722,Z7705,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7750 u110 110),(R u65 Z30 65)⟩,⟨Z1075,(R Z4877 u72 72),Z1075,Z1075⟩,⟨(R u38 Z1940 38),(R Z5584 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2814 63),(R Z6915 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z5186,Z1287,Z1287⟩,⟨Z2115,Z5911,Z2115,Z2115⟩,⟨(R u127 Z3051 127),Z7106,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1469 u31 31),Z5308,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2315,(R Z6214 u108 108),Z2315,Z2315⟩,⟨(R u127 Z3251 127),(R Z7244 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z875,(R Z4779 u72 72),Z875,Z875⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z6547,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R Z7595 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,Z7781,(R u65 Z68 65)⟩,⟨Z1095,(R Z4894 u72 72),Z1095,Z1095⟩,⟨Z2015,Z5774,Z2015,Z2015⟩,⟨(R u116 Z2891 116),(R Z6990 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4248,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5209,Z1304,Z1304⟩,⟨Z2144,Z6076,Z2144,Z2144⟩,⟨(R u116 Z3106 116),Z7144,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z709,Z4638,Z709,Z709⟩,⟨Z1500,(R Z5327 u90 90),Z1500,Z1500⟩,⟨Z2354,(R Z6275 u108 108),Z2354,Z2354⟩,⟨(R u63 Z3270 63),(R Z7267 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z935,(R Z4798 u72 72),Z935,Z935⟩,⟨Z1813,Z5472,Z1813,Z1813⟩,⟨(R u113 Z2576 113),(R Z6583 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3632,Z7636,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3886,(R Z7829 u110 110),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1176 u88 88),Z5070,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2037,Z5824,Z2037,Z2037⟩,⟨(R u113 Z2956 113),(R Z7014 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4320,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1369,(R Z5230 u90 90),Z1369,Z1369⟩,⟨Z2182,Z6122,Z2182,Z2182⟩,⟨(R u127 Z3165 127),(R (R Z7168 u110 110) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4696,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1534,Z5379,Z1534,Z1534⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨Z3392,Z7336,Z3392,Z3392⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4818 u72 72) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u68 Z1851 68),Z5503,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2681 116),(R Z6635 u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3680,(R Z7673 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4026 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5088 u90 90),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2064,Z5855,Z2064,Z2064⟩,⟨Z3003,Z7046,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),(R Z4392 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1401 32),Z5273,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2240 u108 108),(R Z6162 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7221,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4756 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5415,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6498,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3493,(R Z7459 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1045,(R Z4841 u72 72),Z1045,Z1045⟩,⟨(R Z1922 u102 102),(R Z5547 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2698 116),(R (R Z6696 u110 110) u118 118),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3729,(R Z7714 u110 110),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26279 ok26279)
