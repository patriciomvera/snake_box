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
private def s31604 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 7748542335944778924082) (lf 90117)) (node (lf 3825541159) (lf 837765192095219728) (lf 3825541159) (lf 3825541159)) (node (lf 1477229061658452038) (lf 7896134300734210031662) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16175112361) (lf 122609505861712) (lf 16175112361) (lf 16175112361))) (node (node (lf 13624254603) (lf 3441023) (lf 7748542345840383574084) (lf 13624254603)) (node (lf 3154468903) (lf 1117012562409111568) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434513) (lf 9150485880549023481910) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 7748515293456293724172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237127) (lf 900814494413422636) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 8855220874082240544808) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 909832138022010900) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619436) (lf 7453367392674450538516) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 4094074909) (lf 1080958476085526572) (lf 4094074909) (lf 4094074909)) (node (lf 1827023) (lf 891817741525762098) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 891802892078989348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3359067) (lf 7748515317645549535288) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 119852807651344) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410416439435) (lf 8855419035764380090414) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 666609717912698892) (lf 7315742763) (lf 7315742763))) (node (node (lf 94567463469188) (lf 102265520603152) (lf 7748569368537659473990) (lf 94567463469188)) (node (lf 7583686673) (lf 6862963500321660567580) (lf 7583686673) (lf 7583686673)) (node (lf 123159329751240) (lf 9150593976835685220424) (lf 123159329751240) (lf 123159329751240)) (node (lf 1135043461982863572) (lf 936825694213242892) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 878304193596047406) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8855256902879259574312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1004403882979688484) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105595) (lf 9002947938064399990804) (lf 2105595) (lf 2105595))) (node (node (lf 270365) (lf 1117012567442522202) (lf 270365) (lf 270365)) (node (lf 1135011022429847708) (lf 7896161321232462676012) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925349) (lf 1004413779926663224) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 6789203551122010554406) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 9002947957855609290808) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 963872580610506768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495254455284219972) (lf 1116994970222805044) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16175194319) (lf 7674593209172499939340) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512728588) (lf 138551552344080) (lf 114356457766992) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 8264925057125391384604) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361361107) (lf 860277698176778252) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 7748371182666264117268) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477269) (lf 113262784528436) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622839) (lf 8265069178910537269288) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844702937114) (lf 1098983323445657636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067553) (lf 6936777502612443775012) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351717) (lf 1008892084880637968) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 927837185984856110) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 945860937725395004) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 7231952432688632627242) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 7674755365147364638780) (lf 13355901063)) (node (lf 7315234829) (lf 1008919572671741968) (lf 7315234829) (lf 7315234829)) (node (lf 113813078204559) (lf 1080980466318344244) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 7674674273965792755724) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 1116982328255512604) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 7379472340983537303592) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 1098983321835044876) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 801722103438393364) (lf 2056315) (lf 2056315))) (node (node (lf 10805813389) (lf 927851485340483656) (lf 10805813389) (lf 10805813389)) (node (lf 138001260109995) (lf 9298275998224501112872) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980385949) (lf 860290894329774122) (lf 16980385949) (lf 16980385949)) (node (lf 3187075) (lf 7305757420083579682852) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 1134999473395925008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 7379535394676855488558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023655) (lf 107764958199876) (lf 2023655) (lf 2023655)) (node (lf 3293509) (lf 7674674294856513683506) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 945853785531105330) (lf 155659)) (node (lf 11342766245) (lf 963865983540641808) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 7896161322331974303790) (lf 14027399367) (lf 14027399367)) (node (lf 16712081609) (lf 1098993770618060882) (lf 16712081609) (lf 16712081609))) (node (node (lf 13624369291) (lf 13086654499) (lf 7748569367438147846212) (lf 13624369291)) (node (lf 96218744414351) (lf 1117024657037197328) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096337) (lf 9150593966940080570422) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389300) (lf 7453376395475658784780) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 1008900885470511148) (lf 14429642899) (lf 14429642899)) (node (lf 11437233557518980268054) (lf 837761893560385576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48934106488855) (lf 1004418175557320724) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020102025498824900668) (lf 882786898073387028) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1826977) (lf 1008922877850550356) (lf 1826977) (lf 1826977)) (node (lf 8389107741) (lf 9150404810258172526636) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450596896) (lf 1004417078058942514) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440927) (lf 7748542328248197529636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7453376419664914595896) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 138546787024912) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173196812426) (lf 9298167915131978907694) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 6789140486433576091660) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 113262784528400) (lf 9002956972751445442630) (lf 1171471)) (node (lf 335889) (lf 7895981168451274506268) (lf 335889) (lf 335889)) (node (lf 131956429430984) (lf 8265105228598277226574) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023543) (lf 945832894810177548) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 954870335063883822) (lf 10537361555) (lf 10537361555)) (node (lf 1515577) (lf 7896044225443127574568) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 1004410480049553444) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105535) (lf 81371108933652) (lf 2105535) (lf 2105535))) (node (node (lf 794657) (lf 1135030264486920288) (lf 794657) (lf 794657)) (node (lf 1564847) (lf 8265105209906579554348) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 105015709204536) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 7231952430489609371686) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 1098979471933505592) (lf 13221666949)) (node (lf 4094009387) (lf 1135009369000722448) (lf 4094009387) (lf 4094009387)) (node (lf 61028331806791) (lf 963880277192015924) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 7748398199865981878284) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 107212853116956) (lf 1098993765584666706) (lf 5570453523)) (node (lf 837769598262853778) (lf 819740897712701468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605092909203) (lf 860285394758287372) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305946681) (lf 7231871355800711905300) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478020867438799962132) (lf 123158389325876) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064487979) (lf 8265096200508301541416) (lf 33539064487979) (lf 33539064487979)) (node (lf 14698569883) (lf 860288695038050342) (lf 14698569883) (lf 14698569883)) (node (lf 1056889) (lf 7748434241857140441124) (lf 1056889) (lf 1056889))) (node (node (lf 88255274414891845003001860) (lf 774711497837576208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 1080959575597154350) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 105015977803836) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 7305793452179133595690) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3539321) (lf 9002920938456868274236) (lf 1384581)) (node (lf 59927477723149) (lf 963886874261880848) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 1008923970718318644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 9002839847275296391180) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 783718705078321192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 8043555127638289121320) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 1004393986301149204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 7231952420594004721684) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684861589) (lf 981894680869027912) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150620029082) (lf 7379481350381815316524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266031145116) (lf 1004417077522071594) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3490055) (lf 846766897147379748) (lf 3490055) (lf 3490055))) (node (node (lf 127005338443943) (lf 837764092583575568) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 8264979110216524578862) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 936857586962661446) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 7674692309255023198258) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 7231970454783723536440) (lf 1204357)) (node (lf 12416524453) (lf 1116988373152940048) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 9150539919346505515054) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122824) (lf 134155384815704) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 24740957921293) (lf 107213658325008) (lf 945863679793578052) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 6420223628153316507676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750363153) (lf 8265069196502723313736) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 891789699281633292) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237141) (lf 1116987276527599660) (lf 1237141) (lf 1237141)) (node (lf 101717107957927) (lf 963862685005807656) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1098983322371915796) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050813) (lf 7674755343157132083220) (lf 17249050813) (lf 17249050813))) (node (node (lf 1826971) (lf 981902377450422358) (lf 1826971) (lf 1826971)) (node (lf 103916399599773) (lf 7600959372857044434988) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564843680) (lf 122607492595762) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195173) (lf 936838889694953508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 9002902921859335503928) (lf 4630618117)) (node (lf 129205167038635) (lf 963870381587218448) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436432397) (lf 837769590141796404) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 7453223273088327909388) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 119857706909712) (lf 936859779073704010) (lf 5301985295)) (node (lf 11216124825265393434640) (lf 9150359765465805717532) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102158438020456222141603906) (lf 9150666037728258162766) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 1098955282677858316) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 1080959579020197934) (lf 12550627475) (lf 12550627475)) (node (lf 8120639543) (lf 7896107275837910876200) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769417) (lf 936853736860024868) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056383) (lf 7674593222366639472676) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 774704900767711248) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8855446056262632734764) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1098983324787834936) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 882796792335859750) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9666409167489918418951) (lf 3482023) (lf 7674728343549600366652) (lf 9666409167489918418951)) (node (lf 59926403964965) (lf 981894675969933328) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 1117002666804314164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 7305712370893166362636) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 14161191059) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 8855274910680699322396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 882810539720867852) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130805) (lf 9002776801278559600660) (lf 16712130805) (lf 16712130805))) (node (node (lf 86322065875085) (lf 136352529055796) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104750433446281242) (lf 8265105207707556298792) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101288661) (lf 1004410480183771174) (lf 15101288661) (lf 15101288661)) (node (lf 17249050873) (lf 7231952429390097743908) (lf 17249050873) (lf 17249050873))) (node (node (lf 1026915284316102818) (lf 837761893560287248) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026937276495052932) (lf 7379517380278345973806) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 909834889686761540) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 882798991359115306) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3391869) (lf 103361341489212) (lf 1138699)) (node (lf 103915460010125) (lf 1135023662652096528) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 1135026961187029044) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 7674692288364302270476) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 963877533915988008) (lf 14295408787) (lf 14295408787)) (node (lf 64325255864341) (lf 9297933724652820332584) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916693) (lf 860288693830090772) (lf 14295916693) (lf 14295916693)) (node (lf 16846315707) (lf 9002839851673342902292) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 1117002671837872200) (lf 270359) (lf 270359)) (node (lf 4094124085) (lf 8264925065921484406828) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1098983323848310826) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7674728330355460833316) (lf 3178773) (lf 3178773))) (node (node (lf 6715398561535624495238) (lf 963864884028997648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 7822320302841473335342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081639) (lf 1099000917913403462) (lf 16712081639) (lf 16712081639)) (node (lf 3408201) (lf 7674728338052042227762) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 9002857885863061717048) (lf 1204359)) (node (lf 1400875) (lf 109955995041808) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 8855401021365870575662) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664419893416) (lf 7453151215494289850380) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 95118293049483) (lf 107214061027344) (lf 1098986069003272260) (lf 95118293049483)) (node (lf 385069) (lf 9150341751067296202780) (lf 385069) (lf 385069)) (node (lf 132505178595529) (lf 9150539933640156676168) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104933028053) (lf 909804096448970764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458901) (lf 107214061076526) (lf 12416458901) (lf 12416458901)) (node (lf 100617327796375) (lf 1134999473396023336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 860280998322323492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007735) (lf 9002920916466635718676) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 103916332482716) (lf 8855337969871575646252) (lf 103916332482716) (lf 103916332482716)) (node (lf 942183) (lf 860290895269298232) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 9002956954059747770404) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155205) (lf 3539297) (lf 909828287046959160) (lf 1155205)) (node (lf 129205167022219) (lf 1135007169977434128) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315529797) (lf 1008906378532012084) (lf 7315529797) (lf 7315529797)) (node (lf 7584211023) (lf 738667311950757900) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 131954482479120) (lf 9002956974950468698186) (lf 13892706439)) (node (lf 63225878470707) (lf 6862972507520915324956) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 8855446079352376918102) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 6936714443421567451156) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 1135002774548742190) (lf 14698373275) (lf 14698373275)) (node (lf 8120639529) (lf 9298059825442386935848) (lf 8120639529) (lf 8120639529)) (node (lf 67626072629275) (lf 105014367027236) (lf 67626072629275) (lf 67626072629275)) (node (lf 1958111) (lf 7674611236765148987428) (lf 1958111) (lf 1958111))) (node (node (lf 1351843) (lf 837755296490422288) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9298276000423524368428) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 891817742196850748) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 936839989206581286) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3309941) (lf 9002893916859104002108) (lf 1630343)) (node (lf 3020201997) (lf 1135017065582231568) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967755) (lf 1080977167783411764) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248952529) (lf 9002812825677532119052) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161240211) (lf 981874339434151964) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864371) (lf 6420241649148895789096) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 945860934504169484) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283577) (lf 7305712375291212873748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361549) (lf 1008913531129298998) (lf 10537361549) (lf 10537361549)) (node (lf 138001394393267) (lf 8855446054063609479208) (lf 138001394393267) (lf 138001394393267)) (node (lf 14698586269) (lf 105014501408806) (lf 14698586269) (lf 14698586269)) (node (lf 17249018081) (lf 828752497295687716) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 963862685005709328) (lf 1368103) (lf 1368103)) (node (lf 43435608825863) (lf 8264961095818015064110) (lf 43435608825863) (lf 43435608825863)) (node (lf 7449927751) (lf 945863686705791044) (lf 7449927751) (lf 7449927751)) (node (lf 3522881) (lf 93465736839210) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 3539325) (lf 7748524331441874059332) (lf 5033517067)) (node (lf 103365704237196) (lf 1117010363385823248) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843434569) (lf 1135039055815114804) (lf 62127843434569) (lf 62127843434569)) (node (lf 16309182643) (lf 9002857861673805905932) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 1116999921246863400) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64324987297813) (lf 7379481348182792060968) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 882810540257738772) (lf 14295802005) (lf 14295802005)) (node (lf 9298289549712696230074) (lf 7748479269057321205780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 1008919577168183374) (lf 778267) (lf 778267)) (node (lf 33539064504349) (lf 819749693805723692) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 860290894866645042) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 9002893903664964468772) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 1116987273641295888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999657) (lf 122609103372362) (lf 16711999657) (lf 16711999657)) (node (lf 3375437) (lf 7453376416366379712562) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 9002920932959310135346) (lf 155653)) (node (lf 3825541157) (lf 900815587817930768) (lf 3825541157) (lf 3825541157)) (node (lf 1477229061658452036) (lf 8265069182209072152622) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16711983305) (lf 122609506025552) (lf 16711983305) (lf 16711983305))) (node (node (lf 11476787339) (lf 3473791) (lf 909834882774548548) (lf 11476787339)) (node (lf 7449468971) (lf 1080987063388209168) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 9150539923744552026166) (lf 6510223433) (lf 6510223433)) (node (lf 66528305913909) (lf 882782498684698636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1499287) (lf 900827139401121836) (lf 1499287) (lf 1499287)) (node (lf 31339772796967) (lf 9150368779262130241576) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 936853735786283028) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227619388) (lf 7674728321559367811092) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1319063) (lf 1135020368882270286) (lf 1319063) (lf 1319063)) (node (lf 8389107765) (lf 1116987273641361452) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1004411580500721714) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 891802893421166628) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3391835) (lf 882806687940509752) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 123151745187856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 9150566940944269787182) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 9002677717688710758412) (lf 7181262891) (lf 7181262891))) (node (node (lf 94568470126730) (lf 109962102112272) (lf 936857580050448454) (lf 94568470126730)) (node (lf 368681) (lf 7379472334386467536924) (lf 368681) (lf 368681)) (node (lf 131955422773448) (lf 7896161339924160348238) (lf 131955422773448) (lf 131955422773448)) (node (lf 1117027414004498644) (lf 936825695555420172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 900815593925050414) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 9150404808059149271080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 860290893927120932) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105591) (lf 945837291514511380) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 1135026965952036954) (lf 6509830173) (lf 6509830173)) (node (lf 138551150084252) (lf 8265096202707324796972) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990885) (lf 936853738202202168) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 7231925408891845099558) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 945857082723811384) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1008908577555300368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061718728716) (lf 1135009369000722484) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16175194287) (lf 747674509863337996) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1098992666073038928) (lf 1204243)) (node (lf 133603213631667) (lf 8855220867485170778140) (lf 133603213631667) (lf 133603213631667)) (node (lf 133604958691475) (lf 1004392886252634124) (lf 133604958691475) (lf 133604958691475)) (node (lf 9150697582724241866934) (lf 738671708655091732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537050976269) (lf 116561319460916) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622825) (lf 9150512894450206359592) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825607806998102042) (lf 1099000915631702052) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056893) (lf 7231925407792333471780) (lf 1056893) (lf 1056893))) (node (node (lf 88253503491431971867082756) (lf 1080949679992307728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704851525) (lf 954858784151732270) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 1004418178241675324) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 7453313361573549899818) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 7748542341442337062972) (lf 13356032135)) (node (lf 33538124849165) (lf 1080977167783411728) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 1117009263874179124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896947) (lf 7748461250260765179916) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836931262867980292) (lf 1116999920441557020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 7600833269868454576168) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 860277698713649172) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 801722104780570644) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684894365) (lf 927851487487967304) (lf 12684894365) (lf 12684894365)) (node (lf 138001260109979) (lf 783720896652492844) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980287645) (lf 882810541734133802) (lf 16980287645) (lf 16980287645)) (node (lf 3219847) (lf 7453331372673524531236) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 783720896249823248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 7600896323561772761134) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892551) (lf 122608700719172) (lf 1892551) (lf 1892551)) (node (lf 3342661) (lf 7748461271151486107698) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 9002956961756329164850) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 981880382318559248) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 8043735274921919152174) (lf 14027399367) (lf 14027399367)) (node (lf 16712081577) (lf 1099000918718709842) (lf 16712081577) (lf 16712081577))) (node (node (lf 13624500363) (lf 89620666875920) (lf 936856480538820676) (lf 13624500363)) (node (lf 131403384971431) (lf 1135039055815114768) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 7822320309438543102010) (lf 6510223377) (lf 6510223377)) (node (lf 112434528969722038816768052) (lf 7674737324360576057356) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1008913530458210348) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968695334) (lf 900812289283096616) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 103367511432038939215151126) (lf 105013293285396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599029) (lf 9002893894868871446548) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269911) (lf 1080980471888609364) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 9297978762848117375020) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471083827036192) (lf 945860937054306354) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490079) (lf 909817290588504100) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7674737348549831868472) (lf 1089541)) (node (lf 96218878664843) (lf 900819985864507408) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634058124478159274122) (lf 9150666020136072118318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 6936714439023520940044) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 116561319460880) (lf 108858899628102) (lf 3154255887)) (node (lf 925737) (lf 8043555121041219354652) (lf 925737) (lf 925737)) (node (lf 1728595) (lf 8855401038958056620110) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 9002956940865608237068) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 3825655861) (lf 9150422822457658785832) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 891817740586237988) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 1098959680724205588) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 1135039060579942512) (lf 1319069) (lf 1319069)) (node (lf 499769) (lf 8855401020266358947884) (lf 499769) (lf 499769)) (node (lf 1990887) (lf 122607895248952) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 7674674288259443916838) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 1098979471933669432) (lf 13221798021)) (node (lf 3020251149) (lf 927851479636181008) (lf 3020251149) (lf 3020251149)) (node (lf 61028197556295) (lf 981894675969933364) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 765688908372852748) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 1098993765584830546) (lf 10134659219)) (node (lf 1089973376620322978) (lf 837755296490618908) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056162730178) (lf 860288693293219852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515448) (lf 747678907909849108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478020867438799962124) (lf 131954482479156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 67623924949035) (lf 8855392010868080934952) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846119115) (lf 860290894061338662) (lf 16846119115) (lf 16846119115)) (node (lf 8657969249) (lf 801730899531415588) (lf 8657969249) (lf 8657969249))) (node (node (lf 88255274414894044026257412) (lf 783718697226534928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 1116988373152989230) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2007269) (lf 1098983325056270396) (lf 2007269) (lf 2007269)) (node (lf 3522875) (lf 7453367404769078444074) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3187075) (lf 936852083834486844) (lf 1646725)) (node (lf 103915460059301) (lf 1008922871206674448) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 1080981565829988404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 7231970430594467725324) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 900827139132686376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 8264916056523206393896) (lf 64325524332597) (lf 64325524332597)) (node (lf 12544308436063486623812) (lf 860280997248581652) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980599019) (lf 7674674278363839266836) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861581) (lf 981894683016511560) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150619963546) (lf 7600842279266732589100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499271324) (lf 945860936517435434) (lf 138553499271324) (lf 138553499271324)) (node (lf 3375377) (lf 9002857874867945439268) (lf 3375377) (lf 3375377))) (node (node (lf 100616656707719) (lf 900814488306286608) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489772093634) (lf 8855274920576303972398) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 1004417079401119814) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 9002857882564526833714) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 7305757431078695960632) (lf 1335429)) (node (lf 12416524453) (lf 1135002771930857488) (lf 12416524453) (lf 12416524453)) (node (lf 1646789) (lf 9298113871936450363438) (lf 1646789) (lf 1646789)) (node (lf 1117024664420122792) (lf 134153237332076) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1946296333) (lf 94568939094032) (lf 945863681135755332) (lf 1946296333)) (node (lf 1071961176664260750) (lf 756690502795198492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843385361) (lf 7896161336625625464904) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905641320661) (lf 9002902897670079692812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416376981) (lf 1135001675037114412) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669491) (lf 1008898681950601256) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 1099000914557960212) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549821) (lf 7748542319452104507412) (lf 16980549821) (lf 16980549821))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 139100906021037) (lf 7822320301741961707564) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 105015306715186) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 9002947946860493013028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 7674755362948341383224) (lf 2483200005)) (node (lf 129204227498123) (lf 1008906378532012048) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315480645) (lf 900819985864507444) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 7674584201973245181964) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 123156241842192) (lf 936859780415881290) (lf 11745222795)) (node (lf 1466419) (lf 9297933718055750565916) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 8265105231896812109908) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 6272631656766815633428) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 14698111123) (lf 14698111123)) (node (lf 3825639465) (lf 8265042157312772997160) (lf 3825639465) (lf 3825639465)) (node (lf 12691900403601495457864) (lf 1004417077119418404) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023663) (lf 6567806592340562624548) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 783712100156669968) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9150593961442522431532) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1099000916973879352) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 882796793678037030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3178869) (lf 7748515319844572790844) (lf 1171591)) (node (lf 59927477723179) (lf 1008916274136809488) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 954876376337989684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 7674647252368028483596) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 927848736091652124) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286643) (lf 9297996768450533867548) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 6789203541226405904404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186389) (lf 138546787147828) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104750433446215706) (lf 8855401018067335692328) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980386011) (lf 891817740720455718) (lf 16980386011) (lf 16980386011)) (node (lf 17249050865) (lf 7305739405685070168100) (lf 17249050865) (lf 17249050865))) (node (node (lf 8412490009117514285188) (lf 900812289282998288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7600878309163263246382) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1004413780731969604) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 882798992701292586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 1098981670956761148) (lf 2885787659)) (node (lf 846771849111306380) (lf 981902372551442448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965263) (lf 1080987063388209204) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 7748479264659274694668) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 1008913530189774888) (lf 10537312389) (lf 10537312389)) (node (lf 33538661720085) (lf 783718697629237288) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 1004403881905946644) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 7231970434992514236436) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 1135017070347386952) (lf 270351) (lf 270351)) (node (lf 4094124077) (lf 8855220876281263800364) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 1099000916034355242) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 7748515306650433257508) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707362447522) (lf 981879282806915088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 7896107279136445759534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128777) (lf 1004417079669555274) (lf 16175128777) (lf 16175128777)) (node (lf 3424585) (lf 7748515314347014651954) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 7305793459875714990136) (lf 1335431)) (node (lf 32438747504683) (lf 113254932578320) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081278475) (lf 9150548926545760272430) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664285675688) (lf 7674512144379207122956) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 95118293049477) (lf 10939170832) (lf 1098986069003436100) (lf 95118293049477)) (node (lf 385065) (lf 6420241642551826022428) (lf 385065) (lf 385065)) (node (lf 132506252353743) (lf 8265105225299742343240) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905641205973) (lf 909804097791148044) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1515669) (lf 819750800632234030) (lf 1515669) (lf 1515669)) (node (lf 135801968418983) (lf 7379517376979811090472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 860285396368900132) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007727) (lf 7748569341049868779540) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 1135024766928781398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138551150198956) (lf 9150485875051465343020) (lf 138551150198956) (lf 138551150198956)) (node (lf 942187) (lf 1004406083345154104) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 90167201955876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3162467) (lf 7748569360841078079544) (lf 1220741)) (node (lf 6862972516324592599178) (lf 900822184887795728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436383245) (lf 1116992771199516724) (lf 5436383245) (lf 5436383245)) (node (lf 7449731119) (lf 9002749775282748817420) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 136350381572112) (lf 111057922883658) (lf 13892968591)) (node (lf 92484965266054652776169490) (lf 7379481341585722294300) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410953392339) (lf 9150593984532266614870) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 7231862348601457147924) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11511308765289750364200) (lf 7822347321140702724136) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765696389844703002698) (lf 122606553071652) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1958079) (lf 765702103854563364) (lf 1958079) (lf 1958079))) (node (node (lf 1368227) (lf 900805692213133328) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 819750793317351470) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1004411581171810364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 91266713583654) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7453376421863937851452) (lf 11208351879)) (node (lf 7315234853) (lf 954876376337989648) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 1117005965339246644) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 7231952416195958210572) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 14161436819) (lf 14161436819)) (node (lf 33538661834789) (lf 774711498374479912) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369429) (lf 105012756414476) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114361) (lf 7453286327881157722132) (lf 16712114361) (lf 16712114361))) (node (node (lf 12684861595) (lf 954870335869190202) (lf 12684861595) (lf 12684861595)) (node (lf 103916399583387) (lf 9150593959243499175976) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980336797) (lf 1098983323579875366) (lf 16980336797) (lf 16980336797)) (node (lf 17248952545) (lf 828752498637864996) (lf 17248952545) (lf 17248952545))) (node (node (lf 30239724216359) (lf 1008898681950502928) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 8855256906177794457646) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 1004418178778546244) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 6936804531906789441586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 891820485607211076) (lf 9597722763)) (node (lf 846771849111306380) (lf 1135024762163740688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523123217) (lf 1135043453861691444) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 7305793435686459179020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 7822203205952626606120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 1004410478975811604) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 846758099712180244) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 68723570860085) (lf 837764092583641132) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 1004406082942500914) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 1135001672419213328) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 9150485876150976970798) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503794345) (lf 1098989372571549770) (lf 15503794345) (lf 15503794345)) (node (lf 3457357) (lf 7674737345251296985138) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 936846584934170674) (lf 286725)) (node (lf 1333096278779019300) (lf 927837185984806928) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 114912455614661) (lf 9150512897748741242926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711983273) (lf 1099000918584492112) (lf 16711983273) (lf 16711983273))) (node (node (lf 13624270987) (lf 3506559) (lf 909834884116725828) (lf 13624270987)) (node (lf 25841409253391) (lf 1117015860944044048) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 8265105215404137693238) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 882782500026875916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1761431) (lf 954857689941966892) (lf 1761431) (lf 1761431)) (node (lf 31339772796951) (lf 9297942731852075089960) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 1004417076045676564) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227553852) (lf 7748515297854340235284) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1319055) (lf 963886881576763476) (lf 1319055) (lf 1319055)) (node (lf 4094009373) (lf 1135001672419278892) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738332016672) (lf 909832140035276850) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359007) (lf 9002902910864219226148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3473755) (lf 882806689282687032) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 131948911951888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981897982089117834) (lf 8855446057362144362542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 6125057699778824273932) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 109964249595920) (lf 936857581392625734) (lf 774704907278172292)) (node (lf 368657) (lf 7600833263271384809500) (lf 368657) (lf 368657)) (node (lf 131956429430990) (lf 8265096221399022469198) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135041812513980628) (lf 9002947933666353479692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 900827139535339566) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 7379535391378320605224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1004406082002976804) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105583) (lf 945837292856688660) (lf 2105583) (lf 2105583))) (node (node (lf 270353) (lf 1080987068958376032) (lf 270353) (lf 270353)) (node (lf 1564859) (lf 8855392013067104190508) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1004417078461595704) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 801732000385220646) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 9002956965054864048184) (lf 13221601413)) (node (lf 1417261) (lf 1080966172666970128) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 927851479636181044) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 747674511205515276) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 1098992666073202768) (lf 3422724115)) (node (lf 133602945163411) (lf 9150368772665060474908) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361377491) (lf 860278797688422412) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 9002749779680795328532) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 117660831105076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136351858475176) (lf 7896161319033439420456) (lf 136351858475176) (lf 136351858475176)) (node (lf 14698569931) (lf 860280998456541222) (lf 14698569931) (lf 14698569931)) (node (lf 8658034801) (lf 7305712384087305895972) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274414894044227608610) (lf 1116978477548142608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899512325) (lf 963865983540690990) (lf 4899512325) (lf 4899512325)) (node (lf 7852564549) (lf 105015977639996) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 828755797172748330) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3473785) (lf 909830484728037436) (lf 1384583)) (node (lf 59927477723173) (lf 1117005965339246608) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 1135023662652096564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332403) (lf 828739303156154380) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046450943836164) (lf 1134996726765027356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64324987412501) (lf 7822194198753371848744) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 1004392886789505044) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 9002812830075578630164) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 954873085252239432) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001260044443) (lf 6715398563727063498796) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553499271380) (lf 1004410480452206634) (lf 138553499271380) (lf 138553499271380)) (node (lf 3285391) (lf 7674692301558441803812) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 94561490010128) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 7822257252446690033710) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892519) (lf 1098986074036666436) (lf 1892519) (lf 1892519)) (node (lf 3162439) (lf 828760193877082162) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1098976173398622258) (lf 1106053)) (node (lf 12416524455) (lf 1008901980485435408) (lf 12416524455) (lf 12416524455)) (node (lf 1646791) (lf 8265096203806836424750) (lf 1646791) (lf 1646791)) (node (lf 16174882985) (lf 12818677848) (lf 16174882985) (lf 16174882985))) (node (node (lf 7453250302387237781643) (lf 107212852920336) (lf 936856481880997956) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1135043453861691408) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 9298113878533520130106) (lf 7583965201) (lf 7583965201)) (node (lf 112434676543674628493180980) (lf 7748524300655548481548) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 1080958479508570156) (lf 14429642887) (lf 14429642887)) (node (lf 11437512781245968695318) (lf 927833887449972776) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103367511432038939215052822) (lf 122605479329812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598973) (lf 7453376399873705295892) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269903) (lf 1117009268907638868) (lf 1269903) (lf 1269903)) (node (lf 68723570745373) (lf 8855274919476792344620) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821457) (lf 1004418177570586674) (lf 17248821457) (lf 17248821457)) (node (lf 3522847) (lf 909817291930681380) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 891813887195267128) (lf 1409392645)) (node (lf 129204361732267) (lf 927841584031383568) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436432453) (lf 9298239972726016966702) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 7231862344203410636812) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 117658683621392) (lf 1098987168515063878) (lf 5301739535)) (node (lf 7583637521) (lf 8264916049926136627228) (lf 7583637521) (lf 7583637521)) (node (lf 50033618231379) (lf 8855446074954330406990) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 76973062422540) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136309) (lf 7600959370658021179432) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 1004411579561197604) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056431) (lf 1098959680724369428) (lf 2056431) (lf 2056431))) (node (node (lf 15100813469) (lf 1135043458626453624) (lf 15100813469) (lf 15100813469)) (node (lf 1441222253529727008) (lf 9150548925446248644652) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892547) (lf 105015709368376) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 9002839861568947552294) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3441009) (lf 7305793462074738245692) (lf 1105927)) (node (lf 7315234859) (lf 954873077803057168) (lf 7315234859) (lf 7315234859)) (node (lf 43435743043599) (lf 1008916274136809524) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 765688909715030028) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 134148204101720) (lf 10403094675)) (node (lf 1089971177395601554) (lf 1116978477548339228) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8043744303020015894674) (lf 1004403881369075724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950812216) (lf 9002758786880050085908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478020865789331144716) (lf 136350381572148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584825526706189451290) (lf 9150539916047970631720) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14698504347) (lf 1004406082137194534) (lf 14698504347) (lf 14698504347)) (node (lf 1056881) (lf 9002812838871671652388) (lf 1056881) (lf 1056881))) (node (node (lf 95119098552453) (lf 92362466721808) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026930679425286276) (lf 1135002771930906670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876165) (lf 1099000917242314812) (lf 1876165) (lf 1876165)) (node (lf 3277117) (lf 7674728333653995716650) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646761) (lf 3219847) (lf 9002947960054632546364) (lf 1646761)) (node (lf 95119232770189) (lf 1080980466318344208) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1135024762163740724) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 7305757406889440149516) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645553156100) (lf 954870334661230632) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339638464533) (lf 8855211866882985787432) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 860285395295158292) (lf 14295916741) (lf 14295916741)) (node (lf 16980598971) (lf 7748461254658811691028) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 1008916280780783688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227823600260169882) (lf 7822203208151649861676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553096568988) (lf 105014769680426) (lf 138553096568988) (lf 138553096568988)) (node (lf 3457297) (lf 7305793448880598712356) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 927836086473162768) (lf 100617059360903) (lf 100617059360903)) (node (lf 7896134315035445444742) (lf 9150422825756193669166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 108864469663814) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 7305793456577180106802) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 7674692312553558081592) (lf 1597573)) (node (lf 1384613) (lf 100059182432272) (lf 1384613) (lf 1384613)) (node (lf 1712329) (lf 8043744282121173909550) (lf 1712329) (lf 1712329)) (node (lf 1080990369708572840) (lf 7231790286609372577804) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 3020038157) (lf 107213926793232) (lf 9002956971651933814852) (lf 3020038157)) (node (lf 1071961176664227982) (lf 7379454319987958022172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 8043735289215570313288) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576213) (lf 7674755338759085572108) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1515671) (lf 1135014320024813612) (lf 1515671) (lf 1515671)) (node (lf 101717107859607) (lf 1080956277062271016) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 860278799299035172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975676) (lf 909808494495481876) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 139100906021021) (lf 7896107278036934131756) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 945846087607533604) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7748542339243313807416) (lf 4630683653)) (node (lf 102816082649227) (lf 1080963973643681808) (lf 102816082649227) (lf 102816082649227)) (node (lf 5033730061) (lf 954863182198259764) (lf 5033730061) (lf 5033730061)) (node (lf 110016824881924623630630956) (lf 7748371178268217606156) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706443) (lf 123158389325840) (lf 9002947967751213940810) (lf 13892706443)) (node (lf 32439284441139) (lf 783712100559470620) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 9150548947436481200212) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 6567779561946705330196) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1116988376039227438) (lf 12550627467) (lf 12550627467)) (node (lf 8120639541) (lf 8855337967672552390696) (lf 8120639541) (lf 8120639541)) (node (lf 12691900407449987481672) (lf 945860936114782244) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2023647) (lf 6936741473815424745508) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 85765396856848) (lf 352291) (lf 352291)) (node (lf 614467) (lf 9150666019036560490540) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 882810542942093372) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 7674755353052736733222) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3195253) (lf 882808886963765308) (lf 1237127)) (node (lf 59926403964941) (lf 1080973869248479248) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 963883575726948404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 7748434228663000907788) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 7896161312436369653788) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 909832137485139980) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 6936777493816350752788) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361557) (lf 138551552344116) (lf 10537361557) (lf 10537361557)) (node (lf 103916399648939) (lf 9150548923247225389096) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101288605) (lf 945860936248999974) (lf 15101288605) (lf 15101288605)) (node (lf 17249050849) (lf 7453313358275015016484) (lf 17249050849) (lf 17249050849))) (node (node (lf 1026913085091496068) (lf 927833887449874448) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 47834058006599) (lf 7822239238048180518958) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 936856487451033668) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 936842188229836842) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3441021) (lf 7453376426261984362564) (lf 5033271307)) (node (lf 103365704237220) (lf 1008923970718318608) (lf 103365704237220) (lf 103365704237220)) (node (lf 5436465169) (lf 1117015860944044084) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 846753701665669132) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474325) (lf 1080971124227833896) (lf 14295474325) (lf 14295474325)) (node (lf 64325524299813) (lf 6715398561528040243240) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319253) (lf 860290892853379092) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 7305757411287486660628) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 954876383787122766) (lf 221207) (lf 221207)) (node (lf 4094124061) (lf 9150368781461153497132) (lf 4094124061) (lf 4094124061)) (node (lf 778331) (lf 860288695843356722) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 882795692824231972) (lf 3293461) (lf 3293461))) (node (node (lf 8486285992611741450374) (lf 1008900880973791248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8043681231726390607918) (lf 1646665) (lf 1646665)) (node (lf 16175128745) (lf 111063492919370) (lf 16175128745) (lf 16175128745)) (node (lf 3457353) (lf 882803389405626418) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 7453367412465659838520) (lf 1597575)) (node (lf 32438747488267) (lf 116553870114832) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 9298122879135705120814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7748299120674179547148) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 13086654480) (lf 909835983628353606) (lf 774704907278172292)) (node (lf 385041) (lf 774704901304713244) (lf 385041) (lf 385041)) (node (lf 132506252353737) (lf 9150548940839411433544) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298276040563618513108) (lf 9002920912068589207564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515681) (lf 878301994572759086) (lf 1515681) (lf 1515681)) (node (lf 135801968320663) (lf 7822239234749645635624) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1004400584444756004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 936830092259754004) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 1008926176385433690) (lf 1318945) (lf 1318945)) (node (lf 138551150198940) (lf 8265069181109560524844) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 882810542673657912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1098968476817227812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3195235) (lf 936849883469054008) (lf 1351813)) (node (lf 8633913991695816810658) (lf 927843783054671888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7315529741) (lf 1135007169977434164) (lf 7315529741) (lf 7315529741)) (node (lf 16175194347) (lf 6567788564747913576460) (lf 16175194347) (lf 16175194347))) (node (node (lf 927837190347636870) (lf 136352529055760) (lf 1098989367538319434) (lf 927837190347636870)) (node (lf 92487031301390908245950482) (lf 7822203199355556839452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092925651) (lf 107764958093380) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 7305649324896429572116) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 107214866432052) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 7896134297435675148328) (lf 12416639145) (lf 12416639145)) (node (lf 12765570287405265141786) (lf 105014367191076) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9445859000902036996286) (lf 9002776810074652622884) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1400995) (lf 927827290380009488) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 837765192095268910) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 909832140706365500) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7231925411090868355114) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 7748524327043827548220) (lf 13355835527)) (node (lf 4094009357) (lf 963883575726948368) (lf 4094009357) (lf 4094009357)) (node (lf 131405666967751) (lf 963886874261880884) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 7305739392490930634764) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 6715389554328785485864) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 105012756578316) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018041) (lf 7674647256766074994708) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805813397) (lf 963877535123947578) (lf 10805813397) (lf 10805813397)) (node (lf 138001394393259) (lf 9150666016837537234984) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386005) (lf 1099000915765919782) (lf 16980386005) (lf 16980386005)) (node (lf 1157563659344281824) (lf 9002839860469435924516) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 30239724199943) (lf 1080956277062172688) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834057990151) (lf 9150404811357684154414) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 107764958036036) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 7231952437086679138354) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403029131) (lf 3383707) (lf 9002902928456405270596) (lf 10403029131)) (node (lf 103365704188044) (lf 1008926169741606928) (lf 103365704188044) (lf 103365704188044)) (node (lf 62128917192783) (lf 7822320307239519846454) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 7453367388276404027404) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 878297596391964716) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 7895990182247599030312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 891817739512496148) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084797) (lf 9002857866071852417044) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 778263) (lf 1080977171206242382) (lf 778263) (lf 778263)) (node (lf 68723570860061) (lf 900814488306352172) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 7674737337554715590692) (lf 3440925) (lf 3440925))) (node (node (lf 2751782949) (lf 95661001654288) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 9298059828740921819182) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081637) (lf 1004418179583852624) (lf 16712081637) (lf 16712081637)) (node (lf 3359055) (lf 891810588660383794) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3539279) (lf 9002947954557074407474) (lf 90119)) (node (lf 11342766245) (lf 954858784151683088) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 9298086850338686091310) (lf 13490512069) (lf 13490512069)) (node (lf 15369576617) (lf 115461539430482) (lf 15369576617) (lf 15369576617))) (node (node (lf 11476885643) (lf 3539327) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 61026049810471) (lf 1135030259721961488) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 9150548930943806783542) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389332) (lf 9002893890470824935436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 963877534184423468) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 819747494782468136) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 945860935041040404) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675347516) (lf 882786896731209748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1564833) (lf 981901280086278228) (lf 1564833) (lf 1564833)) (node (lf 8389107757) (lf 8855256905078282829868) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450662432) (lf 936853737799548978) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3408159) (lf 7674755351953225105444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3490139) (lf 9002893914660080746552) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136347495333904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 9150593962542034059310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 6272631652368769122316) (lf 16040943787) (lf 16040943787))) (node (node (lf 94568470126724) (lf 113260637044752) (lf 9002947965552190685254) (lf 94568470126724)) (node (lf 925741) (lf 7822194192156302082076) (lf 925741) (lf 925741)) (node (lf 1080987069898670280) (lf 9150539936938691559502) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135043461982748884) (lf 945832893468000268) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107389979) (lf 954858789453594670) (lf 6107389979) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 7822257249148155150376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 882810541331480612) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105567) (lf 9002956945263654748180) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 6509830161) (lf 6509830161)) (node (lf 1564855) (lf 9150539918246993887276) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 945860937456959544) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 9002812839971183280166) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 101162318233656) (lf 11074183301)) (node (lf 3020251173) (lf 1116994970222805008) (lf 3020251173) (lf 3020251173)) (node (lf 44535523139655) (lf 954873077803057204) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 7674611223571009454092) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 115455969394770) (lf 5570207763)) (node (lf 133603213598867) (lf 9297942725255005323292) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 860280996711710732) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393785) (lf 6789149498030877360148) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10477894764999764770828) (lf 119859854393396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1531963) (lf 8043735271623384268840) (lf 1531963) (lf 1531963)) (node (lf 16846119123) (lf 860285396503117862) (lf 16846119123) (lf 16846119123)) (node (lf 8658034785) (lf 7674647265562168016932) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274378863047984037892) (lf 1134992876326060048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1008901980485484590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 122608163684412) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 846770195682263082) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3506553) (lf 909830486070214716) (lf 1646727)) (node (lf 59926403915789) (lf 1135020364117164048) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 981902372551442484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 828739304498331660) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981059645553156114) (lf 1135014318951071772) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 33538930286629) (lf 7895981175048344272936) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610133) (lf 860278798225293332) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255135803) (lf 6936804515414115024916) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312397) (lf 963880284506996808) (lf 10537312397) (lf 10537312397)) (node (lf 7010609527555859234970) (lf 6862972516317008347180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123159933780124) (lf 909832139498405930) (lf 123159933780124) (lf 123159933780124)) (node (lf 3293443) (lf 846766895805202468) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 819749693805658128) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 7896044228741662457902) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 1099000917779185732) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 9002839868166017318962) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1098976173398786098) (lf 1138821)) (node (lf 1384615) (lf 1080959575597105168) (lf 1384615) (lf 1384615)) (node (lf 14027399365) (lf 8855392014166615818286) (lf 14027399365) (lf 14027399365)) (node (lf 16711753897) (lf 134153237332056) (lf 16711753897) (lf 16711753897))) (node (node (lf 1155085) (lf 92369915805712) (lf 9002947964452679057476) (lf 1155085)) (node (lf 855780147877691534) (lf 6346436651858344083484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192777) (lf 8855419042361449857082) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187076642734132) (lf 891789697939456012) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429905047) (lf 1080971124496269356) (lf 14429905047) (lf 14429905047)) (node (lf 11437512781245968597014) (lf 954855485616848936) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135804116164807) (lf 105013293449236) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050869) (lf 9002902902068126203924) (lf 17249050869) (lf 17249050869))) (node (node (lf 1564827) (lf 1135023667417153620) (lf 1564827) (lf 1564827)) (node (lf 95509714816837451367415836) (lf 9297996777246626889772) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101206689) (lf 105015306551346) (lf 15101206689) (lf 15101206689)) (node (lf 3178789) (lf 936838888352776228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 891813888537444408) (lf 2483134469)) (node (lf 102815948431499) (lf 954863182198259728) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315529803) (lf 9298276001523035996206) (lf 7315529803) (lf 7315529803)) (node (lf 1126030764498567338) (lf 7305649320498383061004) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154239495) (lf 117660831105040) (lf 7748569370736682729546) (lf 3154239495)) (node (lf 925713) (lf 8855211860285916020764) (lf 925713) (lf 925713)) (node (lf 50033618214931) (lf 9150593980134220103758) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 1098955282677694476) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 14698127515) (lf 14698127515)) (node (lf 3825655849) (lf 7822320299542938452008) (lf 3825655849) (lf 3825655849)) (node (lf 66526426865737) (lf 909832139095752740) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056415) (lf 6936723459416915230756) (lf 2056415) (lf 2056415))) (node (node (lf 1843361) (lf 756690501989793808) (lf 1843361) (lf 1843361)) (node (lf 1597507) (lf 8855419034664868462636) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 122607895412792) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 7674728331454972461094) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 7453367414664683094076) (lf 4765048839)) (node (lf 24741897609229) (lf 963880277192015888) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 1080973869248479284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855513644349823500462) (lf 6936777489418304241676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 1134992876326256668) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 860290892316508172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259286072) (lf 6567806583544469602324) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10478020867438799912972) (lf 136347495456820) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11585104750433446281258) (lf 8043744278822639026216) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9224371956382669815962) (lf 882810541465698342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056865) (lf 6936804524210208047140) (lf 1056865) (lf 1056865))) (node (node (lf 125905692598437) (lf 819747494782369808) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 6863008546213539004462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876133) (lf 1004411581708681284) (lf 1876133) (lf 1876133)) (node (lf 3350935) (lf 7748515309948968140842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438164612) (lf 3375485) (lf 9002956967253887303740) (lf 109962438164612)) (node (lf 103915460059277) (lf 1117009263874179088) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465225) (lf 1117012562409111604) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 7453331359479384997900) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 963862690173468712) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864357) (lf 9150359772062875484200) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416787) (lf 1004400583371014164) (lf 16443416787) (lf 16443416787)) (node (lf 16846315739) (lf 828743701202665492) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 1080973874818842696) (lf 270363) (lf 270363)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 138553499222172) (lf 105014769844266) (lf 138553499222172) (lf 138553499222172)) (node (lf 3490065) (lf 7453367401470543560740) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 954857684640038928) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 7600959373956556062766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 108864469827654) (lf 15503777959) (lf 15503777959)) (node (lf 3375433) (lf 7453367409167124955186) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 846777890921480248) (lf 1138823)) (node (lf 1515689) (lf 102258474123280) (lf 1515689) (lf 1515689)) (node (lf 1663051) (lf 8265105211006091182126) (lf 1663051) (lf 1663051)) (node (lf 1117019166727536808) (lf 7305577262904345001996) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 3020136461) (lf 95668450738192) (lf 107759388000324) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 7895963154052764991516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573321) (lf 8265096218100487585864) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104933028069) (lf 7748542315054057996300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319061) (lf 95668450787374) (lf 1319061) (lf 1319061)) (node (lf 135802102669479) (lf 1116985074618105896) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 1004393987374891044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056891) (lf 909808495837659156) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 1080981571400237142) (lf 1826967) (lf 1826967)) (node (lf 139100905906333) (lf 8265042159511796252716) (lf 139100905906333) (lf 139100905906333)) (node (lf 876647) (lf 1099000916571226162) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 945846088949710884) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 909828285704781880) (lf 4630814725)) (node (lf 129205167055019) (lf 1116992771199516688) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315480589) (lf 981884780365135924) (lf 7315480589) (lf 7315480589)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 131952334995472) (lf 945866979670638666) (lf 11745222791)) (node (lf 32439284424723) (lf 6715398554930970476572) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 9150593983432754987092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 6789140490831622602772) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 1116999921649516590) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119913) (lf 9150485872852442087464) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 1004418176631062564) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 7305676355290286866468) (lf 2023615) (lf 2023615))) (node (node (lf 417827) (lf 819740897712504848) (lf 417827) (lf 417827)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1004410481660166204) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 936839987864404006) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3277173) (lf 882808888305942588) (lf 1368199)) (node (lf 4094009381) (lf 1117002666804314128) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300615) (lf 1008919572671742004) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 801717706734059532) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 9298239962830412316700) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 1004417075508805644) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018101) (lf 7231925398996240449556) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648923) (lf 9150566937645734903848) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980336853) (lf 105014501244966) (lf 16980336853) (lf 16980336853)) (node (lf 17249018097) (lf 7674674287159932289060) (lf 17249018097) (lf 17249018097))) (node (node (lf 1026915284114751620) (lf 954855485616750608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 7896026214343152943150) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 1004417079266902084) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 945849387484594218) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3506557) (lf 7674737355146901635140) (lf 2885902347)) (node (lf 95119165653132) (lf 1080981565829988368) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412361) (lf 1117024657037197364) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 846753703007846412) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 1116985077504344104) (lf 14295408773) (lf 14295408773)) (node (lf 64325524299797) (lf 6862972514117985091624) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443416773) (lf 1004406080929234964) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 7674692292762348781588) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 963883583041880142) (lf 221199) (lf 221199)) (node (lf 8389107771) (lf 9297942734051098345516) (lf 8389107771) (lf 8389107771)) (node (lf 778327) (lf 1004403883919212594) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 882795694166409252) (lf 3326229) (lf 3326229))) (node (node (lf 8486322021408760414342) (lf 1080958476085461008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 8265042160611307880494) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999689) (lf 111063493083210) (lf 16711999689) (lf 16711999689)) (node (lf 3162443) (lf 9002893911361545863218) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 7674728341350577111096) (lf 1204363)) (node (lf 58827831894059) (lf 117653515960336) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 8265123225404600696878) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 666609716570521612) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771370446980) (lf 100066497314832) (lf 9002920943954426413126) (lf 85771370446980)) (node (lf 925743) (lf 6715389547731715719196) (lf 925743) (lf 925743)) (node (lf 1080987069898670280) (lf 8855446071655795523656) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135043461982863588) (lf 7748569336651822268428) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165808402580) (lf 837765199141748782) (lf 101165808402580) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 7896026211044618059816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 860288694903832612) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093889000144529899614) (lf 936830093601931284) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 2214830097) (lf 1080983770423492698) (lf 2214830097) (lf 2214830097)) (node (lf 1135011022429847708) (lf 8855364991469339918380) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892581) (lf 1004410481391730744) (lf 1892581) (lf 1892581)) (node (lf 3506473) (lf 1098968476817391652) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1613957) (lf 3309923) (lf 936849884811231288) (lf 1613957)) (node (lf 8633859947400709554314) (lf 954865381221548048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315431437) (lf 954865381221548084) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 7231871351402665394188) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 138549404860432) (lf 945870278205522000) (lf 5435957261)) (node (lf 92487031319405306755432466) (lf 7895990175650529263644) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211795902611) (lf 860268902083624972) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 7674584206371291693076) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537051025421) (lf 109964249595956) (lf 33537051025421) (lf 33537051025421)) (node (lf 136901614297257) (lf 8043708250025619996712) (lf 136901614297257) (lf 136901614297257)) (node (lf 12765696389844703002650) (lf 122606553235492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067577) (lf 6789203550022498926628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 963856087935844368) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 900815587817979950) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1004417078730031164) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 9002812842170206535722) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 9002902924058358759484) (lf 11208417415)) (node (lf 7315365933) (lf 981897974504865808) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967695) (lf 1008922871206674484) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679251) (lf 7453313345080875483148) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1220629) (lf 1220629)) (node (lf 64325524299827) (lf 6862963506918730334248) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 122604942622732) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 7748434233061047418900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638221) (lf 1008913531397734458) (lf 103914654638221) (lf 103914654638221)) (node (lf 102816351084699) (lf 9298239969427482083368) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101239453) (lf 860285396771553322) (lf 15101239453) (lf 15101239453)) (node (lf 3162371) (lf 7231970443788607258660) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 1116985074618007568) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 9297978763947629002798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958119) (lf 122608700555332) (lf 1958119) (lf 1958119)) (node (lf 3260741) (lf 7305739413381651562546) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 7674755369545411149892) (lf 11476770955)) (node (lf 1433647) (lf 1080983764853276688) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 7896107283534492270646) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 7674728317161321299980) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 107213926858796) (lf 1237139) (lf 1237139)) (node (lf 93091568007182266614972436) (lf 8264925063722461151272) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098995421161226388) (lf 1004411578487455764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366077) (lf 7305793440084505690132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551960966120767406094) (lf 1080977173353726030) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 4094074925) (lf 954857684640104492) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1004410480989077554) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 7748524313849688014884) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 819750793317302288) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095364) (lf 7822347324439237607470) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175112393) (lf 114362027802704) (lf 16175112393) (lf 16175112393)) (node (lf 3408207) (lf 9002902918560800620594) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p31604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2901c5cb0c2616ac34f51c9820a472240cc83710311efe43187bea40308a41b351ffa3ea2c5a8fec12d02d947ee34591f9878e1f8442c51f7818a46328fac2a9144d47ce8c78858a3e3018c2f783f2a3df02dc0598028878f0ec41e351ed8b5a00740fa51eb874e1adc0818322a12315cc3a785869e473c8c26c84e709c63c12791cf2309c213747834f239e4613a484844cf877e133a765cec91f6213a47654ec989ce138c76451e983420dd40918148a3cf1d1c29691d523cb068c8f1c83902921e0e3ed87828b1715cc2c551e18a5a148c5a851df8bca185a8eec63f0c7a16ea8edc3a702060c7a8ecc1290051475e418886190c621828eac5730346161a8e9c5e50c253a76219843f1d394746785909909b642528c6c3b1006a03a48c683c6899f19e426751cf877e0ee427f51cd825602640b651cb8ea61c528e4c57f216646e435e851aa38f06bc08f44cf81b6133a8e2c75322a646d42dd51c3877a18b42dd4369874a0da28e0c4d10996042428d51bf8c4201cc2ce822310821ea63e787a8a37b012c1e851bb81a213428dcc05703ed46de2be857f099546d62f685e90e790af60db82bca3670efc06884cea3631bb41b451538ea6454a8d7c3bf099d46b60818324a35706ec2f281f286d70e941b551a9874a1bb41b551a78c5a022c12051a58ac212a28d1c73f0d021c0a14ac3a90529468631086232109467e148919d8c96191c2dd519b8a0614ca8ccc1b500e608922c8c49d0eb616428cbcbfb053a295a8cac1050a3101e60da80790449464e0dc827103ad1f8641587e083ab175402581d4a323031c01982f909c2444c88d518f90561dd20ebc04303ad46363f187778f9e1dda8c5c5a90b561be2859c5ef216546260708148a30f14b42c351858e860eb28c1c5cf1eed460633084e7018a03a415e917f8f5a1dc28bec1d30ea21cf28bdc6d50dba1cf28bcc079044545de115822d08511eb643587aca2eb06e402381d4a2e745cc2e385c3213545ce7bb85bf1ef142368b9908d0b8a43128b9c5bf0b82423a8b8c0db09a5029e2e780a6a2df0c44859516d805243ac1628322a2d7422c21f8ea0a2d3020421251678afe43b40148129033545962b98589028e20bc8afc8730ef5074e37586e90b75029e0dc81d28147028c00780a683eb06ec0fa50e78102109a859c1bb21cd41fe74a908d22be41fa74ace95086a10cc7514e95a16610fc74a51638c52109c21180210dde16ea8b0c1250a81457e21b84331cfd119e2c080bb08cd45760408428a2b73ee421f8e40a2b31f5c41ac8371069455e373812706a145561d286f522a718f439e51518afa0e9437b873ca29f01241e6514d8cf2036c166514b85ca13a406280eaa293177402783e0a25b105403750178c86196a3b2c5bd0b9e17342e58f59208e408c82480370eca405c0d8912385ea09940e547658eca405e8a490168ecb1e543b288570b9641242e69023208e173c7ac85bd0b4a1684219912d206e448c21491310a8a197c82151498b9a408c823843f1cca05ac89685cd2046411c21f8e65228f00e404f51458dda1cf2891c4e909ba3bbc82180d12245450e3b087dca24716942d184d509ba448a8a0c5a50b3e102c1f7513f89aa03a289ec1b1005e099c0e5513b827a03aa3b9c1ab023d03963ef87650ee6039289cc1650139211642d8844a26f10fc732513582ae0272899c15f013944c617a912f8dfe1a32896c433087e40dc0408e64a257059c894c041013d449e2199036a24b1b040878322a247410c2a284d0a24307ec037511f818e03a288ec1170222066a88dc5c705f2072a88cc6c1021e146288bc3b70cbe031c25b51158f2a212c3b951138f2a1d943b980e8a2231b4436b873ca21f01141e6510d8c82196a885c18503060a543998324a213190c14a51078b9e0742882c07f0139440e0c481830a321cf425e862b0b7544062bd8590819b0ef406643158bca083418a805f03ed43fe089819a819b18b4045842681970334065819a88cf193423350fd8752193414a429387520a4a87dc5810c9a11aa86cc1bf21b143e62c084668fef43a40cd47eb90561faa3f2c86b0fed1d863b087e4a1ef06e40ea47fb90a21fea3d0c3b921ed001643587a080030014000862104453f2e082819a8c3f188430f8fca90171d9440547e78b9a43e23b1c7630fcd43c62ea90f08f3b21b43ce50f98772103c1e650f78ba213f41e8428f87520a3a87ac79d10da1e8a879c5cf0b9a38b23cdc86b0f3543c60dc81d6a1df20cc3b6c8510ed943b6084810d005143ae0858107005143a608080ff0051439e03181f6a1cb033c16646a78e521c9411582928d431a9c2d186a096470cd419583331645393612d8259048e3932871cf9b04c238da71dcf9f04c238ea86cc0cf0cde0b327f3cfe7207210fc80e4fe7886e10d48124fdb887e413a0e3c1b1038d39e67f390d91fb5393e7278e2b05c639e286cd0d91ed60b547f54fe79fce0bac16982e71e9943863948721025a0da286cc2d905de3d02499d0d912660a7445c4fdb9fb63f9e7f382df05ea3cfa7f3cf5d05b63f9a86fc29f055e28027edcf4f1fb60b8c80c50dba1b6437464fcc9f0916295286ec483090e11bc53050db890a12242398c90a1b30a7c1578898a1af016c02f819aa1ab0a7c1578a10a1a701141e850d1808203e2867c1a90759) (ReplayFast.packedGroup 6 0x31ec6378c630e861b8c20c83c3054a0a745c183911882049c92d8825105220843fd88030f9621bc220844308a611441a983510e06458c2ec92678cc2454a353d24503561a9a932c0f301de00a2353d245144e31d41528b83053a2f2c3a781a7247e47fc1b78951129a05a42c488390fb2433c194806d24ca405c3539263023d4996250924502b648fc32183a923fe25444a685810176066c149822b24c701a48745261902e143292fc0650051497625d9194a4b30a3c14a8647048149165139245054a2e0a3f1c7990fc54916513925918ea491491f8753159a06841c98c4106de0a745e590170126126c62d812302961de4410925b0aa631ba92dc6e70832150292cc48b248a0e4c620874f159a048c0d0836f249349242c452578162115292ac6f70a9d494e2a784bb0add4946292924f87aa1abc926c0fd0a19492e09181a3249320bc8af80930295491e0818322a48b0e8c91f91ff073a289c14e8bcb248708a4321820f052149061148292a47f31dc1578a26a47b20843bc523b8f0621e291cc4870c1a3142723c2671c8d48de0938540a46b0b0418f5233848609da918c05703e91c163828588a45f17940fa522d835a4402915c5ef07e148a61a9821905251dbe3b787d6a44f45642c452258206047a911c0810149488631c83d508a9487e01e91c8a43b46fc037521b8ffa1daa90cc6430525485e3268292a42b00fc909c05900dd48462f291b88eff17341e4476d8eda1dfa907c80b0fbd480642b88408e0b1c148fdc857105d474602391c98b9e43da8e2c0f1023d470641d882ca37f014c02a819aa35b002c3c4483f82fe20fa8cfc5c523f546461f2851aa30f1b8c43151818c860a428bcc7cb107145de06d8679059d45b601e90f68f3f20d43cf5165801a006407c470990ae1c228b1c7030b7e1c12881c1bd220545860dd91c4a2a706d48df514b877e470289cc3a722d944ce0209138a26306ec8e4511b874e46b2885c3a9233d221e0db9180910b068c8b248839e464742440c747230d21fe2e3913090fb0e9490048738dd6454a438c1b1232121b6311917890d70ef48bb48638aea458242dc18722152146019911a906f00e4899482b877a458a413c03522951f6e01c912c857706dc15d41c38362070a110c1b5044108960da8224844f06d41134223836a088a20ec3b5083916262b9858887c30ecc1f041e38366078a0f0c1b303c107260d881c8838b06c40e241cb8362072a15fc1b7057d12d61db84b487bf0ecc1ef43e387660f8a258c3b7096112e61db84b889670edc259453d8aea14f22a0c5750a81114e2bc84528a7715d429d47858fb61e123ecc7db0fb11f2e3ed87ca8f831f6c3e0417f906e05fa028c83700a11e0641b8780900b20dc40247cf906e209a3b7c8370edd1e663e787988f631f3c3d8400b9056002a406c82b1019213e428884e9007214440147f590a21fd23dbc8630f6d205e43188168fe7218c3f9485790e621c2411c8731045204643988108f8f21cc3e347b590e61ed241dc87d10751d9e43e8766904321f4410481390fa204a3fec87d0ff91f1643e87c48f7721f43dd484b9096215a40fc84b103d1f3642587cc8f87212c3e147ab90b61eaa40ec86d10391e36435878c8ebf21ac3af480990d6202238fc8830e3d21ee443871e908321fc38f483f910a1c7a41ec8810e3d20ee43d871e8b3b20f42ce478d907616723c5c8410b391e2641f859c82ff1e2c0bf47858f1a05fa3b4c78902fd1d9e3c2817e80a31da4028400b8ece002a3afc75f00151dee0d185730b1220bc439877b0246052443886e50e0620b443e87c505ca0d42891c1b10b7e448a906c04909f20f422a1c5750a8514fe2ba853e8a1715dc285450d8aee1432228c57908a1113e2bc844e88ab15e422a44b7876e12da2c3c5730b0d16162b98584a12306a484845918af616428dcc1bb2371434e1dc90d2a37b0ee48de51958afe46528e1c1bd238546c61d291b0a3770efc8dd51838b9a460a8b7c5ef22dd075e0dc81d680f3188c03c5169877a45a28b8c67922e145761de915ca27b170c89e514180b24502883c1b9220d439e1de90e6a2930ecc8a4514f8772453a887c3b9221d44261d4910885230ea4148429787520a5a0e8c1b903a111ae2c0846a847706f411d423f837a08fa11ec1bd04790f3e1dc83ce879b0ee41e643cb87720f2a1e8c3b907a10f261dc83c888570ef42154425877a1092211c3bd084543960df90e488cb160423244638b02118a234c58108d10c861d38320864b0e9c1924327874e0c9a265c3bf09950db61d2836c86cf0e941b341f7837607da0f9c1bb03e507e60dd81f8848306f412042c9837e0b22166c1bf0599134e1df84d2899b0efc26641f1837607c21f8c3bb07e114762bf851c8a3715fc28d45198afe146218fc3a7063d0c8e1d383228d4f02cc35342d1837e0b42165c1bf05950b3e0df82ce848706f412143f387760fca1f7c3bb07dd0fae1dd83ea87db0eec1f64427877a109a214c3bd085113461df84d08a2b15fc28a45178afe145a2a7c57d0a9d47c61dd91f0a3d70d048f551b7877e46da8d3c1bd234d482e2e9917483ab06e40ea51198afe44628a6c1bf229944961d391248fcf01143f3431583760c523d0c0490f4148262e5869ea40f016c0fa520582d2034407c47878f0e05fa3bac82b0eea)) (q (ReplayFast.packedGroup 6 0x4bc61d283a705960b242d1801121ed4bae96d82e51a8d4b9e14d8bbaa5cb00fc20983cca5bb4b9c90f8d1525d6355c08d8ce725e24b942e392dca5e3135427284e71a9e356c2e8803f07a14b96975811b19ce4bbc90f8d1500664b9c36292e501d2463c42c92f11a8e4bcc6ad86610d154bce97586db25cd4bc61d283a705961974337868b1ab54bbe1d283a7018603141648d46a5d74b9c394873725d61b7a976c32f161d4bae6a4921f1a2a080c97492e50e52061c2e592eb1626440420a84fb16160f2458783c31a9d4bae6ab92e5032a1cdc27d8b0f0a56147c5858b11081a146a974c195030e047a973d2e5074e0c141a283311a914b9696d8d4725ca345496f8d5b05ca474467352e5a5b6351c971c2d505c2352408d8ce6a5c303d434c839ca5bf00f42e990f6a5b70e941d392daa5bb1b6c6ad52db85960b2494285a30cde004467390f71ab60be468a523f893648fa96cc38323094b5e372883aa5ab0ddc07e86af056a0cac18691850f761f423f1c7e3038d4b4e0de81bb052149ce33b927286171ab415a832d06154b46775904105f23d5a6dfc02923de36fa0e1c03303854b3e049819f029549d60589274a59b10fc7835289834e02b4944858aa5971d4434c86dea3f71d048fd52c98eb21b7a963c1230dca0d428d4c39323514b1635f8326a5871d642519100a5831d3c95fc1a70922162a95ec7c710814aee2e483c6a57343b428d461b8346186a95bc26104b638a295ace6704b23d6a871d0e304b6096475652b3821e1472958c6ab0d994abe094816ca55b036406a819aa55742ec7568435212d4aa6208877ea54f105430c4c8f8dca1b8c6474caf995e2a142388a64995f122c23a8caea54b0e94096819aa54704b41b54ca7994e11fc53752a18c9a02ec234526181fa498294fd2851cf111061ca8440a53b1b9c91b529b88e2122c2418a4aa36304b48d85299865628da637d1b110d719bc351461b82461b9c1a987c90295186630c859f0c3507b60968c6e83d3193451380bb052a21ac0f381e907e211aa07bc0b703da0a52078c0f101ee00a294bc03901394a5625d8518a52702044a652918946499e3269266a51f064c193528d8c560902945c7c902914a262298833900620ca943c2b522ad4a0607e9280a50b033c1645283821e146a8fdc58723f61c0a940c5770d5e0ad418687c110f549fe05680ab18091c163a08704a4fb47bc14a526781760a52930c6af0619492e23391a7144d4716032806921d247140145217a4c220023c2c785100d47d691d814a8f931e043e44dbf84560a4a63dc7cf0f9131de0f28291051e1ccc63ac1930649316e8c787a6979712ec88c4a278176485a182ca27055e31dc182846d18f6316c3208bcb18ea1d6c32d4c7b88ea0c12631c03b237e00a2628d0731df613a482a4c418bd60fc229fc7cf024a1b8c0bf85050a7d2f2e2458304970704e41b44b178b4216c435142c1845e0b02566c14b0f021f5a182c30517060a94513495180fe253601c80a08bb31f8c1e34305944e0c142ec8acd23ea0abc14e8b1718ee2f2c8ff8c7b2496254462083771299254632192390cb525360b081590bb20c146df809901360ea44a8894d20d601b43008c51221e414421983c321d24184631819b0ab202ec212524ba3ea2c5c2ec9243842a09f291fc75b2201458e0d5816c959b091451381a5060a2b34157829d18ee2f2c8ff8c7b22c6023c91f8c750eb6405a91fd24b2489458e18291ff22c631ea8ffc753202d458e2ec8389012639c2160c2c100513f2e2e7861698df08a48d44825824620924a7c129025600a243ec1050a3520961be8fca8ff7208c3ff4441825a46a2182c305144e17644a8894d247e0aa415782a5053a2c5c63b8bcb2486127424d864318b602b46288c7b17962e0c2ec81ad12a225344a785550abe31bc63186a107861104620812d10fa08a48ff82910136059c0f283cb229a220a220c4190dc61d0c1bb812724b6209441488210ff6200c3e5886f08861104228915706a6458c38183d724cd48fe182923f144e0a945c182a9162e0a745e5927d0132026c4a8894d02b205841d4806d0942160405d87f6a4fb1764306827d0942082405d9108a3ff04b443e822923fe05b40678273008e47ba93dc6b90e7949e607a816ca4ef106493ac63b08a549ce339873ca4e31f5c41a858aa3ff04b48ff526b8c56090a182d26b144e17644a8894d055e31dc154829d162e2f2c921830518f5490e32183a90eb615ec30085f503a6472c39e855d187719a43514305944e2b3493582af18ee126c62d829d1796190c1528b8305522c5c05685790126067c182924318810c161c481230dca49b43bc915f0f8a1d9c3e9835106a64614182821918760794148526f845249040c691a8a4db048c1ba814aa4d7289c93582a9162d49ae5668c75144e024c0cf85d912a2253491f874f0b120a745e583a90c860a945c1924b18f61d4c300860d0bea074c25091cb0b0202ec39e82930cd208b42dd524b970620bc8af819f0bb20e24925814b18820484092822918de1bdc1b552458e82162291cc2290e421c941b5818d248147fe11492410e5a0daa7e5c6e506a51a9e2bf8fca8bb348fc8ff8a272472289c91f92450d4e1d6c0d685d9220149a642b87d28bb348fc24d8c5b015a1274628924506de253c2b085550abe) (ReplayFast.packedGroup 6 0x330427a81b304de34f468c862119b21e2c2ee8439086634ac6988d2f08ae02042a2842499b303143bbc77701d11dd601a80c50eea2162423c8471a6a13541d2816b073a1c4c6a084e919c603448684cc59982336466283a525d133166628cd98756348a662cd1b09ea0c0c1d283a707521c4c0b58d4107320b641378bbb05023462423c4d71a711a261d283a718620dd4564468799b2341c344868719811e2613a80a08d0f4bdc1d283a707520b2494282cb0186007c2d5865d0b62168c33782431a3233149748d411a6a349c67183a50df61a1c0b583988d0f137c1228d3d0c4235841d884f50366211c42c87890c6a1a1c2ee84390ca21b146958d31081218426b0c4df101a12dc29b843322ba34ba662c3a50b620ea41218d191a8234d46938ce309be13d469182f705020e941d48bc3177a0ddc1ba8bcd0ac62ad2344c3a5074e4c2c16592f10b461a2467091931b960eac1088db08d130e941d382c90596168c2d883a9003e090c32e80c322764c2c9968d0709ea4c749988689232633446628cc68d134cb4985913b074e0e9416585a30b620ea4164801f04864c74998865d0186341c97b87310e521c543448d631ad64c446b0468985e213d431086890dfe36d4662c28109d200d417883a7075233145dd468989ea06cc1d383a9179a30f44a981df06621e344298688a66313d43988729075232fc67591930e2a33d4175932ea63b4bc4996931d042633c298ec3a5074e0b2416585a30b620ea400f824301864bc489d930b1a0e4bdc27a87310e524c746688d6323261c549988db4a65f1bfc1408bcca63b13d4398872907524cbc8c98715263a37046b5933185020bdc37f8bcca65f0844665531d8e621ca438a931104223662988c4e9006a0e9417b86ff225e310c42c8375262144ee66e913b263a36b2993c26d1a294c761d283a70596168c8c983ab1b9144ee10892f09a8b1e6c0f04d079a0e17142df8de09a0f0e941d393310b824b847094cd9856633642e485c726393366996932f1a0e4cec997932d1a0e32fc97b8cd9006e4d0c99b4d079a0e13d499c86c522764c9c0fe8d44a64f0e941d382f305924c2c994816b1b95351697b933d264e00dc6a2513b806e0e941d384e905f24d0c0e487970f2a463c425868b0cba0b44061913b26514ce697b933909be13a49858e08a67300dc99f934326720be40e48797231e4d1409e80eca68f005c0505345874a0e9c99482c8a6734d0c01b93271a8a0e941d382ed26714d0e0fe84f4a67f0e9c10b8344a5d305ac1ce4d07874a0e9c68382ca896b0f1c90784b49a0f4bdc68392e92616344426e84f5075216c498c8ceb267e13fc0fe828115f64d06503860b055e303a99fc5b1263233ac2d185ab19e200dc27a81fd048e071c3cb87e1078e0fd410b8616a5d30ca4974533d89ca137c703532781864c9a99dd30b19c14ce69708db0a66f0be499a81c8a65f4cb4668932f19f14cd627080c722254cce0ff8d44a25f138432f912ea65f0acc97b8dd9265e0914438933185664c72997cd151ac6091c438931ca65b0e941d39284843f077c10f878ca65707f40e45319874a0ea498c53298022007c04f51ab84ce071a27ad1ab09e94c9e06383a5074e4bdc168866f1c114c960b3809ea3570e9c1d4820f23554c8e4f2829d16c52b6614e8ad8a3ef13a48fb53218b621a7a98fc5d903914c761d283a71bca4b846be531b848609d298cc07f04854c5e0b58274a62b0e941d493138c5a022c1215311a31e03aa987c75f0f1e0722986c5a9084d4c2e1d283a725c1437640587e882ff15e4058817e99234a6c86e8c9108ea294a984c017013d4c1e13a80a4a60b115c06653038a8a4572980c05907e14bfe88981caa5fb04f437d839ea1a7174486952fb8cda1a7297cc4130efd434e27b90d2a5ef0e941d392f581b619e416852f38b9a4bbe20792eb807e0f32971c5cd21a547ce42286349a9315142b64d15874a0ea46a44cc5866203a48f9868a97930a745e444f589ea345410a8cc4a5c319bc165519986ea310a6a3c081013d339e1a48621233113d66738d4725c613d410b8cc49ab7172c3514d5782ce43426a9c16d0286353e5658377159d352603f823a89eb331427a8d4f1aa60c146a4806d0efd35560198d449a9335240ca81871aae047c36484fd1ab5354e0ca8729030e1cdc307877f023e13f436f44f5832a061c08f8cc503f600dc2e481c90f2e1f843c7880919ce13d46a34c4f8bc60fc227acd490e521cdc6ab84f51ab61b7c364830489eb3314032806900da355c62783050b9613d435185ab0cda354c6aa84d7078d13d626a84f5078e35542948d4b8cce032425a4c4f998a0194034806d1a920e941d4860b0b9617e41d58d4b189e4b846a94c4f977e0a7c6274d539aae065439b83f91aa60fc428c866d01a246ec352855b01f14b6e39487370dbd339e66281fb074a0e9c16582c9229a4a1433780c31aaa339c6ad84e105f200cc2e38d45a2260722662c3a5074e4bac68a8d451a8e0b2c8a6928525b619bc6aa8ce7198a356c1228870a5cf072c96ec68b1ab3212c3ca4d45a5d6345497192e6998b0e9c1d492dd17760e9461892eb1a2a2de410d8d45047601fc6ac826719894b9e1d392dd160e0ea497352eba5be4bc46a381d51a9e4b746ad91d119ce4bbc01a84e925d6198415e87750f5d))) (q (q (ReplayFast.packedGroup 6 0xafa678c04f03c133b630a86170c8245ea675c5e5062133763e3835099b3178c1f74cc7a1ba12c265fc2f504c6072a65ec5a903e930de316842898630e5c13e4ac98aca15bc422c12f0a9d203e1aa82ce86230c440fb47e183b6071a3bbc777101d1f36889913c8f2f041428b47918112022c1b5478b8d824aca3a6c5a10b3e115c1f7861b802e109a2ebc03703950ae6117813506cd0a1e06482db057e0ae40e5421b803e02920eec1fd038d076e3ce879082830e940b4828681d715148dd40778eea1a1c03b814101d6076c10d81dd05b60b8467a41dd8436172401b84d50bae077467a45d78436172401b84d51a361e5c8c785d7018a03a22ebc4f5074a0ea430d421b8b9200dc6768d7905e6346c3cb918f09aa13bc88f8d8a83b7172401b83a5074e086c2eb8d791a361e5c8c781db0d1230c42b183771879076e0ed8d7906ea1d3467641db89ea0e941d48bbd03b62c240ca81870ccb085c08f45d789aa13d41d283a90bae33d430dcd1919b233aa2ebc5c9006e077606291131a3503ae0a0807709aa1dd434381dd0bae186c6648cbf01d6338230dc5d704360dbc01b84d5074a19940b5839d0df615742ab878b09ea186c181821d19e1186e27a83a5074e0ea46188ac9177630e461b82810c351e2e2e486650f2a212c6ca8d750d1e1b246c745d78b9200dc69885d68e9b135407646658b9200dc68d45d789aa13d46648cbf19960314170933283bb1dd40a085c9006e01dc26a86870bae332465f80c505c203ac670913f222a0772075c66105c203142e4803701d609143a640eb81d613d22ebc775028201dc34385d68cc71d241d6861d998a1b322ebc38f0b9200dc1d884d509ea06cc0ca87371a62086c30e8ced19d6343c68882510c4219840e5878f0f2e1e343f085d70bba0f1c67e843908660fd46818d010102115c212929507d51876698821b071e135430e85c9006e198c332874d843a072a332c38f048e35ba331c5c9006e087412d81ca8c3b086c2e4803709aa13d40d98d5f1b2636541288851266a1e5c6c587e1078e10e42198d871b0a15148b48d8f08ae0fe46c0421b843633b417c8d9483bb0e941d381cb039209140fd839b0d320d120a0c0770eea1a1c0a040eb83fa03aa0a0cd7d19f20b8401981411a36170c6f041419afa33e406282e10066135488940778eea01dc0a081dd1bb912de00f80a085731eb43c741dd99a21a1c6be8cf905c20ea40ee8bc3071e0a166b1828109e903ae01985c701d607220eeccf909ce34c46f2414180ee1dd43438141197e0a143438cc903ba331c06282e10b9200dc1d884f5074a0e9c1d48c35187e2f0c15c81db03921e3c3cc81de83bb0314170828503b90ed63b387d083bb13d41d283a7075230d461f81dd178505060a08d23028212dc27484e505c20ed42e48037268607243c780051c1e05ac27a81b3074a1c4c1cf8245050221b4272933d1a9237d225bcd311a22138c68543b5871e34ac6754141871e0504675838f1abe0b841da84b681d70e943cb8795231e212c07592fd0d1912de1d48bc305322dfa1dac38f1abe031417085c9006e091497f438f84de34520a0c1411a6233b46ca82f909ea0ea41408bc2828334c40a0421d818a444a0a0c21b0281077610e81dc84370b8c1708d10828305041d283a9187e2f0c10d8b7e83bb172401b83b10366076c0ee930e8283172401b83b1048a050210fc0c9043d05060e581410f1d0a1e389839c843f199c25b40778eea1a1c03b8d791b6a33d466780370b920b840628d1b0f2e463c6e4821f01d610cc09e8dbd262a020401c9306843f33d42728dc4828313d40d983a5074e0ea461a8c3f17860ae410f40778eea1a1c0c3818f00ee33240b682db02820a1a183c43319b9077e27a81b3074a0ea40ef428784fa08920efc1df03ba1e2c3af861d00e2090a142c4e519b508961d2822196f60dd454e414184ca337203bc7750d0e341c67c86871afa0b6c27a83a5075201dc66c8d6280ef031401982db09ea1cc43949315263237446f0861d0b4216c41da85c303fa346c3c787950f321eb43e181410df61c5403b86c50db63674181833a828313d40d983a90d4a379433086ff0f160af40ef8bcc80ef00cc16d8cbd0b86099468d878f0f2a1e4c00287ad0f9a211403b8d63262a4c646e8861d0b5218d421786511baa10543084077818a13d41a486210442089415f838f057618d4143828500ee198c332874d02820c1c41f4d2b89ca35b268dd32b09e9341e1d28d071a5633b416d8c3f0692346a695c5c9006e0e941798c3f06e60dd40e58797231e03b2683cd071a4733b42728d8e9a0f341c68d84e51a4610cc7064d239ada4c546fa4d1b99d6346698a8d010866343a683c2db19c713d41d283a919b133163ec88688eeb1a1c68d8775198a338c69182dd1a4e13d41d283a9108e346466cc34919b133163438cc50236347a66cc28117791ec615f87b10f15211e98a8d2f086634f23bac6871a4e346c6628d1f19b234d43338cc1108e0e9408d8ce325d2330469e85c10df634c46a082e50eea1a3266cccc119b2338c020816501a213c407c4cd99982211c69588591a62350433082e519b2341a698c3a51a6134ae66083a5231e34ac6a08d318e264ba2695c3a505ca209c66c813d0731341e2e283a50d1a1bec0b5839e99b319842e280350762) (ReplayFast.packedGroup 6 0x3d629dbc2af13d54ece57193b315c10f863ee876107c10c3e42e88690f761f641878171075949661ad808724b14ed61ad8240a7670f5457353b18fb20eb29d7c1a927214eb60c990e9275701fc1475105830a057c882828ea7530f542864aed95da0aa44fb53a7835214c49ad53a5860a0a7c1988b6327462de2427c84f10c94e3e15789e4a71b0abc4f75159a1224564867535b8e9e49c486751c1853e2da2797c64d094938ae15789f89c531b9c8e04c7996c60a844f24b8b853e0abc4f145d182d6028a145cc791c562e2c12f85cf1e9e0a9c152828b0c0a4e3a145c25f049a3cd42d0825d00fe08fc1458f2f040217425c5c72518f238ac39685cf171638a41d585cb0e2a4d6c7ae4e298e4a1cb42e58715176e38a45768605271a2ed2714cf4f0e4a1ccc19c86df17692e2e3928e2b0b421cb45c585cb0b9a1c54318829f07562ddc7a8864d087e10cc71490e71ea94e462988dbd9b7a162a5c5c7251c561cb43998f4f0b961c5431893910c0a0a7c5dc8b7706622e2c9d1c1e519f938ae2e58e2aa28311640664e2b8e5a1c9438a91411c554e8635686cea73f1c5415789faa283085c12f914104be18c49c84e2b8b9e38aa9cec40d2737016466c4e2b8b9a38aa9ccc47f173d38ae2d08e2aa72f0abc15589c8a72b475c2c55393825a0da29c8caf1055a27ea63cd3910b9631e42e783ab1eb531e610b872d0e4a1c549c89393054e31e29c9c72d0e4a1c549c8914127220aac578838315b5213e4278654a723173c7b4538f944a0cd4544538d97024e2e3408335203118ce3198b8f87060dc45c74f6f9cde10cc7354e319c623dbc21b8e2c9c6310fc2198e309ebf10e421e8e2c9c573d7c21f8433087238ac7b1938b1ec942f621a8e76971b2e041b88b8c96f7426c85e84351d612d7e03f80a08f23034c1664633970a0ddc5bd45d18b421cb4392863315da1c5412e825f049a17447af8f35086610e49a78f631eca1cb422c8791084d18ce576863316bd4e2e22c90e6a3ef0b948fb538780b20fba63cc38706fe31e28a0d387176d09768a0825f04ba38e28a0ce2b04c23da2053c45d2281011e02380a6a70f0e0c5c0535b8dfe2eda8dbc12901b90a1e33382868f9b00bc3e64dbfa5a636fa8a9c25522a5452e8db914aa27316dc89c43e98d720fa2897c2f7225d220639f8880a51311fc944477b86f61dea443c2e5110d46ae06b935a9a0300bc8d54ce7874a3402129c25319cd49de0589276a4b7049c92d522188f248820f5c255270d042e08581ea9a6313546984cfd820633f2681c6411a054b1e1be92c683db0e4c0f6524583464912436c1b510d921460d88850a19f1d3c867536f807a4dba9c4c39b074604b41b651938baa464a9c3c073270b188411153838a8a10a29c0c16901f10fa62dc85b721da00a41f4851aa6ff032c07c52838d824a0a9bec5df0bc21cf2972c5cd25c94dee2e6910e910314b444053798d5a0c329bbc2291a1d4dd603f807b05254dce2c4883308a94dc600f801102c2027a9b7c215014d4db6399872d0cf647729b5c06107d910ae312842aa6d3179c1f7536780ba066a9b2c483090e121454141eb83d60c929b1d3631dc20b6c761536385e60b747a55361a6c20b8417c9006a6c33c841718edca6bf4d7c17182e11e1d4d7e76c82f91ffd4d7610a921ea6b706440c79359a4e60b3a9a4c52726914d5e15a82fca6ab18b4045855b08514d4e32285baa6a302242a68428a69f01fc1205229824206349144d3189b6139c2728de71a62376a0a5c12502954d360d181488297068c0a5526d834249b29a5c2a7055e27d29a4c74725614d1617c82e51a394d0e2818d4aa67f031c0628d8ca67b2d142938b48a67701b464e53398cde1a7a6bdd3391a3a0bcc6bd533985c20b746925337840e01ba976d2ed186937562bf85811ba94cd606780f89a9b0bcc6a64ca78af616046538cb6a66700e403f809ea663031c26d80e8a65735640e4431180ae0c4298fc03301d14c7634c856aa633059c2b35311832e0624987c0df023d4bfe01b931ea1a3059486852fd8afe160468c52f1a5e20b541738d7aa5e3366c16d8d76a57b0b341b652b3853a2faa915c4ef1a6146f62ea91bc907f05a42bd857d09f620fa8bfc3031aa134d62788d349bab345c8f88d2c9a5f15ec2be84f71baa34ba8b8c57b0b0212828a2c7130d491e163c28452a27f45b4694513b823636ca6aec57f0b0235748f88df0a23f19bc889c0cf059d4376108916c8baf17242eb480f8cde203a6eec57d0b0245a2697d0d30af606240c8857d0f4234ba6eac7130ac90f7e02785dd07bd36f68eb86ce9b63081c67e41d784e2075a6c2c16b0e2936062d884d29aeb15f42c0808b0c5a10aa41fc7130ad1113633782ce88971134225883e83af174c0eb4d5f8afe15f46914cb98afe160465c8d5f195611fc53b4d6b88fe29a2654c57b0afe16046548a7508e22972654c48b0af615fc2c084751951358637392bd250d357e2bf858108fa125452e4cb98af615fc2c08ca91972120453a4d4983521d3c371838325b249a43814d418502078269ac57f0afa34aa698c66d236d34be0b685669a5703442664d23877e45c268cc05907d9343e37b813906d5341e031922a9a07126423448818ae619fc44091d70d9934063a9914499fb0cf41924cf5818a198417280e922fe)) (q (ReplayFast.packedGroup 6 0x4dca913c2a505324f8442f91f3835e16425bac9f9053a2dd25b4cb69053a27aa5b8cb7113e92b662948b9093c706a43a7922706664b62053c0a70c8647cc0fd8ad913c550160828f82a80702f40cd53f78b064fda9ffc383244e46128f9c0a70c8618048f9485f854a280a3dac1a907023e1238bc2b50d5a0bec38b87b302ea4ffa38bc2fb0f661ed43e2885f06a21c5c365540190c21b2a9ffc7bb26f14ff608293870a354fee4f6847713d54fe6418882f10c2215c366871923454fde24593ba869f11dc29581a3069d042628d81090a294fd6041823ea7e7496c3fdc7fb24ed4fc623780b1172303f45c853eda7da30449f7c68506094fb6340867f17854fae42b87fe97230f543578b90a7d30e0c8ac53e78d5a4e42726c68313f9092e726824aa7c30a645064b6b853a2daa9eac29d16ed2dc614e8b709d173a2c36653bb93da11c44fa53618aea35829afc48b08ea300a94bd0ef0b11486e5ec82b517d1478e90d80c086131eec184434fa3c61612184c7c506120a041a7521795b247cc4f1c2a30536278a8f9cad913920a644e54ad985520a9456c51e5821e0c9a8ecc4a5214947068f28588a15b1254856515ba73227da856c47d13d942969b08f931d7e0b947a3502f8e82161a7f3c72527752e4690b845497170e248ac448fa78e2e2a084c10909a111e62478b71172e193423c8b9c891f123c23e91c10c9a2e427d5c74f1f0b489c8674e8b90ae217a5b9c74b0b1521b69af8f84909b0e049df417b82f61152424d3c717160f62053c5a7014d1f86298876b88ee4efa384c35f0335195638487d289273f9c7338e5b0866397a200c38122b10786140886c83b71f8467840a795da01b40538aed0ed6076c32693c70c9a07841ecc9f7053a2dca0edc0a70ed6076c12d82590b3e173474283d909463a8a1ecd3871d220fdc9e541db8946076a1ebc10f0649076e0538aed0ed607843028bb50b9627dc5cc8b9f08f616842cf864f04fe07ec2de8733042e083c9c383d703b634043c7879b1f560cc49d18b8683b707ec7458e611c8233c419a81da87af431481f8fb9214a0bbc67881db83b607120f0c2a700da2e2c326884304fe07ec2de859f276e124c9c384010b9a085c302820f1c560784680878f0f360f5c42484a322b63eba1ebcb8b0c9a124c251843f20ed07865c5864d09264edc421827f0caa0f641eb884d03c21e6c3c781c5038e0cd401b8e5a909b128c72046559716193424984a31d1510062cf8b8b0c9a4e1c24993b703f616f431b85cb042e18141078e2b0e8a195442687f3080240bc3cd878f038a071c19a802f1ccd40be5c5864d09264edc421827f1092128c7dc4401a05e42b436484009a8b35143c7484987b20f5c0f04843855e27b241bc4910e8e4f82249c493172212044f5476b95da01b43b547f7a3e61e4a000c843109200143cc8001038d1dae3b593c70c9a128c2d280a715da1dac41b93c704ae096c123806523b219349e593d50fed20de153876a8fef00e439d873920d63f5403f828d106e1fda3b5c08f0c6e1ccc94b89f717320a740d28b730c9a2e7c056847b01821dac3fe845507a60f5443e8baaa52f2bb4053873317164edc326821700ca4da49d184a327cd476601c807d23b24a5a9f3cb8b0c9a124c13f81fb0b7a4eb410785cd0c0a38ac198901f1f5600dc3f053e1834e14c42c590efa1de03027d5cfab205633c62ee8cf0a7bb201422a4493892611e44f653cf8356028a9d6c2af13cd4e5e2919148a3cf035c9e7416f83420e248c2414f80fe4a5a0a6c14d02de053a8c1c46d220144167c18454a1e703848f34f8387a6146a576d3a5272e2bb23bdc7410ef531ce2788d5698b30fbc05b828e85173164512847f18e5029e053828b27c2173c9e3864d0c0e4e6c9e58f8321e60fdc25193daa1e743cc8c1428b8516029c9f080390b4a1cec39c93c7041e496488293ad27b92c861988b20a78f0a9c9e353e580be07da713c1150335092e713824aa1e7098487953e385ca3aca7c2cf851d7a0b947a253cb854e4f2a7c6c08101413dde8bb83269c5b38b47bb4e399eee38e421a8f8c9c5b09847164f839c5e09847c153e1814e4e9615393a4a7bf13bc28c53dd833602cc0504f5f9ebe3ddc21d8e38a7b73e441308e32a35b03148d653d980c607d2125cf3b049638e29d5c0b32755389e130824d1c4d4f5e531847115054f56152846f14c54f4e1d68cc50d9d4f463568880a4b3063492c828ea79f0d5c16753cd854a28929e5c2a514a91df63db877ca78f0a9414c8a0ea74b0a9415189dc9ea71b9494040a78516173c05393a515da01b45cc8aed06de167c3998605176a1d242e6820f00ca33f44fb8b87053a069419886ad16e60eb47a8864d0faa0fbc4308f5307f21b3a9d2c0a705164e949e353c98e7e1a0436653a586de0d0c5da806d0e920ca431b87331732045403289f7053a06945b983ad0c9a1f5c5cf9369100a02b423d851b274a11529e3c0a715d94ef618a819aa74b0f545d540a78b9e0a2c9de85a30e664e5c302820f014e4e945c593c718ee0c941908355020e0b3a9e3c33506562e229e2c80510cd43d687a81e0a2a70a048a953c3855e27c27bec3f91ef94f0608a851aa77f06a49ad513580fa44d29dec217272d4eee25193b9835e4402053c6070b9a3d6c7a886531eae4edc0538f5307f2) (q (ReplayFast.packedGroup 6 0x231c8ee4f3585320a945084e29a5621ab4518451d87a61472637c5731c5247525dbc3d324ad2e1e371812518dd2dbe313823c8efb0a94541414582461a0c07093570efa051248ac25b04b23882489c2591d21240e1268f34912b4adc95a4207840e2edc305920090673e3c0fe8fb6891f195c88043d988ee0f54419858a876b177c30a4207876a2dd4489848f076a029c10381af0aba157c1ec859126a62da45b790a7170e14a439f8903122a22540d083890662142c3ea918492070ed410381af091e244c2ae83d90b222da4053935316de14a42af8b87214e485c081833d023e4c8c1d184fb0d020e2c83942079226029c3998bb70c7a18fc900934b12064d4c32083b50e662dc45b4938d25d60cf467e8895248e4c8c337833520924efc10382f51eb120ce4199256a5d70ed49758b6ea71b12449fd53538c7e190439984bd020a507428d91dd00360fba9a5c06d24014bae44a847912292dbe4f8829d16dd2dae05884771721240e4818531282212f44844903972e240c48085270b7612f45ca4913876a2dd448981af076a2edc2c88b6b217a14bc5b4528b8d5a27a25b5c3b5122606bc5db859116d242f432093230d0648ec945833516d54a2e1da8bb70c82480448981af0b222da485e93230d0648ec94580a70e66491c975886b07864262945c329067a2daa91dc1af0b2218fc320941896d71d2448a86ad0d9a219c40c923b16d60a744f48b6ea47727b44f489f0a44306841c083ac976f123c1da83d892270ed45ba83b5176e244c2968b70971b13148ca4913876a2dc41da9323066a48045c68bb70d064fa448981a90e8e19041da89150d5a1b34433883527ee162a48acb65053a279a489cb8d0c7e18f4053873302060cf41918913035219043968725112a19bc9fb935b06de1c52489c6a112260b0c48a5201876a485a5dbc3b521792e3624780a7176a2ec45d29201155e2ed45d2852d0e5a1c945c0833527d22e345db52018a5a2e04200c3350801456e2379276a26f480438148fd8b5616c432748958c7e18f41da80a7112a23f414e88fa970f2e1c4d848fd8c7e18f41da80a7112a477414e88fca17b2db414e89eea14f4f544fd4c6f829248ec8d14b8da2b20dbc5c68715025a31ba110c22107020dc45504f25a19e1aac96b87d0922b0e6c5c790189227244c48a85ba970f0a7454d484f8e7e2e1a3a2c7450d0218c442786ca970f068c5c34baf82460de48c44bab837606fc1904b8787162e1a5cfd17722312e1e34093f90b0d243e4118840921b177c3094843a58e0df4091928a8c97177c308448f8ca20ed424745398c924d4a23cc1a90c950ed6326864308f22e7c2bc80a7121a243c8ce941b0e6627dc056853927462e1c0d284bd175603f44018bb50662210c5d8855d0abe15445db8aaf175e0e248c281250769210e4fb81a522b6192a401c7250e66210a325c74f0662149c2c5850b106114e6326864308f22e7c4fb80ad2836192c31b8733174a3c9429c93a30c1e2e1c5cc93fd08f62eac2908b908e3f4f743eb45398c9a190c23c8b9f015a029c486890f233a506c39687250c6e1ccc5da93a3035e2e1c8808331034a1d24356846d0e3e2eac29180fd0a1614e43ea8bb725b22e0238fc1af220211b42bc919510fa131433683d3175e115440388030fb21c7c1d686e306de1c545db48018e7e19fc366476988f62e4229cc6ab0af218dc28588010ed220f422985390aa62eba792c64308f22e943268b9f13ee02b4053890d121e4674a0d87250c6e1ccc5d8915b1e4a4e8c1a1860f170e1b7c5cc866d0a562e448ca8baa9e4b190c4fb8bb1034e19348ad8ba5173e02b4486890f233a18dc3998bb50e8e14b42c58831105a1ff422a83d3274621f45c38bab0662142a63bd067217a415a5b9cf2509ae3c22426d40f172a2e6c2918b9288f311e439281af22021934321884d094527a607e93a89217411c89b9022909b01b4a0d450b90c2142c33e92b088f311e49a5474b8656213223cc74b2836191c32580a70e4a1ccca0f84790a5614c49c68e2b10870d0c34986de88f3029c3258647283e1934321874b07ea129c13f847928361c9439982af03522dcc418882d102e1f143fe939f1086242c1a191950cda1b7a421c84307ea079419f93ad064231dc1f589f1056619bc161821907aa488485389e9271e40ac0bb82eb06994eb60f2833f07ad4e7e3a580a70c96190c1fa86108e974d2ca0d874b0c1e4eda3a5d39f2836191c325864d014e1ccc7158843283e4e8c9d6874b0a4e4f0a3a5c6ad08fa1d2c15781a9066227c45b9883110c2142c33e86cca73f4e7c323864b014e1ccc715941f0a5a12f49c65421a83a16ea9cfd41b0c8e192c05387331c56507c9d184bd232a4eb49c6866d0d5a0cc40d4864d108611f43968725277e22041b7939ea83f0abc44a541d877e0eec28a5251837e0efc33c85ba921727b44f3925113e12426484890b0b75506e3218aeca8331ccc9fe46af86624e82285c6af01fa1cb439988170f7e142aa0bc33515b5505617b8f9c9e970b947a55413a8222ecc2928baca82314c42948ba8a81f503c2948521174d503e5d0852f17595036409885d0d9d502e23d80ad1721142e285926109560acc33d52cd8a4e162c4188861274112f625e91949c3f3ca49668e1ea8131c4c3504895912a224c2dd540787a6) (ReplayFast.packedGroup 6 0x295c2378a649847036c26843d9860a288c50c89fd1436287c3a383d8891f1ccc247820f19f91d2e1ce8274891f1c942478bf7035e440432b864f2859123e392874b035e123c6114fc3977e2f045e2940b1775308e7e182170bbe30ac3088bc9066a1d923a5cfc3042e177ca1f86010cae1d2c61190ef853a0cd41988bba98472adc1824585a1de161255bc29d06562f723a5c6410e96029c3968725034a0a743a48c2322b64a6c1b783810e2a2adc0b3942526be19bc77582dd1fc1456e0d2829d0e92308c8ad939107064efc9e98bd898472f1c5dd8bbf178211fc9f3474b8c82308c3a5543f98562f2419a943e9f871c947e181af091e4a6410b864a9f874a6410b8fc30c02195ca265299a5320cd41988a14a5334a64182544d8c8218f488790e7192240cc81f8433203d3f0e615943d066a30ac51a86ad1f854ebe2378a1aa2b70a749af492597be301c5fe940b1839247614e8925123a456c4974ab7956e2b048ad8abaa7232f7c6148bfd22b71ab4198915a9f8b29645438a3914ce11dc3568331275d3f0e615874921aa2a0c0d4936527213f067e18fc108663f12a25c38927a71ab419893d2a87f50d43b28610946b50fc51a53a18e824dca944c6810d0629c28adc1a72741308e320829d26be18dc1828c27180a1d3c94493bf08320e0c611855b185d29ce5278a0914ba456c53953af8e924eba9d0c74709224e4294dd3d322b21ab45ec474b853a0c14613929b158a1d2c5ee528b8e9251149d081a110ce26ec4df89bd136e2064945538da89645645118a33271a27029f8ca57142228dc53293f114f1271e4e38383071226d24e3c9c7070228a2a25c305138a28dc542929b0e9524de14e8936a8930054011809ea88f1ab45eb4769853a49fc5ee8bfb180a1da460d54458e92132466293a0a88722cc45a91dc924b0a744925441853e22da5edc29d17b550fe14f89fea87b50f44fe4bc9855e2f22a1ec29f144950ee50a8a1f1452285c356857725ad193e32794349517284c14f8a8aa873125c9dc464f9856193ca1c8bf9855e2fe2a1cc7250e6614a460c81af10fa1174880542d98561c94399864f21aa14a40d7910108ba21f4612542b834250b29c6c1a10d5a50b29a9c38927a5435686a8a54a56f3064612d2b714112a0e6128a8298330a7460c4c25855e309260cc2af18312a0ea158a82a56f0a7c53b4bf7a86a180495b9439271a4d4c14e8bf6a6a74e342978529053a305c9a98c0ca71b0a742968531271a4d4c5f85439a86e294c297852914d64d4c53a54378a4e14c42968a4f26a6293295bd435286e309c95b829d17f5309e14e8c26a56f14ac292829d256d50de3998a5711762a1445e852523ba14ac53c84bd14dd50d66159435055e30942988bf8984b0a746125435a86a2a0c2988a54a86b50ac29890d5853e280a615d43521aa0a746155435a1aa2a22a19ca252442270a9d0c6cf27421aac518543194c2294c1ea8a74a85f288c1c089c0a85b0e049e9542b853e2832a14d08b218210cc85854118026008404f53ad8e664eb4191941123b9392e72182811c95509e5fb829d14a54c26006930897f30a745fc497b92f611c42418962a84b1cb439283970e2a158c35154238e5a1c9438a855d0d45507e191820b064d506e04393dca83300dc0198f0689931d241d643e98e66507428c91dd09920fa273ace7520ca10d482a5411804e0b3a2f3c5e707e54fee21a8f08a7f31cb439287150aae1a8a9e1c2c127864f729fbc66f05994f4e3a493d28c971d943254fd99f760a047ec53dd8c4e090a9eac00f039a48ca9e1c01f059d4f062f383eaa76f3c4478f84331e054ec639687250d2a1c520b9c6ad02e54eb60859138a573507495c4ad386e20e041c18ad2a73f09dc13e8391048524863378920a71706f40dc827692e325c49c5939f0a4e259a4b8c971134d4e7e298938a99030cd4640538d8a62149c5f94971933214944b8538b932a14a44b6464f8e761cb439c872526fa192c2d0864e92f725ec237896ca6db0e0c9c54acd83420e045669220a6970dd45de4ab987020dc455c4ad187020dc45684ad795ae0a7c975c38107062b1a56bc38107062b5a95ac63116f5489e3128426a403233c1c0893e87b306a41ec40a7840e029c9008643274948060539216a3ab01f403d819aa063122c23889d49c9b276c23b89d48a1b01741f7417b8d560f540bd850c90bf0ad4930483da70e4f02409c0870335029e03680a7040e0a9c1528a890e664f1c9d18a350c9a4f2c35683310e92298c31b8a2510260dfc53b852908de05ca40dc52902e72e444f481732762206a409c73310fa1dae2f39386814f081c05387330c82190c31f863d0ed6160c0d785911e6a489c91d83eb10260cf40818bab06460a9414c92b5140a28242dd83d5058619bc4fe837f066a40c4809885f0735204e91d86430b06489c31e863f0c8218dc152829923aa1d244ff92b5140a225c50486ad0b7615e429480fd13d2142c40d8813107a1f0442e830d25620acc33e936d10be284c371880114161304503485f8c8615747268a068ed7190c32082071e6a0a64900806d10be14c415289fd140a0dfc19a876aa56f306c9a98c10a56b0a9444c5201854a28328eac2a5066227fa853c50b10793ede298884e970f06840708b869243494427f48c79242247c8ee48c5918a))))) (q (q (q (ReplayFast.packedGroup 6 0xde435087bc86f31aac2bb86810e7e18dc2a882af191e44da0bcc17117922b5c61582c10d0224cc24780a7109e28d419681790d420de413b81cf042239a4825806d079210fc813437982e22f246158a35065a044c053848f271608bc1bc874504d61ef610890188e8b08bc0d787250e761ce413e835b03362b0c56843799266498a0bcc725022606bc49980a7091e4e2c880855102f209dc0e6817d061a084439d8739238a047c09a806d223a02d4251430d8316064c04690e882fb189422c842282f3044c0d78933014e123c9c5822f238a08443928933022606bc053848f271608bc8e291010e761ce413e835b022a066c22f8ad082e3044c0d7848f014e18dc399943d0e8a29140b8856115160dec372887b18561d24a1e9299146a0ad43e0817d02f21ef49bc41718e8a291408981af091e029c39989c318421574a29887b287a0384615868306f2048c94c8a350d5a4d5c15a87b90f661e043dd918902e20c32610ca4518561d24a1e80a70c6e2a2c1ce86e504f21f2c0828103256e4a649408a348e8b044c49980a7091e4e2c427874517d70e4c13e8279039a073c117925f2845213e399833d18591d16615943d1516029c247938b126633743a48113253228d4356884f0e8a50ca568c06501792b0e22f91008e8b06bc3928637220211b43a2484f985628d43569299287a2a2c215c6810e920c2ea0087d482271c94615848f014e1cb4541874702262f240d3842b0616213c0d583970e2a09e4245867d0f961624082810310624adc51a8861065a4d22427cc2b022610ac1858a8317921ccc14e82af066a2b445f58ac3219e048c3ea87d121e61efc3e28c0f109e28d419e92470566455c2ab8c209833073c13b484f856a49849bc9287183203ec94a8c2086172a0c5e487330582213c185487b820630943e5c73b0e72189c121941b0106066a3e0c6ad065a0ad443d87c10f9649769bc835182ea0d42427c681034e0a741578383066a35245f586e521be517c607442b8e4a044c5e489331856029c247938b0e761cb439c873319ba213c1c9827d04f207340e78627045e497492f85bb085646d41968cfd1469497e39687250e2a19bc1b4813124bd10ae05387250e5a1c549c585390d464fe421584f709254976053848f271624cc66e884f0726084413e4cdd8e5a1ce439981ab025a0e44951816d06d208bc07980ef24ca43a466e92a4985b040c923810b184a29fe161938b06aa4f0c0e6827c86170c2c541484f8e6630ac541811306172f241608681053a0abc19a8d491586213c92e8c2085830abc61641139506123c053873b0e720b0453f8a8b061606ac1cb827d04f2158c9aa86270486506c8de8083239a066c08181132532124a185c0a7091e30aca1e8a450616270a924c20904ed0c2e1bc812321e6514c3a38733066a48843ea87d10f7e1f141858a35067a040c92382b3069a0864612cdb104ed0c2e35682b5250e0c2c1869261069a03ec6128281252a282a53fca8318562914372943d06f60cd40d492d90fa6215c8d142c1a87a2a0c49980a7091e4e2c39d872d0e721ccc1608a8b14fe06ac0968391254605b41b4822f01e603bc87492650336337602d80b919fa23f41664a7f938630ac5418681066a352420085270a5a3094a298105252a337453f42c18e4a30ac3a38933014e123c9c5872d0e660e4c38a827d04f219f40e6822f21d249240d48587106221849ef935f248e042c160535f98564a649af53df86520cf49afc6cd0d5a28d296bc72d0e4a0e4c38a91b10cde5092924c5270a5a30949ef945293874d7c4e151fb834e4922363c6e50e8615cc0d48589105a20bc41c92d710ae1f6438186c7219d437e33f852d23f5291686f8a44a8d3286c23b8a18a85b2a14a168304a8cf183464853b1a71618fc31e872d07264f9c8e58b830b754d2e14e934b277d2e0e39693b10cde2e0c2b35465950a2714a058304a8c70a7448c47c78af21f1a9f3c1cf04f94f161ea8529278a4ac2662ccc5279126de35689b6980b024c23a8e70951b299414e8c0490834f9c54647c78dca1cfc35682b510821f1c96354618e6614629e2d3c524ad078e02781e298530a746144bdf853a2f7aa2fc29d0ab2308266ec29f14151ef666e87bc97b70acc0908368946b2f6c51a492597fa24942948c1ca8bb2834530943124ad516e294852317e11da63b48bfb183614846084fc3978a2efc2948fc294730a740d2830527ce2f745f692d5183526e61c083711371206e3a48a3914ce29ec52c86ad1035511e14e87492562511c3664c27916a0a744974bc7853a2f1a5ecc29d17b12a166138a84995b11d465654598d021cfc0d2833525b23314958545785e63c82a2ac2af28a930b614e8c2ca8ab0a74607545394da0a7c50352eb834e0a749ad92eb156a2e2c5e6544d8352162a938c1a924e206a49ad944d14520ddc50b47b5937e1ed450f43e9820a0fa2714c7470e5a18dc0d4858b10622184a1d91cb0cfa38a4366543b8e8e06a42c588390fb220b4a26943aa8a306a4a1f544f87064d6aa26d35b25b229261b88a48a87f271c9ad4bdb855e2f6aa16c583151a32bc0d4874f27fd24de49b88bca8171d3c3da4ac5853a2b129f3c29d185d1db63b680c09b7b1d1c35585271b794976293852d18324974607448f80da123a9afc29f13654a6e1f29282a2b7) (ReplayFast.packedGroup 6 0x6a450f852707b338a41b7935a82e32274082860102e247721bcd2990616044c32086370e662a145468a11060a291c51b8caf01621d3c0d482b506e20eb43ea87d70f7e20149308455280a29e2185c17f0226029c247938b07264f9c13e8279039a08bc1858c2707d10c2e24781130616029c0bf839327ce4b5c1ec837887d3497c8ee43d98e8e069c396839323964f9c14e90ef0916162441c87d907b248845c188c487b3518c9d8437982fe029c1c9848f02264f9c96b893727610c2e0bf8113014e0e4c24793e725ae0c2c61393b086170de4053817f091e044c1c993e725ae06a41858747253209e4117827d039a1cb48e5867d271624742c483e910620f644308401136e1b321f4c747109e16244df883907931f64910437982fe044c0538393091e4f9c96b889d27610c2e94c80a702fe123c089839327ce4b5c3208caf28c905fe053848f06f205fc10a83e8841312f4a10417f82fe044c24780a70e66082419e924702160bec1df893728c64464613829d127624ac293945885f70b0c9c583c8841305fc10482fb0e9230a45e38bd90d5a0cb434081a506164b6217dc20902fe0de408980a705f60a74877848b034e1d1c320847927fe069c3a386370e662f0405694070a3511e60d387470c822f3460380ad08f2502c56344798e5a18dc3998391025a0da48a6851d26e50bee0bf848b02fe082487780a7091e4e2c08982fb034e1d1c9ff90ef053a1904a318bc50c9e149c8ee92eb07224f9a17dc48b053a43bc23c8c1d1276477429393e706de4efa104c17f06f2044c3208a8509162104546927f060a082431b8733156e0e0c86787d7100a4412104c30502fe2104542848b053a2adc1c18c1b277e14940368bfa82ff1ccc17d8cfd014e123c1bc817f04120fa613e8277073a0c260d587ca85f705fc17d81130c8218dc3a4830914c22a1c5198a23148615e41a8c3830f810c260bf82fb2532029c089848f06f21904184946703521d24938835106de3e121a8c733283a14b431f863d271618dc9f382790b761f2c25e81ab14e228fc4e386c6861305fc17d92990226190431b864b123a1f1c1c18a4885f74a64542884114220c141c18a47146e433c37282b5033b1f443e28351061105fe089863f0c7a029c247938b0e661c5c0bf833d19fa491c161819d06aa49220ced3e70b764ce4460936d113905fe0bf92990e2e0de40898641091e029c0ce8a87141a519c511864114c21d2431b873328c2453417d8391138248843eb88051f06495a17dc3830e5a1ccc9f38369288604b409c84bd138229f45c38a6a833b4a6438b81130c8206741b79467219e1f5c41a81a90e9216220cec0a7091e4e2c08983790e2e4a640bf81a9033a190431f863d27ce09f413c81cd045e0f64a3381a9289e0bea1ecc3e9286d0bee3968733118216ec25e8a7128c214b48a6939328a106763998a29142a22749e88a1d097a18048ee417fa5321c5c0898641014e18dc3a483d90f7a05fc1c889c124421f5c48e880500da51720bfc7bd14ea28cc07e8637022619041bc871707b22a1c1c18681141a298494c848f014e1cb439c93e704fa09e40e0822f02fe06740d089c1254a04b40b680bd06d2017403680f510d650c482f417f87064b643ea87d70f6e05fc5ed82fa8f7b18dc08986410e2e0f6494c80a7091e06a448e87bd06de0e4426493bf0fae149c41a8a7b248a26fa48ec1130c82519a3dec1a90e921ef49ff8a7a8f7b06a4293884f287e4a240d5812d24f10f665118a1f0a4e01b41ec471782261904053848f27161ccc49b942d06524a6492382c302160f2653f8c1923b90de6053848f2716044c31e863f0c8204140818379079228e4300871724860dbc3de484f8e8e149c9ca93488f7b18345fb829d034a4e44a2c93d317ad1c5ea3187170b7511e614e8bdf08f2307238bcbc70c9f0a745e28bc1177611fc23c43c986f2040c08281130c6e4a641e4864f0382192c3de836f0e2d1f1e3a487c714c22a1c5198a430af21f023e3c7490ae650ec2938a7b148228c43e0c6e50f811c5e320860d17ee51147e281a90d0228cc38b8a428f7b060c0c5848f0f7a04440b647bd820a040c1bc83c92532044c32094670c6e192c32087bd14c227045438a330f8e290a3dec7491c521d1629387b48c9728a450b83770c95193e082810306f20f2494c80ff0592044c24780a70c6e09f41b7864b022a18340888bf71dde3d641708fe48c97288c5148a1f142e15cc3a38f2487932a144208305148e29e451b81a925a90de60538113091e0de410a8103271609dc117860d00d243a448e893686f3040c94c80a70e5a123c0bc839106de044c320860d17ee4e320bcc27d039a040c07f818b271609e41b4822f059a16dc87441719446287c23c8a148227044c05381790ac206bc2ae8171091e0de43e58277039a0f240d7873b0e721c94880811f00da4dfc22f84a28793029c08981af091e0de40b887cb042209da0b8c171179230ac0818a35065a0454036864f0c950de60898179014e24cc247938b17d505e60b88bc9022606bc49980a7091e4e2c160817919ba0de43e5827904ee06bc0b48211023d0de66158637020a040c95b8a350aaa15dc39f82af0706323c3e092b282f330ac0b88bc905821a0408981af091e029c56b8179073a09f413c87cb020a040c95b8a35065a)) (q (ReplayFast.packedGroup 6 0x26121afcb2d08e22cca1a8c52319350c3e5908b5c86172cdc597852d16650c2618490972136136484943098612135c27190ca8613433426e90c685ff19e461142fb8b8245ca104d3db04b63a8c12c93da839b399c218903882ff4ab42664179824a4d3206dc0db09fd05d6068867a82e749148bc882482e34a542b54145853a2efa089c4c10add042e1c18655244103ee24780a70e6603ec0d7810b10f6044c247810b01f6183491d860102e205cc3208637053a069487782091f8615842ae8ab909921f5440b87bf10c205d40bc8bd717ce2afc0a28c0882f30a74a2d86ab053a511c3418bf113d22f520bacc0117a6217c5f14173a5321904053938b0c6e05e42b0855d02fe26e40ba81cd149e29a4341852f08de05ca0e6c2ff251505d63a48a3d140a29745168a4b14b60ad435585290d0605d4366417f94324ebc0bf41798e92190431b81790af2073417d8a7b14820d4451842fb835e1c948c186370c821d240bc83090abe4a2417d82ff8a52148c52642fb8d5615e43a486cd10ce217440c8805107605ec52c86e51475073631b86410e9205e42bc8a29142a285c44e8a1f14321b9435691dd0a52429a0bcca1b14ce28f452e8f531459042e07d81af0226190424780a70e761ce43998179067a040c923810b05f6008c05e819b06be0d5c13c4179839a044c07d860d247619040b88179041318dc14e81a521de1d247e1892525b21a041c187d50fa6218442b87030e321b2a0bcc171039a03ec089848f014e4a640bc41cd81f6029c247938b07264f9c13e82792846073411785b724bd05e60d787252306183491d81af0c821cec39687390c6e05fc10483090abe0e440968555251209f40bc816d06d207040cd80df056602a417f87b90f6620143dd845514e60f549308a2a861318dc320817f0e92271c40d868102e60c244df8a4f244214bc3eb8a69100a154453943098af21d242918529149a26ec5018551034248840588a510a7e1f5a0b9c74902e60c2451889bf0d5a187491043098e924f1495889bb079221a20b9c74913fe28240b98a0284131d245338a5d14961a042bb86ab0a524ac442e886910761f64371922114be15544de417f943628544fe8a1f143202c456c4171822603ec306923b0c8218dc546830502e249fc23a829d02fe30bc2ae876882ff0a740d28ab718362fec96c83d50e3d05c608980fb0c1a48ec320863714ae29e40b8855d14de14849f84171822619045468a11016203ec91d8a790c1a295c51b9299060a21043a1915b07aa18dc22a8b91100e14843ec8a6f2442157c4e240fb814e123c0bf80fb02060c2c187820902e20c245e3829d0e920cd45f48ac10246024c5664309867a1ccc923810322ee4464187829d0916069c1bc833506124d6c293940b157d0de63a38bbd156a048c1ba91fa82e3082439980fb19fa044c081833d248e0c2c053848f02fe0c3c31e93d502161cec3968739126e2a142458ac502e2458433791cb06de0a743a78bed024647ea104c0a7091e05fc07d810306160c3c19e8733248e0acc10483791446290c4e0942f0e920cd40d083ad0fae1f443c087c5175e455c535855714f90de610481130c8203ec0818733067a491c18591772232029c247817f061e0de423c833528ce06a43a3874526b50de6053848f02fe03ec081830b061e06a4104874702261904399833d248e45dc88c863d27aa042c9c5872d0c6e286c50b89fd113a26d450f81710a4e1aac9d68c6f1442519c09b858b0a9e20b420b87fd24e90c2e07d8733020605fc24780a7072636c413e420981f60cf439992470566042c081817f0226190424780a7126e2a141828caf05f61d3c0d4830f08f2291c4e28589105a20bc3e2915f22ae2ebc540855714dd05c69c585a3039e4f0c13b40fb82261904053848f27160c2c07d81710c0208246138bc717b20de48ee430f83560e5c1874145812605121bcc32d0d5a18dc399829d034a1d245f48c0324360dc42bc83ad1ac21f5460f87bf24c22e3460b4209814e123c089830b01f605c40bf81a70c020a748778379091618fc31e938b0e660f6408282090612433c9df87d10a5a1f14a0e851917aa2f9494391dd098a302a184c36f06122ae21ecc7470ae618dc1ec85270a5a2f9c5eb8c0906e21ab42ab8d6118290f663a3935b0b160dc44188be7179e142c4634379a1de0a740d3864127161ccca318bc123ba11fc32784bd020a2f0c296934b26b62ad41b78308861f1f2c13c417181f60c2c0898641150a122c546927f060a18dc399829d156e2fb45ee82b506e2433c3ea87d70f7e20149308455280a306a07dc30b02fe044c32080a7091e4e2c31b929906f205c46138a61141a28cc5118a430af21d2435682b506e2358453e80fb0c0247742ab8a6b0d0605d4366852314ea1314a3041758d5a1d2442e830f0f761f14140937902ea0d3207dc6ad0e9203ec082937914ea1eec2ab885d14d61a0c29186cc82e30de494c830b02fe044c320848f014e05c4a3381a90e8e190431f863d271618dc39983e90c020f641048479075a4efc3eb852d100a146c5038bb714b511e61b789b906130c2413c43d987b201b4a1b43e98e8e04141ec85270a5a29a42b187b487b306a41ec41718c82519c50b81a90c7e18f49c5873302e20fa43008209143a14b49ad836f06ea09e418489b487d3) (ReplayFast.packedGroup 6 0x47ea1bdc59f0b561a92196c37b065908ee11d8083102530b62a384ca985330a47588e8708723a92064c0c9057930a6614843b087e4312614d09b087a423a613c5f90c0a16ea612c16904f9308e0e08ab91fee0b8478541098efe0f4420385a30211308621d843f1f21307e26b84e31d553076811904309be3bba60cd16b087a10e4741450b9832142c85884371d4130668608ead086242ea60ac5a90b42184a5ddc5ad0b4a184a5b3c5a90b4218425b1d2830e8a0f5a17ec3a90eb6190c39e4285866a0e0c34082fc849b2d9c5b18285074a0ea41268bbb042e306457b4bbb9a4e2d8c60a86871afa0a1427a83a70752367418182d5177530665b18c150d0e35f414283a707522bd415a8af2849b2d9c60a86871afa33445b182851ac609341d283a904e208546da834915ed30565b1824d011e2dde9ae827696cb115c9ce4b639bc20e941d493131ba22d945b14b6789ea07f49ae8d2696cb0934136808f00ee059c999424d9bc20e9412691a71a2a37445b1c43719a109366f083a5074e0ea46b18285049a2d9c5b28b7716c64a1415a8d7c96ef2ddc6da83a707522d941d28b6719f230546be82b516c530561d283a707524bd49858dd91bca0e6c1cc84e10ac62db25bbc3a9074a2d9c398872906de0ddc1a48b771afa4c2c38a4b7380764dfc0aa911c96bb2d74794909709be431a5aecb7309ca136c849436382060e9c39e832706c646aa025c04b16b9301e20a84a08b2f171c99583c88b2b01cc2c9c5970b2a164c42ed0f50445165e0e387bb0f1e165c00282228f7735140e3432d865a0ad435686e50e7e1a043dd885d0d951eee3dd87c524b9300e3a280bb00c5205641188148d271a6c34985ba8093012407c4137807603e2099c137026530062d886a497f347d43814bf7841e1862264c70324d2132210ec1c3006608725f6c1390dee0da25f5c5cb0d492fa635a919096b3276c2468b5897cf172c34e4be5948a19b433481950a312f8e0d7923e87cb1c9439183e497bf1c942314133826600a25eec7570c161cf44e086ee97b7178c9804bd98a2e14540c9873308d12f5e3aa93b897a7206c39e4bcf831a153a5e4c13924a91bbe37786f30b752f1632090f8879f01241e74bc18bc21ae42dd4bbd8ea6196a5dbc545270616c42654045808a351a5dac04321ed2e9612280a2973f059c5c34b9989e246ea5c8c4f101d52e3690783c6970f00e46a34b83903e1fa25aec5d507992cb601f8413042e01ba590c0d10051199e35a9194857b199c15e41dd8b920772580c04b21e1125624a848118ad2b660d48faa95af00f402b933695a30e9c35b873c9587022c61b406380c62b0a563c5fd0be216ea25bc011096d2b160098021014107e686b81f895732ae417c82e31dad2b0e2f783ee95831af428d4abf86ba4a3255ccebb05ca3d0a52fc6432212297c1484ab78b52168430b4825a4e60b2a1a9c6e7024e496c63d83528f93048c41287c9259d2ad62e392e6951b4ef48844a87802e02cc0fb9108950319fc9f74a7f84de028a53ec125259d29ee33a86710e7929ce439824094cf02cc1494a5f8166090252dccd90bc61434031910894934dd44a64a478bca07da522c66b0cd21cf2521c6db28112906376836c947b1d5c80b4a399b5636a40cd46b38d661ac42dd4a37820606bc35b91eb0682047c88f92c890831b044204a358682446a1f2c3e52322064c2344a338d6e4e8a518c5f70c06074a516d3e31e6528ae35a851a853f0a7c580829d13b928a6a2a945294430eec02c806922cd285e1f593c10bd61cf250ad37d0c2127a65fc90d493972f24a1e429f855e0a7c4e549c781e603bc1d491ef033604ac93249c5a5a600a48f780570529270e4ef82af16b92706009801b00dd017602e83ec937f00cc0e480e3a22a038a4ded38f170126e62d58610927724ec15782a5174926de9e589eb055e2e624daca89054a2ed249dca6d054e27ba492c52113191dbe3558529275103060d280c10ede0eb248ec2a72799231e2d5850c918b01bc029805908d123061f8805d21f121ee314842290d317cc2ff81d290bf2e7c8924841821e4a0c88c87451eed20ee39687210cb5206e2fe85f103a5201e08183268f8f17d430081d28f8306bc3dec759220103b62e484df018e3552073c03f00dd000e076800301cd1ee62f1840d0c291ed606380c51fe51ece27484c48f6316fc89747858c76495a3b4c5c31a010f5e36083d68e8b17bc9ec4739872a46c238fc187220515e62bc8784836f06dc3d845d98b0233b21a8c5d906a2328428f8c9c88bb11749b44717887a10bc72f46cda0fe187630e8439087a10bc73e468f8d1e1b1e3638439087a396a363ce61087e407a347d03f204a10ec73345878e8e161a32ac42f20390d462ec852d06a1176664b8c990a4e324a29fc53f0bb23a8c1278f908c9f265c4cf84ad1315192e31284228c6f093c262461d8c3a10c421d90848c3b3a142168e9a8bd3220c79184e509ae3c9a2efcd590d1d11e602b847887b3177c1ec8ec48bbf13742748ec08bb314fc7ea45738bbe173c30a453f8a7e0944723453f9c66095479c451d95de0cc456e450b887a10bc74c44c58bae172401b85d8897b135c7cc448f818e137c8c644798bd207d220bcf9108663e1a1f4c65f233d0f6626f8f988437004410d43c98cbe1a321bcc5290a5e))) (q (q (ReplayFast.packedGroup 6 0x1864005879d0f6a33c42a2820102fa21ec8bd8fdc844b4b9421f84371fde03347de8073009e0ecc0d980eb1dae00b421e8ff1049a35fc32b82bd05021e9c3d1800b0f3a1ed4678854503f60804211887b1fba45ec55b410da5ca10fc21e8ff1049a35fc21b8fef08ae336400b8061084a15340cd858f0b3903ae21f92e5087a3fc421b8fef102a03ac08682251fda115c66c80170849127e042845b08490896972843f01d63e8c21f92e5087a3fc41268d7f1fea10dc7f787e90b1a04340be8a351fe6140c5618fbd044a108c2d4849e844b013c2ee844507c61e343f6410da5ca10fc21e8ff10b1e163421b8fef0a8a152c2a6810d08b60892086c43f25ca35fc126937d1fe63fd421b8fef021a3fb42818225010a109c24fc5a10f6108961268d7f223904369be8a1719b21434086819a81d74b9421f8fa3087a3fc41268d7f086e3fbc07585370a8a152c7f9849f044a44447fb865f1fea1364250844508ae3fb42ee804f0a06331c1f14225887e4b9421b8fef1f4603ac2a28ff30a961fa4415843d1fe209346bf82250b3a111422b845b083e10847f685dd009e254c1f187ed0f521e643b18619142a07ec2e787691e851d8e972843f1f4610dc7f79109057a3ef4989823f06d20e441c9856e8b3b10fc21e92e509423fc224fc65708b2127a112c24d1afe196424f845b223903ae0d987e9087e10f49728ff1086e3fbc56185651f7a188411287630cb21c3c24f8ff7088a115c2df8fed0bba013c2ce8ff301d628e62d585a30c2116767f683b30cbe16723b1c22525ca10fc21b8fef15863ef431087e90ace05a42b2843d1fe205f40d9824d1afe28d47f983b714721cf4385887b1fee111422b85bf0cbe3fb42ee804f0b3b3fd42ce85030ec60f8a51cc7e90e561c542e58c3a844b1fa42b381690aca1d44112872b0da21c52112c43f25ca10dc7f78d7f049a1fa421e8ff102fa15943a883bd0e7a18a42148021044a12a251aca7b01d5254e2818ff4905715340aa8566904f081c8a082768fd310fc21e92e51fe210dc7f784d509f613c47fb8ff31fea16fc32f87a11fda140c3f48fa3102b083c02b880b807601ba3f4c5dd076e10dc21f92e51fde1fa422280cd22a63ef23f4c437087e4b947f785dd009e0f8c3f687e90f52202c15e84b11f7a14dc56147b1a5ca10fc21b8fef087a3fc43d08fed049a35fc066882b1f7a09542c986170c2a196432b873d15a245ec35a92111fba3e8c148820105022bf22c9c07303f6083c10a8fa31e86013c140802f0b251e8622b939a8f1b1ea415e474d8e9a115c1e6800d001e4c341f746358cbe2ad22edc45707dd175617c87cc8ba719b42a284d0871f172c2e68ff6856f0b8c17a82f91da909ee13d82e105e63faa13dcefd05b63b920f2c1e50529094e35b8a34844b1d4432b8bd283af168460041b7801e00e401e923280970abc50e40018096336c0db8dc502d60002052c4f72811012e706804b1a7213d41d283a903fa1da43c78005057a174c6b6404b9c1a06dc6e280a5049a13d48c98b0103aa09ac66d81fb1ada0a040f587a30f3a33c46f6843d009610146ff4001874a06dc6e2839d0e26383c70685bf0732091437d80a5049a13d41c782711ada34e431081fd0502000431a86530fce37fa0dbc0a5049a061c0c7836f036e075c11290d302d9089612981d706de029412683a50752434c66d8e0d04d2089415b827b0ba74c4c21b8df4856f029412681d709ee46f2129c1d7036e342c16e930b1b1d077e5698d4e83af06dc68583a5074e0ea470782f703be34e401985c704a6346c3c787950f32212c70686ff0f62310c4a98c3d179a381c97b8d8f018a19841a481d684a70dbc39887290e29077e707836f0e621ca438a81b71a160bdc27a83a903be4c9c706932f1ad9077e0db8d0b06de0e940c3818f1aa6336a0dbc0a5049a06dc69c85d5241906de052824d0f42029412681b71c0e13cc0688e0f0b8e0e941d392851b1e198416d836f0e621ca41d48d571c1a1c5466d86ff188600bc617825312a630f45e682b70f1e1e640ebc1df1ad906de70783a5074e4a146c782db06de029412681950e621ca439b83a90956146427c8e0d0e2a1bfc1328c4318ca31b45c28375095a06dc5678c71262621120dbc1c1014a093427c92e304f5029670683a5074e029470781b725c2363a0dbc0a51c1e06540cc8187031e06dc6b685db0f1a34e42e9804303ae371440a82d321ee084451c481583ae338c6e2478d8bb6023c1e081c100ee059c0db85db011e0f040e080770082029470784331bea02040a093068bb710fc66d425384a60b6c002878f22790d2e00282bd850207aa0dbc3a5075206da10fc3a50739029605284dd1c0e13a468580d109aa10fc6ab8cda814b0e941d480a51ada06de98984331be90296052843f0866336c5cf8df4814b10fc68586210b820f041d884f519b601dc34380431b1e198406282e5086602946fa8e07036e1dc442988270f6204f46e28271244506de0d987ad10121e3415e82bf043e352c2ee85db069648dc40a924c814b0b940628661008618842e083b109ea06cc21c84331bfe37d40408545084a115c6f685dd0f1a06dc3b88349104e371409e8271014931ee2d585a30c2d31be2bf927a85a349cc168434d82460d3261bd38309fd30be2e38cbe964300ec59048138916) (ReplayFast.packedGroup 6 0x8b45ee90b3021e2a543b59241108e0ea497e8c7b0cb21cf43868c8f0df10c2e1858cdb16b614bc5a44cdb8a6214ac5a64cd9a0823e4c173906c998f02fc65fd2672739323e2a3851897bb341c9338d18908f1dac42380bb2739211e8849241108e42ca58cc0bf081a18642f1939d2602499c05d864d24222bb492088469613003c9094ab99ef2409c1768f0a939f0044007815b0275211e333917723d51c7e38f82f504f51c7e38f8ec505be3ad238fc2dd05ee3d322ecd36316120ddc58c417182e215ba05fc9cf0f1a273c02c840d00de00f401f803b007200ac3a285e3260217641eb871f156e185c2e5921704fa09dc42381b70cb20d1c1aa8ab909aa02fc5ee81fd1eba3cfc67a8eb697bb3b1c7d68cf51f4102fe10182012532389405f8f3095731e9c614868f04023b2a423c40d00b201bc01c803d242e09dc13e85e30e3e4c049ce876b0cb6115c24d8cbf108e0e4c6474847807a00e413e827706ba32fa38fc40d108e17642f19301020a1dac02c806f007a00ec01c801125fa0eec63885fd0cce1d5c5ee921714f6134408f871f04ed1766206876b108e016403792170bc64c049ce803d0072003c3a292fd04fa09dc55c85d922f616840db835507c60d12423c9cf00b21034037803d007e00e427a824d242e07f44238276939f0164206806f007a00ec01c800f25fa273c638829f242e1d5c3b5827d04ee196c1b78ab9273a11b439e849b030e0654663811f06522b624e7c9cf19372c0c14e89de939f273c90b4af994f613424e7c059081a01bc01e8039139e326c663827d06de2be4668c9d3135e2734298840095f306a43a3848b0b1220e43ec829d075a0cd45794af7853a2be24e8caf713a1331e66389da997f2adc0db4c9b881a0a7c0d78cbc939f0164206806f007a00ec01c81ab164a09f41b7839713c20a7c20687451936273c65f8cc7853a2bfa65fc1ab197b178c650d23f270d273e3b5805900de004497e89db139a27443ad832d139e0e9c0818a9526b20c9a64dcc9b13a6273464ec531066a456264dc29d15f22bcc2488b058a620cd49df4af7853a2bda4f0cb0513c12c961c891fc952b17ac36093008ef72a543bd8b2489d3422c86184e91e39325e0d191c0991f0e441ad92530ad531d621f84351bed31c62f586b526012ae6315835d04851dae320876a84c32ae41304b05853a2c12474c88f053a23a2636d1d5280530f64e6829d15e51f8e2e487e28bcf499c1eb85e707e60a542f58c7493cb27941548ada94db2c3c1548a1c944b30f45368a2498a33cac76182e31dc130f615589f9855e2732384c9df054627e218cc3190e1130ee390867a97631adc96549f793ee4e645d84bd3a4ce489c5e94c238b424c82600c43320652f4e0668290979b1d649164b4b9eea3e5426f8ec28ae70bb42728572960300e41ce827c8d2f1a4434b85ba8fc700dc3f183c695ab3d5c12d903e8dbb40f436e902294db0aa458a49c394da270a567c1ab138e047a536c2ab05522a2251ac185023d26d64da82a71c55285e53682a9169528566288a151de6138c77e4a1589ca139c82c4a0f8d9a25f693380cc92a712fc27f482b8a5a147c5aa4827873a09e240ad02109b2409a3f6cc1f1d4e137475747e984224b7a3dac47512f91a368fc868c8f6310f471f47a98a8a15aa3d3c29b0552281a3d1c56f0ad61e762a284fe8f33007c05e41f58b6207d23c6c2ab05360aa4507476388ea2d0236ec439208d175621684332181174e32180fa8b3b09f403f82748b27080c2b9c5c925fd152e0d185888a1b040c9f2445986de095c12e43e38d8247921c7c41100dd09866118f7883eb08b4885400b801610fc21e92e5082a3fc20d9c4ef0ba504360cd811d064503ae21481f91979002e972843f086e3fbc21e8ff100163e8c075810d0bca023c130820f0366005c04581f50526195c2b98826836710fc972800b1f46015c0d9431d8c52152c21441b3887e4b940058fa3086e3fbc10785e503ea07dc0d981f884ab115c03142258bfa1aca0fccac3144e10920d9c43f25ca10dc7f7843d1fe203ac0058fa3021a179476b824d1afe15142a5854d0f6a3fcc0d9845903f212a432c8ad10c2e173c1c78f4309c217520fcc5e5049a35fc2c6858f0e7a066c18e820f27c906ce2a6854b0bca033491384a309420a4c32c858f03f21cf418e819a821b3b5c0c9805b08b6127c66c85451fda3fcc25085510aaa3fd428b850309b62b540498a6880174b9421f80eb1dae00b421e8ff1086e3fbc0d9810d010a116c24f8427019a15142d48fbd0f6a3fcc2868073076e3fb4027800b0f4e0af2086c43f25ca07640868fed009e089412a8fbd086e3fbc316808b27063fcc561854b26a211142ee90fd262608fc1b4826b1e8607f43b4878f0ec2254c1f14255887e10f49728ff1086e3fbc1128459088a04347f6804f0bba0ecc0d980eb1dae00b41268d7f00e6164c32c82bd0f4e1fac00583e301861ed4280854504a9164e039843f087a4b947f884371fde089422c8445021a3fb402785dd076606cc0758ed7005a09346bf82bd05021e9c3d187eb00161e741f180c30f6a33c4280854503f6080426986191fba1b7453d425594f6134a112c43f087a4b947f8810d1fda089421b8fef019a3ef40398255009e0ecc0d980eb1dae00b41268d7f057a0a042c987a70f46)) (q (ReplayFast.packedGroup 6 0x16dc01383bd077e03b446482cd059e2f244a380910a5214941828949040b0d0435b92c8812304942bb80df07720eec1df889d033e25040a48779040a1d9c282907907760efc74680911efd08162bb85090ecd03b608d820501da0eec11385031e8a3f7c7ff80370d920fa2113c3bf1e92164c7f1409181221312102c0ed07760ef41fc8cf91ff103b61dc83bb077e3fcc2818fec815f00746718cc680f30eec1df878b0206261408f81af00a322ac4c48525055e149c4b2898b0c12263200ecce30b6e009c2d2867d0e26273c34f8d01059a0b3c1aa834112aa0efc1de8bc9128e1b8c1a38205128a22241b783af077609442818505095e01e400e8e2f1d7a3dec79b803100ea10fc31193310e0e1dc41298877000a1d7c0ec8051015e089a00ec205128a140c00e8015077617241338e17231a03b41fa912084cf01640d5889d0126232203cc3b907760ef473d8f6d1f9241d477f802f049e03a462d807884a30efc1de834706021b141dc825121023f3c74090211ee6093c03c87a50f86080c19d4251877a0efc68582511c6a10d47c44251877e13141338e4904a23aa2685c205128a0eec1df852507f20ff44a490a10b1e0162133c3bf098a093c1338fd69a0316dc2d283b9077a0efc34f8205128a34042818ff31caa10d48004d0187720eec1de8ff91fda33e621a8e5099c7135401383b9002a0efc67193810bd1338e26a85b70b4a4512663d1cf1285323e3f68e82939f13ec65e49338d6e0c823b6c12d06cd16162c285a5002a43dc10a8584829b05340cf876c92530adc4994585939e023c6718167191e22744a08585129215842af89291285161624581a70b0925060568cc71233250415d8918991f273c6718167191e0ee41de8cf905e63c1c78a84331e5133e64e78ce302d60ee41de905520ca10cc83849298b6e169426a86a5125133d615d893299db0bd41798f2a99c7008c00a809f139f0ee41de8b1883bf077c4e74b19a5562c6484184371d0533761de83bf19a333442b54cdb8b6e16942af86a499a32f241ce4cc78156227265fc341059932f601380152701323e1de8f8b07723dd42198f9a9807083c8f64bbb804600549924b1988662c622cac02f0b292e2e4b184a1083215544b54b19887e3a6256fc71309fd29ce2e481c693d7450c1e347218e561c8436f41e38bba078a494c3b9077e3c8c84c89159e56137c86447e18e561c523d5c023002a158404f479387760ef408742b787760ef4320849b08c509ee15b827a8bdf0c5c0fb45e7827a15aa2ecc06d1775116626b8e9686cb08a4139431981264a5a15dc64d07760ef405d846a840b1ad4a0e417387760efc3cb4171877e14ac2978521134e199c4ca410f8c82118a086c9290542262a05fc0bb21f501661a092248057103497e80bf07522c643b58171057600ac3ab873d021a32fa015c02b081a02fc15d820516321dac1b2817117ba0ea497e805900de00e401e810f030a04740d781ab221242cc08691250e7a1d4c0b98319073e097218cc35504b905ce10c8ae115de27245758a8f15e214c4248838902e63d9c1aa8ade857717ac54a9387039342cc933410f80b21034037800f040a02fc58c876b06ca05c41d492fd0392043c6738a72821f272497e876b00b201bc01d803917ba2bc40878cbd15d5043e5778ae106ca14c496082bb031a300c05d8ae3021e0ca42f3851c857720e43ec882d0f8a04141d491090d4e42cc15d8adf06324a941918a8f065205ba15dc3770dca48a20e4cb19081a1dac05f92fd02e24e745ee80bb247e08141b2805900de003c0e4803d007e00e4082802b054a276c15d862d16110aee12092a519a100ae05f802b197d0ac615289da83930a944ef410f8a621f845c5836f02da2a3a015c40d021e0ac40e4802b24250ac620685ef0b7a185a087c171040a043c12ad41715dd043e20680bf17ba42cc1948b190ed60ea497e8a9502e2043439e875306ca4b4c0878a6b00b20eec12b825904b6095473b8acf073d0956194912506aa39da0e4cb19081a1dac05f83a925fa42cc54a8171021a1cf43a982fd17ba300c087830114d60814328827f04aa046c8b782b104b609640e08459122a39dc72b82e1018a07243c787ad05760d1c1cd42b1823607045708aeb15e22bbc0e385310f262e2c3d58a8f056212449d3879f0bb1095658c840d0ed602fc1d492fd21662a540b8810d0e7a1d4c0318a6b0bde300c102836517ba0eec4f58255242a124a4f5d12503824b4c87c924b0c5a0d5416185bb112a2bc45778adb0b964db2102c40d017e2c643b5817117ba0ea497e8cc71806018c8598a95021e043439e82fd0eae1d4c10282a90cb2492c10187090f3e0a8c4f589fb13ea26c42988b8a8f3f06ac9524205881a2c643b58cc7017e0ea497e90b3152a05c4086873d0eae0bf40ec82a90e120a8c4f589f50a620ce4848879f040904368598a950ed60d94315810c961338c471c4ad7855227aa086c76b06ca2f741d492fd02190d968c08c030525043660190b3021e2c24120836106ca0432569c2a9136129ae01c921283bf0e240ef49cf83be2b4c8cc4847855229aa0b8c0bf163210346638c0321662a54031876b24822f741d4805900de2b5c01c827d108e196c87c91ff0eb605c4353854d139d05c608781ab02e1211e56b805900de00e413e8c032432) (q (ReplayFast.packedGroup 6 0xefc09f899b0eaa154c2ae8993130a0de44b39439115e25dc049841908b239f209fc8af027e0abc4cb413f875a024c15b897707720eec6028e6d1cd612741fc8966816305cc00e83bd0162107409f89850aba15444cd8993075a0a844bb84191cde024c45742a185760adc49588af0542265a1d6c38b128904fe09e843109aa009c1dc8015027e0eb407c8ef288630e044a2441d803a10741c08385086114161dc83bd077e164c85c44af87720eec26b84d90a0641f223ec3b9077e113e60f8e8109b23a1a218c27d11fd024604882f3015d107600e810a86770cac19d43e987760efc77a85031df10eb60138015077e135420e40b182e60074058838d07d2042e08584310759107609f84d701f23be21f4c13d077a0efc20e837507d2256a20ec13d077a0efc28f837507d2257a1c6c13d077a0efc4c28999132a05c44b3838d06ea25741f4cbc90acd0e363a7836512ee04fc1c68993024a325c23e8609132d0e360d183bd077e2f244ae812308e2470209fc3b9077e136c2729052816305cc1de83bf016204fc4ca899303462f242ab895d13361b94963874106fa210c0a1c7c501be21bc8e7867d0e0504fe05884d5003a0eec1df83e90a4a04fc1d68143071a140c71782f505e63a4c27d8e16871b38d417a82f31d5613ec70e414387720efc1c685031c6a050c740438d87720eec73d8e2f02870e14262413f8a4a13541dc83bb077a0efc2278143027e098c20e838d089742042819074883b0eec1de83bf1ef6140c7c44263877a0efc13185031f123c4c17a84fb2171098e1dd83bd1ef63c3417a84fb213d04fe0a1852509aa0ee41dd813f0a06098c27d8ebd095e3bfa131c50309aa0ee41dd84351eda41f417a8263005e18d209fc52509aa0ee41dd83bf0a0a13ec09f90a91efe41e417a838d84c6131209fc13f034615dc28385090a7a1d041c5838d086a01d41dc83bf1ee6425401786fd185e2ad43c7859b0fca112c20e453d87720efc21a8f73212a0bd401785c70bbe30ba282c14307720efc7828ec1095f098c1c084c4889f042c218c43502970ee41dd83bf02950fa61dc83bb077a0efc4ce8bc90aae257c4d4837d02160eb421a814ba0a6140c82640b182e60074058899502960eb404988b482970e044a440b1816205cc0a583af92ee0d9645782bb053a24aa0a5c01d01620d940a583af075a0fa404988a887d30aec0498898875f0e0448c414b853a052c1c0889c8297052c054874f034604941dd83bd075e4704236846511510ebe29b813d01be4c748e743ad87760efc73685031ce5052e1d6810b0e9e068c09285750f0e1d9c8af882d029610c42a543ad87760efc282850920b90d964c082bb126d0a161c4874f034604948e0858901be20bc8e788570cfa099a058c537027a05cc00e856b01da269c4ca86990832042c09285b70b4a16cc2d681a1070a0dd4484895f0dda472c4d2847301620d94497410b87760ef41df905b0a06418a076c4710832068c092874f0b1220b441080ed0ffa042a076c74f03460ee41df89990d3213fc06f91c1070203b2085c5410a7a1c6c281844e8163106493b863b01621ffc2bc88230a0a14f203cc419230d00760b9801d19c616dc01385a5021632f44c28285131a0eb435283af059a0d0403c43af812202bc17c8346875b1c443898ce302160a144c689850b6e009c1d68347059a0d0435b86de875b338c0858285131a261400e8cbd0b6e009c1dc83bd16120be41778091197e124a142cce30216261436283790a4e25944c491f30bb1042e2db85a502161b1414291cf0e261a7a142c10b003a0ee41de84fb02d20a1446b85270a522374467855d035e164447388df0d024ad2142c01d021605a406f836f066a1d240d083ad0faa1f5c3db8781050a0524257852707d209444d1410b8216046c1d744af877a0efc8f4814912ba2f244c943e986de15742ab88dd133a05260d0812502910ebe08591cf0e2616dc2d286db0d3d0cee6a4826710ea21e43df87d924c205bc4ca855f11ad099e37187430e0509461de83bf179215641ce410b803a16dc01383bd077e0cec08582cd059e2f24128899917621adc1338059035e15aa133c4fb259215aa128c3bb075e273c12883e904ce12bc21a8e5d05da385a257c3bb077a3c34176902884cf0ee41dd901b05da3bfa128c3b9077e140c128826707720ef41df82ed1c3a3c1421a8f12875f0ee41de83bf075e12bc28190b91d56164e21a9094895f0ee41dd83bd213e3a4c21a907c875f0ee41dd83bd075e0fa417790291cba10d480d43e987720eec1de8f6d1ef610d471743af87720efc281825105de099e7b98e35087e3e5a128c3b9077a0efc81a8e63086a4082085c01d07760efc0858267015e13ec1a382ef04a10d1e1dd83bf2016140c7ff410b867600741dc83bd1332042c27d849316120bbc8018e59086a3fda085d1eb12ae235c1b783b9239e19f4389899b068e26542a889930dc604940d0874306562fe47ee843f02150d1e8e785830e26337219dc01d0b6e16940b481630abe15642b191cf0d3e19f419d8267133626544c9805912ae0cac6a4433b8b6e009c02c82cc84cf0eec1df8091015e0bb4128cfdf0a063f8a057c3bb077e3d242818f4481230eec1df8edf0a063b6200ecce3003a02bc0b4809101d9089e364849281db05cc4a2409186de) (ReplayFast.packedGroup 6 0x262c15788aa829305cc013801d0046005404f81670aaa15845e684970292262c03682ab11d905261dc83bf16ba094409f89a30c62267a09fc3bd077e12b420c81ad09ca3c4a057d4490039009e00e808f128a0ebc4ca874f004e098c4cc8335015e235c1c58acd0292266a057c5b70b4a059c2b1813e804f0ebc4ca8945003a16dc013828506ca0b344ab80af06e20e044ae873911ad0d963a886c5003a0d0435b8bb108961b7c46b871307190a164ca89450b6e009c1de83bf13360e0c1b28977015e255c8f582cf1792264c22588d70ad20de4142847712cd112e0b3816100b102be1b28977015e0cac4b3843188ee2b621d7c01d07720efc1d7944902ce157c66d85e913090ebe3d5801c87170e0c34083350e920ef41df81a1159a132409081250dc2153c4c9437980da23c415488ae868f205427184d720890aee0d5816d0543062c08f4263930a14b44cc4149824a155c4c940b18656256200ed35d003a0ee41dd83bf029202c40d6843704c63a020a4c3bb077e052420e84351d52140c74842638a0639ea128c9830c6225fa0d6c3b907760ef41df844a816310fc21980b082f30fe4748414987720eec1df90930a0641ea0a1c9750abe234a086c051119e258c2b082b70aee25ca076c8db0abe15d2058c3bb077a0efc74485031d2d00760b9801c80a325942af88ce803b0ee41de83bf00a2261400e89950162235c2aa81ad0ac2264c07682b70b2225dc4b384190786420426c8cdb210d03b62b0899b07720efc29e8996816300744ca8051130a02c44b38431115e024c1e183b9077e11f47358e81139e136c70a40b1a3e6265c15788ae812350e424b8bde803b01444c2801d056614b4295899912ce47ac4ab809111ae10c4057c36512ee01b445788f108fe0cbc56c409180a226142968999003a0acc8f58957077a0efc0488bc912ba0ad44a240918b0602bc0488564815f26142d285b707720efc0b491450bd101462db85a500a20dbc05780b1133203b408688d702d204fa086c99513361cfc1de83bf0bce2f244ae8123102622ba076c99b0e7e0dbc2af855111ae264c3718125115e067c0498bf90d022512058c051015e266c1b780b1132a157c2a888d713260a8409289770832461c4148783259e22ba058c01d00a202bc0d4899b06de0acc1dc83bf128a09444c980b10cfa0b6417284ff25b205a43eb88d70f0205e2058c993133635248f5832b12ad02be1b783b9077a0efc38985630aba155c27f88d7132a264c06f81a3024a18743a791c080a302bc4cc805113361574058874713290146057805111ae007415986fb133216dc2d283b9077a251434f838b0d02393c82c843520d102c602888d70aba0de44ca40af80a2235c00e86c5015e266c2ae8557132a264c07683ae815f0acc4a280af23d6255a057c74307120ef41df82b5065625740b78bc90fae1f4c4c9878110ae1b8c0a482e50e05014600e80910abe15644cd8995132625141de838306ca25dc238841915b20b547b1401d8b6e169400e81730162014446b8091015e098c057809107720efc08680f509fd04364cd84fb0cfa25142ac8993035601644ab8383067502be04880af13360e0c4a2410ba0de135c82c40af930a02bc0858555132610644bb82bb125102be1dc83bd077e02ba085c9850122266c2db80270b4a0ef41df89950aca06a41b28bc9108a25dc37084710e0a1a94167800b08f902461dc83bd077e158c2ad8985132602441b28977083202be83184d7209d02462db8561132a14b44cc8027128a0dfc1b8890712ba07b439c82cd1806094a028c01d02e602c408683bd077e042c028809109aa147c2b289a917920ddc4af409180a2007408580910af2263a048c01d02e602c4086810b028601442db85a504c6014400e80b102e6043408581430122255407a81ab02da04b41bb893c812316dc0138091059a03d40d58058812302bc04882f509f60d1a1d6c9a907062522131c0f5027d014600e80b102e6043408581430ac601440b8851f12da01b445a82a911e5050e1dc83bf11ba147c29388d511c6050c47385570d32236c27f80df11920dc413188cd08321bb446991cb19e904361d6810d0ac2235429081af119e164444682af11bd04361d683b9077a0efc08688e7131e15542908523134625cc4d684ad0eb250e44c1841921023a5c21f841c821b0eb41dc83bd021a148c29488d512ca15540d68591130e1b3422c84970a1104361d685b70b4a04344c6869d08fa12bc5408504821b042c1d683bd077e04342b68bc906ee2332086c10b07720ef41df8555179a152c2ba86e3021a0adc2bc8521095a2e2c74b853b2102208421f84e310de1d0c38045798706250a086c5550a9615d422c8509057615dc08688aa8aef0ee41df85210a7a25ba2bac9870a4225aa2a5cbcd035a15541dc83bf0b22125c22c8509130e267c29ec63119b60c22284c3b9077e10644ba897f095a18c47548435212511661dc83bd077e1074318864f1d2e10fc840441d87760ef41df841c875b157c2ae83ac883b42dc281909c875b239c085814387062322058c41d016104fe34f91ce816302c40b9801d027e26542968747130a26540d1813d077a0efc1bc899b0ad62f244ae884306fa4b1c372814286f322bc2ab8993024a0ee41de88130126122c442894505e62c2209fc3b9077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42942c780130b4e0f342dc802509fe154426981050cca2702055c57b004a006c2d7801301f206bc8f9941107de154427887fb0f2e0eb4055801b0b5e0fbc06f802104fe02f41c6836f0242234420d814c82430e341b783ad10d249dc9f987ff22be208c42b812114fa2392090c419071a0dbc0df81bd0dc601e42a091a31196048447083a506da43fc3904869837e06e44b488d91322024c1ea8e511c5e0b8c74947fb875a222c45388bf11621fec03c43bd895a0ef49c5485185de0c12256c1b9037a2b1412584ac909f3124626851f188d211603093669037180c2fb85ba869f16042be857b167a2d3c5a881250e9e325c1a78489166218245a94441811618b411f41ed83da15845a841ed908a2c4447781ed06562c7c12991eb223e11042f28697046e48c20f6cb1103521d3c0f687d7106a206c2c448458352160c5aa80f5056e2c4419a858710721f640f648439ed60b947a0482d817200a20f6d0cf06fe0dc45738b2903da20a657e829d13b1206e24589d8902b069c86f47e586da066c14492068f8f0a944e947c3813602642f347bf842645d23dbc5fd04a21bbc09d47ab89e246ca3d2c5e50376172c36b9111148a18ac2dd4793866a331496c4015802a2b3a34bc0150d2d1e3600a927c844b005411241f5802a07d23c3c01516411e0e00a8c268d27005434946ef802a1bba3c0c015178104ce00a81328ecf00544e2474d802a253a38fc0150f8d1c1e00a8a308e0b005440d46b3802a1aca380c015138d1bf600a88688dc30054563430d802a0c3229cc0150a711abe00a8dbe8ceb005493240f1802a03c2327c0152339192e00a8c628c7700548e24635802a4772318c0152215188e00a917c83a700540e9461d802a43aa2f4c01521d1179e00a90ec8053005401445bb802a16ea1f2c49707ca50e22d9c5b31c7507e606681f90c96299a2efc6750a8e134a2ecc015222218ac34945b784b2096c74245b384b2096c75841ad8cc206b22b4c5a30ad116b61c482668b4b0e4c937459386de1c7a1c7c03f071d16462bf8be483bb00dc0ee413f8a4a04fa29ec5b90a79161601b8a728af31d3ca2645778cea30b20f2c64303c90bf62bd82fc821b01fc0864405880a1d322bac01504fe0eb48f745698b5624820bdc52902f5152e19a942a8a7b1aec89c453b8e921aba1c6c3ad05320e32284c3ad053a51041d64505853a0eb2257c29907590e361c684ad875a0a74449447d8eb64ee219fc1bf03760cfc49943b98036004c1dc4477820a28aa22cc1bb037a4602225c52d205d107652083988247048c40942d79e8e3d5c16b8ebe8837229c04988d087d311cc24688a6877f102c28d43ad875a06f496983e9282206e41df43e9837206f41de83bf84964e2c10343bd837206f498b8ac4875b0eb447d82a5112d0eee4818f68877347cc03743ad875a0ebea08938a875b0ebc48f83ad071a0dbc1cb8939122e225c1dd86e50e8606941dc87d310ae468c38189350d0a249c2af892d15b212443048922877706ec19a832b126a094c48d43b9870606fc0dd918506520cac8ed891a875f06fc0de83910ed90eb649882af112d0e360dc81bd04e905ce09c817287170e2c26b84db1dd10e2e8218eed09ca4082084c03f02110de6326922686cb277c4ec852713b50cee2f2820f23710c660409128856f478499e429f85f2214401980e281cb00d406380e5078d0a1679188830bd22452131c5211631094600a86f10dea2b1a0d6c2e3156905ce0df81bd0dee0db20b8c1a309160c620a5c78d053d052600a8193016a02e4590811e8287285c15782ab13ad04fe31d8b6a821b09bc55f40ed8d6e0c92058c6ed0726472a057cb7b1d3a421c21b8e8681233c8426e8f0280a306a419a884e804f3acc76782e31da1008e1c18335219d005600a8584803b106c3af401582e601440488971004e00741dd801512da05c44c48949015e05ac0b3844b0ac615648e7895913520eb44ce867d0676052c1f4935d07f20b847b04015802a01440b9809112e2009c28f852512ca02c4011846d0f2625ea058c93f0666182c47540238e9e06a42c488390fb224fc56c92d92402158c4b9401582e6024401380150a4a25bc15788a4802b01444d28015055623ca00ac05101222694254805102e602444b8834312da2524013801d0046005424280ed013e112c058409180a2043404889a5055e22d2086c09102e6009c00e851f021a262c036894b11ea008c00a88b9013e122c2b189e313550436157806d05562242076c3bb077e40ac281903a812301b4304805102e6009c04882a9116a149c45e409180a205cc01388f30a4e23e2028c09123e6007404882b702e6009c01180151776027c09e855501da0434028813f12c504360b980270a4202443ad82b7003a023c0118015013e04f42af8555245a03b40a188ab08da106405683d5034a478c22840918046007400a809f012204340b98027003a16dc2d283b9077e059c2af85610d3a05242f48964812306b40868173004e00742db85a500460ee400a83bb077a0efc04f813d02ce157c2b0869d0bd2262c4c78631083a10640488142835b04340b98027003a008c00a809f0abe15544d08523130d05262948924821b00740118015021a157c04f410d803a008c00a809f02e6009c0a4801d027a059c2aa80ed035a148409f810c835b) (ReplayFast.packedGroup 6 0x4de1d883b31b9d01269ae8048814b35fc0df8d508093012413480a502363432052c2b304d2064405280490b020b4c25685a71a26339426c939d05be33fc674804f0bba4b9427f8cfb026e00dc1f092ba8567012408d82691a1a02942c085a70a064e7467f4269832202942c080df095e0d3c9ce92e509fe09a42818df105f234b2134c0a5032212bc26d857b0afe16046518cb3026e324c20a8d6b056504de2bf857b19661604651826906de04dc21842b3814a0aca1a7c0a51c220be469d42b39c0a0be469940a5814a09a43898049056602ac3f48d1c814b0d3c01982690e2620fc024922b0566160436d85cb148602ac052869f09aa36346c88661267e19742e48217273a31ec28483f509690d3e1348713107e012415980ab19dd09a69ae8269069e34ea134c5b504d24d741e3853309ee13542c0939d03221a3401982f31b8636ec6db83f90b5e17244f5468d9a6e34b469f8d2907f216bc2e0803513d516d6024935d078e35ec16f8d4d1a2d0f1e134853309ee13ec26a8581273a01249ae8191056633946868cff1a1233bc67d83f9006e17241e387dd0ec216bc16f8ce88a6709a42e580490db64d74159886b1af6046c677434f84d20d3c27d8dc705e634321a7c5cb00921b6c159886b1b210c4627b8dde84d34d741348d431b9a0bcc1698d1284d30c449ae8d2505f209a2188d35d05ea0bdc1698ce485bf08342f2831085a7046c02441bf841a33aa0c8c4ab245634d42d34049826e06446d980491b360bd43464049826e06446d982b31aee4d7469082f919e6033c0b481bf1b3e13e402441bf826e36bc16981371b5e15f42c09169037d0b4e21f8ccc837f10cc6d04191832e062408f85cb026e0acc6bb866f037e1cbc0cb81910e6a20fc86c911f09f60c941b5886b0d4a179434b8237041e0f32159c13705660b7c16e82db069e0b4c346434f8a66344a169c7e902363392159c2b3026e0b4c172834f1b3635ec3f48dcc869f0b4c98882d326ba0b8406f82b3095a1c4c52186db0b9613dc34f8d29069e330c10b8c7b082a10ec699434f8e2615ec2be816b0ad50b4e159813704d20b4c679935d095a3394915871314861b6c2e58d0d1a12135427b869f19f600dc2e482b30b02085c9ce8c7b0b6a0fd41a742d3826e0b4c08d868da6ba3482299cdb302e6350a1a7cb8d26850b4e171883f026e44ea134ccf7026e046c6cd41ed90562d6a09bd35d066607b43fc82d31a860bac69281690f7e375469a8d3704d2033c19487270afe1cd43da86df0a061b2409b8b5509f234a41fc933a85a707b43fc8269019e34d43df82ef05ce382c6ae8dcd02d21ed4281813709aa13e46f385c9006e0fe41e387df103e0cd429942698d1a1d146cb41ed8652065c0c4930f0f7e0ca439a819705a60c942f28bab0b960c8c33785bb24561cbc2bf819103da34ec69b8ce51baa13ec41f80cf223e140c6928d5706d634fc661823104d2083c57341ed8afe16041948735032e0b4c19291f1064619bc2e5818905ce1fec0f68beb09f6047a0f6d22b0afe1c4c3c98dc71b76370c27d886b0a0607b45a2834f152d1fee1948735032e0b4c107832485a70ca40cb818905a6047a3dfc7bf0652065c0c4811e8ff31fe46a182f119c91fe617682ef1a251efe1948735032e076419282d30f6a0ca439a819703b20c94169868d1a6a1efc69b8d431a3a136417586c9019e34940b487f9007634a427c80f88ff316049ce8d2d07f216bc5c1919a8f7f0bbc1738d971b9a033c942816906aa35cc123813709aa13e46f387e307ea0fe497e8df085a70ca486c883f25e234741698d248f6b38441778d3a8193367c0cb8735064635fc19d917f01911e4e3c987b519e60b9c67b47b585da0bcc6cd47939a4233941748d2487e715fc2c083f28e8b0bbc68e468d85b20b546a143f38bc60fca330cd7f05c233ea2dcc5e50c2916d667f82e11b0516be2819148851715ec2c0828a8b4f15f42bf84ad1a4612bc68445439ba635d46b245418a5232ca283c1a90a4e1aac3c944498a06111c2838449121e150a284cd8d0a06360a282c01700dd12be70582f91a6d12b62568d1319ca0b8c67744ada68a365c1708d42888700349a3441b8cbe19841f4cddb1abe35fa1e6c2530bca48c21dec1250832110c3fc87fd1042114c38d8540877318d432d43af8c9e1e321d0c087023a389a19fc29d05522bfa0cec745250505ce2e787be829b02d405c80f08243172401b84dd0d1902ae2e586db2671004e1d6829d1136004c1d6827f0241004e284860b00da0eb4009829d1175004e1c6836f0a0a228c0098c9d1165004e0098be30a11014617c8ed280431ad436f401380a2008400987b500a2004c0558051002611d424391f312c102ae23a848b12f101464538021116e004c238846f116647cc451402187d2004e25683af00260eb414e84af071a0eb40df81bb1166224c14d8391072e223c45088bf11361b94010889f07c60cfc45688bb0d020142010c38d06de0eb419582b5033a433a009c509077a02ac1dc81b90b4e00842da81bd00260ebc04e814d093a109c1e6824b0c1624044888b190aba14bc482414d8eb606e40de853f040e196a090c29b11d102ae1de80ab0a0a226a055c0ab0b4e16e434f860b077102ae0dc81bf0156429424e9411071a04842b6817327160e82090c1bf0372)) (q (ReplayFast.packedGroup 6 0x16ea39ac73520d9097e35981b08493092412f8f3a8fd7047408a84308fd3047408a81368743020c1d042f185e23daa14cc2a50532280a050c43101411f963a681368fbf04943718bf88fbb06340c980dc80930124349409d802602743b9c5e90ee51f3643e86608f7f0bb41788f9c8f6f1c8c399865a8f6b07d42dd40ed820603b23d9cc2b256e14a44f447af85da0bc47c940ed81da0c942f086108f5b0a6c50647a59fb233c23cfc29d149d029605283048f271a4c0624771811202141db475f866231fa3a2ca030536274a39ed46914451cd617c8ef68e5f0be4839472786220b32380d11b04a6178430b46f38032006c00b85f10f6d1b9e1d282510311029605285310a5231a2346cc5105f20b84806468b8d160bb416a8edc8d173bac1708fe08ce30b841768fe48cd33c747c782e120091986a098b9b172a149c5cb464b857e00a2323c135026200a231bc6df0d620b32311ce4d08f612445a0450f8a2631020a8c0410222045c218850f013e05441564107820e03722ecc6ab0e92493c198940c8b8f0e9c0818136879b0d0435b87510dbe17dc301860f0d2e06c432383cc84f709ec4218eb8883f107c3798bcf08d5151e1aa91768a1f004c21880410cea027a22ec50f0a8e15240c4850908b916fe0d785b5820a047a2d3c575052d017e02f805b026d160601c824516bd15fe6e582e31af115f604381368af70be43d9457182720dac1b480cd24a22f222a1c69d0a8619a433586570cb206222a1c9b90d3914d627b92a88a672c8c58383310609007600e87e48a1300744224503803a1e921d0c01d074112d600e85d88967007441244af803a31b2256c01d15f1125600e879e802b007400a423b803a08ea168c01d05a10d8e00e8362891f00745b9417f803a05fa238c01d26b1112600e8700888f00745464431803a475220dc01d14f50fce00e8a4487d3007490e43dd803a2b421edc01d26fd0ede00e911c876300749be434f803a339a188c01d24e50b4e00e92a4857f007495642b3803a192a156c01d237d0a2e00e887283db00748da41b5803a45ea0d8c01d0c45066e00e9110832f00748aa4191803a43fa065c01d0195062600e873c826f00740cd40e983da2d32062c6b30dbd012600e86270bb100b62d58671064e507c918401d803a00b421c843b19be10b46ee8df8805b00b402484151c01012601691711c0100b602480c5005a140c6fe80c5003a0fe49158d351abe38146c482d31a0903162c0939d1bd601262c084150af61282016c137003a0fe40168049082a341421885c11c05012600e83f9009215fc624402d803a0fe4074802d009215fc1598c49023601b420a8da51be61b246ba8ddd1c0a482c0624137803a0fe4024857f189201b450f8b11055a1824635412780ae083c91740c5803a01240628d3319ae18dc6b440e9809215fc2c08c5481930e2456c40c5803a0f041d884d7245637f2016c0490afe15f420c8c66803b4b946ef801d00921c9c2bf87350b0200b41fa8d191b9e06449ae85250a6234a418286df06860d04588833b03fa354203ac5ab0b461852016c075009215ec2bf802d014b31342938c48805b007402487270e6a00b436f8304805b007403a80c90b0215fc68c8dcf005a0ec46f3841b009215f4194811b09fe33ec25583e918963124622935d1a5202943a780c5009215c442988590f5a463c15f8003024e0dd4373844915b10326024857b189901d6033807507e6373a03ac0c900da01d400e83b11bce106c02480e90a6a207442a868b0b7a171c89f40e9805a00741d88de700921b246cf811b082a13fc67d8dd70956111c1f48dd3018a37746f18cd30f9a4d7469440c980ea01242bd858118ad02962e3868a80eb01d430484151bae01242bd858108e20a2c24a8a1a80eb15ec2c084151bae32a42938cae805b00741d880490afe16049ce8dcf005a375c20a834f18ba15ec2c0852507aa3292039c525196900b62c0939d005a00741d88de70e4e1cd46cf86df0d92329a016c01d1bce373c1d88075088e374c6f185bf1bba334c6ba8d6500e618840da857b0afe046c67d802d014a35ac65940a59b9e04dc00e8de70836140c1ed83dd235a0fa203ac0490b02314a00ec1970af606242be8d2f00ea334c00e811f09f64c6200ecd2f1bbe046c67d8d310fd234a4024922b1bb6031c98f8771101200cc0d8807519a637746e983b70afe16049ce85cb0db6373c2819343096635fc4358c55014a007203ad22b1a5e376c06484fb19f6031c01684d500ea0edc02481970312047c07487e90ee234a440481b10ebe0296026831109aa48ac6978ddb0b024e746e79343009e0292064d22b1a5e376c02481970af615fc39a85811bbe123c67d939d0b96373c28184ad10d6046c06483231afe367c3d7833b0fd620346a893430b5e0c0c2958c84895b34bc6ef922b1bb616049ce8dcf0a0601242bd857f18d212b462e852b109d12b630484151972375a247c0491a5e377c698857f2456376c2c0939d1b9e140c62e407580ea01cc2a141218cbe0482218c049091e37f49158d5f1c0a0b4c6c443e18a5a148c63443c798be149c62e43b38b46184a1d8cd310762379c68984d71a6a382a1d8cd3109c6136467d8d351bb50d3e0248c4685a717148fb42b380920c12134c5ab0d450646024857b0afe160462b83d518d1) (ReplayFast.packedGroup 6 0x1cfc34086ca91934d7413e48bf87f236e245ec08f26f601da163c231058e0da245dc5b10c560a8e15181888bcf179c28c48a98c6a22a245cc38d0e0a1b6c8e540738a5614c403948b797360cd45be48b58e3e06220bbc177031122ce38281b4916319b406e486d90da0fe413048af83fa347a044c089084922b62ff85ba91570fcc6ad480b901622ac5cb852f176522ae295852d17350a9e19982a6914f1d243a18bb8912741ac738843f20a1220e3958892904b20944418bb30a462ea2441c8830a3e2eb2412cba7104a2e8a447c439087a39aa20ec41d074522361428b7e8fef0ce41978b8883e71fdc0e541ed83b207cc27a81ec910714b4412c5271741202e5c98ba70a622e8a3e3c5a90b621b0c0cb419d833a0f8a267c4cf05090e161b9838515951ebe166938888f3190c23c47178d661b9a34ec3a5026d0ade59182b68bc30e3434b87148197032c15f84fe8b6f167c2d5869c8b673ebc2198fb48a6717a401480cb023d08f6315823c8a23223c1fd83fd1ed9140e7be8f70894f109c36641cd8e2e073218ac3151edd111e585832b163504fe5888b0715e62c4c09f8b0c87772cc4597851f16650c5621b8fda856f14cc153c33906090a9628884fe85471784361425d950e08f212dc25d0f5e0bbc790425998e211aa123c61d248d06fe0c98a34814f0ea4035811d0aea111a04ec09d014e4e92086c193062a0a5204ec0a70026091c12292170752190c0df809d0bfa1d5c2f886d503621b9c1cd409d904a091412380a7242e06fc04e824b0c121d5c2f886430752043488485030dbe1adc8dc410d830a064c05b880b023d02763219375226618241d48883013a043490c41bf814e091490b8825002606fc871825923e60eec4228643221202cc015806b082a129c95c4259904a06fc871824b054e029c1528245242e0ea41238ab70f8e16cc29882a30eb606bc880849b088e033452d80b3157e0ec430b85cd0b6e2c241fc825b122506fe15380a7048a485c32183a9048e22342f98259062a4f3c15b87db037e00e441d865b226a1d4c00e839a911b09140539217054e2adc441921922124d3c18a84951749220e05b8837807201ba2d9c08727690a9e4128245048e029c90b82a7112a0a9487188370d9216cc2e591df23e60eec422c02b25060cea152c245054a1c2241bc245048e029c4129217054e438c1d4801324b244240c28193016602dc08f802b0f0e00ec3cb83e923e60eea153c64326ea0a9a04ec0390139129e391865a85334a3c88440a78532029c0bcc20f24cd029e2538825014e183c0bc884509461f02253c245048e0a640538343041e4eac153c0391119029e2538179048a0a9c4da81af014e0a640098247106e084c1068295123a064c05980b70cca03c449d8683148616ca41bc4a702f2091415389b5035e0a649b790e3112a1b242d985cb00da26d40538013136e184429785e512760a54059863a894f0a9c0d78245014e0a64009824726ea44cc33280690bd10a9e12280a7053205e42538213041a0a540c28193016602dc41b89b5054e05e4009824521c6199429680f1127520de14c8245014e129c10682950166064c0c282472266199240ec61d064d129e412829902f2129c107806d24ce2112253c179054e09144da8825014e0a64009808f041e00e4036829524ce0a444db8b670152129c86d8837103a4a6456a4299a78e05e610b824526de05e410791090166253444a8193030a182c03486650aea033c8ed82a5253109664a8918082f3091430580a70c1a229c9b7824b08820a64441875b0cb6126c972939d0b6e2c2412d825902f2438a441c245114e4dbc305860d1106438a454c62f0b75229e123816b1749043608681b48227044c2b546f58dea1bc440d45c5a3be4b1217dc5c50b920bec7cf48a586da1bc4434469f8b960fcc34f48a3810211aa450c3f3083613fa44fc7330e4a1b7a44ec78700ee0afa44dc5e3158122661d281890ecf065c3b348978e6e065428d48938c5e1e02448c6f106d9222e395888a911f3dd41fb8f80911b44cc04e488385323cd42988882911718bc30e488981a61c9a442c41b235d220e15293e08a1314241f842b7801a44d402f40e9856e03a2429c70d10a5220630e818885631cac1ac832285470a8c158487787520a44149805b10e521d602d81f68d7b005c35e42e59eba3cfc1728eb690e707b40fb486f8346067c4ed47678de216ea35ec00d0ecd05de63786bd0b7505c60bb81708d1b31443468f4b1f3920560d388150e322202435ca71143a29bc517832d147d21a637a85ba90b3010c5af4855857e46ba429c7110311213e9fd8f168d7f385471084331c31187635f86bb0b7508d613f83ad075208d41ad861c908b129c86d82088efb12243be48438c5206223bec48b27ad0a9e153877c8b6f16dc716483f98de470a369c6d30db20622415d14d0f2d091e1238825848a4dba411d2670941143e305884880c30184287481f810602f240ec2950f1a064c04192350481203606686cc8fff46bc5ae45ef8bda17ba30ec5e9026d16063a8871484af07dc3a6861d026d091e12b8581048d1d9e00c876687770a941518364849305840ac8136848f091c12483ba84bb1ebc75f425784ba091e12b825b048e3f1c12c85811ced1f1e15187c68ff706ac35347f9a0320be477342c7858e))) (q (q (ReplayFast.packedGroup 6 0x123677d872f1ecd0fc687c84650c920fc2073c05701cd11ce239848d08ea32c2239ca8908e629924b9c973091a11d4655497394ee11cc52e4489a6ca12220f8c28903e125c60f386ae8c3b18741a2496f850a28a2242c48508de121c531464b80260e8440f864a92db01b40a5496ba2960a140a149698752052a1acc31306b206224b3c82d08d125961d282c8826704cc2a749138456244a266c01100761332463c88106890b061608a8a80c7289c46380630b3e31624b1c4ef25f515a69898568858f0e34989808b058d258612687e30ee9257e4be9312922f2a0c615852d14510b6e48b82f305b63b723bdcb390ef62cca489c575051d122664f848d0912294a3ccca990126277a1edd16507b61e6407c459398564adc2918a28886b39d421a85928557244c15482ab14a925765138ac3017d012e0258c6092b7026404d80289227274c1578b348c3b187440348c7944e018c31888c7051d1df63be891292b306340c2816c82eb0a44318828f0e661cb42ba80cf02e905de8ca873702ed255e549809313992556278919485bb0b7475f49139226298423993d6905b02d44164807900e0d123f6c52f0a4232ea21ac7ed09ae138c21a90b8929f3e5426e8f9c82bb05740aa81369297121424389dc9293138c26b8e088cef4a14872867725450dc61c183711919251e3339119068905de08285190e461cac39981768a8315041a8491585fe4ddc8bb4031806238ca2a0c0730a811cd639a89151f260bdc75f4255854e09524a2c90f0add250e0b08159095d153e377854e92830ea490b493f92760cd41958c82927b10e4217904e926f446c15b4331926e0c141988c3892770c141988c3483a7074c38a49398656321a49bc32b066a322246ac09d16d1186e30e911a87db23541f6457d810615f21f6c3ed0609120e241848713e90fb61988c3287d70fac1f685a90c3524d6312808c9267081c32d4931a62609e237cc3610df124be5f68564925b4144830843320d5228e03d88a291e7022c47948e1810a10a2311c4870906276a1afc62306bd234e24c80cc90f74a8c687887a907f4c5441f489b853a0cc457a44318862027a3a2c74511c11e0644d85bb0f02234a491c3f317cd0eee49183ba91232244137836891c32bdc4e948c1853a2c0a3fbc04323910f864608d18878f0c141f083c68ec740c43b189da8cab23848128655203d14763fb851c925710dc8194929961202bc58c88518d92214237cc62b0df1249e0b380a2812f018c04b4925963a0cac587406180c211aa25ac1bd0969248e4918b510a422d22491c5250a562d12284c5e30a1112d625a8918878f0f1c18243d7817248ba192c3b10b75025e1eb83eb26d617ac1924095812e02544d7491f8c9a247a490c9d309162cca48fc0bb052d0c8630e8320923b189c315819a92370bd480a49198dae1b440d883f317d517b6335870b17d5145688c90b30a2a145c2f693e48ff31fe47a7486d8876415a013c02710da0b8417c8fbe8db3139c35f46d38db20fcc36949179fd20b8477b491585ea515a39ac7351ec9244e2468cac8da71be4369491192223de22c9c59320b124467ba84d91ee5164e27184d920a509ee2c9827a92033d7c48041838316060a487c16302b604da483c90709fd23465388377147d175e17985d682bf057c0ab813691171ccc44540d381a62342484caed2212485a436ca2d1e790d5e1ab815b0739213e436868c8d7f1afc4278437087e3c023e5c2770f9609f234ec62508450b2e27f8c370a8a360206bd3f70cde035c069869d0595241e2a484d2920b1894214490384ee2dfa480cf71184238ca47fc25b0cde1a2a421c8fd07e51896312884291f72d64245848913b921ce1ee88728f9708a41ce40db819e036a266c4cd050915a62328463254206140c987ca8227044c27f44cf899e15a40a148f991ae0b3a476cccb087e36b20d6c8ed1d9206b447c48ed806e23b247cce3d00163e92440c3a7110123d6950880c91e72f4c47541c983924a82478d1af05092226116888891df289c8d380be8c2b16a42d0861491db00bc0198e1491d72b0c5f69312876716ac1d948cf8a7211a2457c0f70d5d22260f785ba8dcf13fc2a884d2899f135426745959eea10fc7cd4183830605b226fc7570dcd0f361d383cc81cb137c0724149830a0522224d1f31941093e1278594870b06ac224422184420dfc1c24845832a222233cc20f108900b633c802c8f1b4b4c3c641f58b4207d222cc4590e3d15a62d885688c63004c3184859919e22ba322c26d10b1107e322841e83bb02740ee48e9881a2f6a3e4c1ab14410df61be87c8840f027410348e795ca0aa44f748e585e60bd477848e39832425c756843b2181238647084391801238681c842d207d0b1e014813182620b1a46fc1ab239a1dca454c013115123760418087076d1e9e3d388dc84b7096c96848dd93ae0a7457d474585521d1246dc039013e141600785048a07140c7c748b18cde22c22e2c5c50c2d236613b824311af09dc1aa827c89931cfc26448d586563202469c41b0a310dae1c98242858f0e34163836a91a3035c09b43fb87f623447c782d52009234628882d51ffa0fdc7fa43fb87f6140c16a8ff107f23fea1fdc51107fa0fec16a8fec919f080427a45418a8232da466c7570dbd22be45784f4826b007c09a92bc9197) (ReplayFast.packedGroup 6 0x453454f83a5154208841cc82b51af114ee29d88ae8a83182c2a08ab08a77176c5578579106221843a789b1053a2a6c3058ab10a762a7c9d186a90a821b3a2edc2af1361153e30588dc8a8711ec4d84541866a2a721cfcaad091626c21a8c39124650d1e7d787b11f650c7e3838580860f066c49142a398ea0c1c66a422f84ee1674117839c850717744284227833622aa099c017001e44b2085c5e30812176a07cc189062612ca013c21701f2183430580730efe1d6c0d780130c0217d410a8027021616ec06a813302d204441078069266a0c7c113824d0506220c4a44283927e23b2113c6c30f8e1bdc1458277073d04ce30080130bea16ec305811f0316064c0ca80ff00aa040c03480290d861bdc49a40d5a35e46cc06a811e82171834305807308fa03e43ad81af0cae042c20d81950cca01a4902410b804e1834305807308fa1dfc10a80f90eb606bc32b8be30c02042c39b8731032a1994034888302d24cd433d410b8b62197400981fb07e60c44123810b02660d1c1f683050a4224e2099c2fb190602744268277019a124c58480af06564b740e2410b8216150419a8895109a09dc06682268217148c1a3852f0ebd009e306860b00e611f43bf821501f20dbc3ad81af0cae2f8c68c80130c0217d404785d102d609bc984810b0b76439c1518077023e0fcc20d83110316064c081820f00d20a1409986f10e960a5442986a906a21d242a0884f004e325463e8bf119160a0c9b04351860a213c64c42a382d64ca4868410b82d64ca486893290b6246bc047801300ee047c0c58103170e153c361828b0ad903e6306860b00e61dfc0d7875b002618042fa80f90b760a8c10a83510216023c03f912b00ee047c08186f68547180400985f501f216ec305860d00e61d6c109833d06a2042c03f86f7225622f207cc21701f1042e13a82a281f3004c305860d00e61d6c2fa847d0c0203e42d8877f0cae2f8c68c81fb042a042c1a8808f02ce0bac03b830508360a142a0cc470a523172151c09d1099042e0e9856d0a861bbc0ef888111220c142a082a3021602741a390111e9e404c1fc87e282170c14364810b127515066e586c91b3103e6306860b00e611f43ad81af0cae0fcc0ca8665042a01a403986a10ac203e49948351813a09f442640738a820d4403987ec838f00bc0e3494f837a17a4120823f0aea1252105c20b24cd24be008801900dd244602980bc91d7228437348e5855229a4526852914dd1e7e3cf8bf291bb02744574299831a0a62457cad3151d067e23588e511d5051e0cf8093028d15de3918c3a898f131c2b642a3883615dc1514889a11242fc21990ae90bb45645cb46f986221be40c4479d8f3a2b0a428c281009e21720c8c675023d054e0a981909087480c5f586d710851dee39c892e8eef1c943968714897b12f44a7891087170e2c60e47558eaa1c5225ec4bd1221105e20b8f708d170ccc97642fb85f645ca2cfc777222d09a62cf82688c972f744ae42279632089c05742d78d160b5a261cb19092602bc4288b088983153404444af9a0e0a5c48f93c0862b0c5463b436d8ef62c2a09fc13f161502968ca80a485bb062c1d1839d06da06f411785e885b70b6c7a382dd1ec90a660c980dd1059074624f80890d4d041e1188274805b046c20a86090c1a00b43a984ff0026196c80b85f30bfe18f409392510c3900b60168345081a4a0a06dc97911b900b601684150bfe0d1408184ff0f6e20ec2f9921701b60e8c1cd815b02c61564691801d0531036e0e8897f1a4645dc92882371a1d00b61a2810309fe105400987b7107617cc2ff898d0e4a1304016935d00d6047445780db01b2201c083801d25d209da016c4150f6e040c1d384ff00264d74033806b024e0474016840d064e479c06d917711ae259c25744c18026105427f83450206263439285ff0f6e47cc325923901ee45dc403935d04fa09d444484c1098615aa325c415074e13fc9ae8275081a17fc2f9883b00ce01ac08e864b058e043a4c6c5ff068a196c80b802d0c69223e8a8831317d9179e44785e69317047408a886d807210c22f3c86d1ced12fe00f84bf0bcd20ae941882a931302745ba4987840e21241d4818892cb38cc75282f91c351c9e4b28726930b02749914983813a42f24c0d21910ea0a424bfc27b013a279216cc25b05de0b648898f4682e305c4409497d89ae3b02089c1130add25ee14d8a08820f22bc083888892f30aa461e48dd939a0a6c4fe44c3813602643a68029020f130c08348bb91ba03c244ec5f70f251f7614b87dd0b4d15c62fe857091234a7c17546f18de2224243dc0cd10f511260d7844883e30dfc5c7405b80b607c2441c4fb281107d600981f485e3189c17845d98a521762012c0251139095e0dd8256803b0e9400e47178e66220a37bc627117515c63ab87168a871bdc2b845118b96150a281c5110a0517863a885e092ef0bac8728e7887cf0f9c4b3448193ee42b44fa8481173923be04e8c79170112f627184bc91cb25745f688ee8ff3081c14888488c9302744de42f792fa1102178c28d27e90bae17b864905d60bc475c42eb85d60ba476242f78ff223947ae82f71d6d25d6957806b00ce00a248dc91b19b20bac1778f649237336448d8f568e5f12943be825a8c930bb417382ef1df9034e06982c8891b123467694151d85)) (q (ReplayFast.packedGroup 6 0x47c33282ad0daa08d411c86030dea17dc03581b5047e15d4014882d074223f409a423f95da04c61c88130847306ac09683a507d200e45928aec846b004c30484df0c82190c28280bc8093067c16980ff032601240d58059022a0cec390889f05760e5411a82970f5e1ac42eb4235833e012408a889f0356016419d82d30326004c11a800f00d601a411c8571046e485a11cc615052a08fa11ac19f0092045439082bb05a6227c0c981ab002617a411a82390ae2212215dc11505a60aec4a892a28093067c0d586db023e0b4c02c81930b960e9400980d70e7201241bd8207123101260cf81ab0db6047c169812d002601242f885f915d901262e583a500922292110c22105da0b5476b84d71dbd0b4e0d5801307222c948e6809b0bd10ae69dd847509162e720cfc11b033d06c600982b2833f06c40cf4251825a19dc1b341b181e603bc09681ab04a6171c2ba8126833f05a407a80f301de04b41d281ab0026094441682d30ff617a40d8877b06d21db487082b928721cb4284819e836305a41d290d9059a19dc44f85ab0b4619cc04581b084a3004c096816904a20e9443d85e721b20b3433b889f0b56168c33981b18362176a128c75704a20da486c86368bcf04b4009877b06d22f3437a84a28bb7453486c82cd06c219cc9648ac888c72f7495042f188c60bc423245d78026081c26f8848839b073481f892b1cc116662f388928a0324bc26844b980564a0a202c02b08ed0fde0c2819307a502860c9803901410fae65783390ec50d9604e88d5131214c45b841eb90fa0d92003c5d7000e0022005c40d2425001e0039007085a10ec34540099dca002426a92f90bb63fda004c009000e401c6ca92e51fee10b421d90031cb223a49ce802b08c202045c380130f9100269ae8f4d000e401c7ff809d0d763e9c0fe85d707ee1f8a003c6bb1f4e4d747a681fd201e001c3c781dd0ed23fdc3f38e58800f1a44801800b26ba3d3480785c30d763e9c0fe809d000a1e6c4048cf11ffe101498284571fee3efc01b862103d6088c72c8007001245a420487bb0a6e0fac2cc8501097215148054691a01e1a4472c84330fce3fda005d00f00161aec7d382811f7e01fc80787e71fee253413788f30866400a35dd2e51fee1bac35d8e588dd7083c97280571fee1f6c8038439201d1b3e10786c380ae20da005c00b1cb11aee21f900e8d23002c807468b9cb22e7c801465d8426472231cc5451585176e272900c8baf4b947fb400389ca175c88a80028af31d4c576454f868a1e2c8bb83e28a871c8c403405f80be291a2a0c43f1b9114ee28c838d0f86060a275c2211695138632793dc89b7101c2314363872e0d8c0b081670132026c048838d0bd21992255c0ef236d0c7e2f48248844f1a443c1409186c64b94048831f02a20e5c1b1809b012202641c682270db61dca113c397044e4b941b18091063e172c1c68c15121a0c9218fc5cb011e059c5da807681230e5c072822706c6026c0ac816702c20c7c30c83f50ab630548ae83b30eee158c9728561254e1034231877d22960242072c7230fc10246846813d0286222404880e509c2423a18fc581063e1cc41f4431f871a0c7a22ac68b12490d8e9ae8c30864b1c3c38583f30649089e1cb838d044e1bf42b191cb0bfe18343048363162e1d4c1cb838d08aa12ac4634363844e17fc306916c844f158411384a123fe4d741b1422789b60e5c11385cf042a13ac5da895889d70e5c320822709d6173c2ad8617156e178c235935522ba09e2275c5cf0c1645b2113c39704fa136c2b1877f0c821d4c1cb808f00ee13ac11391ca8a3f3d542198f5a89d7136c2b1877f011e01dc0b08159013219041cb838d0dda1bac18e84eb026e11ac3e1850889d702ec98d44db82ce0e5c13e821523a10d8e0938753072e115445c8217068a12ac1d381ab0206046c8e68911026e0d8c39586bb2396158c6ad44ab88aa0e5c1c6873b0c861ddc320863d0c7e1a5c1a2810318620264488824888ab0e5c1c6827d08a3059c227c09b01321dca215cedb08663b5a030c19300c10ffe2278c8e87a700ec08f439f85d62612110c22109ca25f2110cf7309b63aea0f2c55f094107464d885db155e074455882a90c162a3a0e8c39f154a07945538221155a176c55791f31546150c29783c308060f4c21580a303ca2a9c1108aad0bb62abc8f98aa307860e7c552852f035e1fc440883ff07aa2aa444b87970efe12ac275867f1566154c0e88b1887ff1fbc3fe89b1073e2a9405681e5154e088455685db155e47cc551854308a2115420c871d15560aa454785410fea21940f28aa704422ab42ed8aaf23e62a8c29788010aa62aca1e9c1e5154e088455685db155e47cc55183c3073e2a942a1852f07a60ffc3f787fd0f0a296c54d442b83ca2a9c1108aad0bb611f4557439f83ca2a9c1108aad0bb62f8c55741e5936207941578aae83cb26c40d288dd0a3e2acc2a78ab103ca0ca419e8a9f153a1ab421592d883cb153c55889b1053a2a6c46e820711861834551839f035e18ec007801f01661e340f2833a8a3f23742ae851f073e1834551451f8c162ac21cfcaad073e14c429d42218b060e7c4d881a70a7614b428f852b15622aa45518477020a2fa41e98aa5015a088455993a10c72182455742218cce1ad410388c30ea21c1c1ee8189153a) (q (ReplayFast.packedGroup 6 0xe340e9421f8b9612d20b2c1c111fd051632088aa812727a43a2860b012608d4a134093812605944dd8561028a29620b2c093053a2aec2b0814517f9024e4f487450ba61d6c32d849b11aa004c0a28165053a09a40498bef17ea2ff420c8215020e2f84936923d253905964f487450ba61d6c32d846d0936051446a8013140629645258215020e28ec0b293f314a105960a2855314b1041e30083a5072602c40838324828b05143a289e9070608d4a13828702ca0a740d2826917ea099c43c87d90c164b6419a919682cb05144f48235284e1d6c11c82870706280c10f9197066a4ee45f1846d149605940d089bb0aaa294413393eb24ed05968cb84c902ca1b8c5284239846a509c0a283830e86157c1438239053a06941348abb17ea024c3ef42878e8a27a4340860b232d08e64f487450472182c52b4269853a2efc14e89e90e8a09a43058bfa84d30a74134855317f909a60d2829d0d0215541348aba82cb154c2aa9197050e0a740b28bf117fa19fc1348bbe850f465c2a98555149a26ec52c867f04d2286211fc3890e9208fc0b7426987121d2419a92d9047f13243ea8719280108e611a9427047215445284239828a1a041c18335046a509c37184c90342157c4dd4235828a1d144f481a9043e174c8cb8335046a08e452c83830d02008c2838d490fae1e7c52888350896293425d8ad908da1edc8ca4239846a0cd446a89e9177a0d8c236940b137508d619a88d513d20a7411a8bfd177a0d8c236940b157508d614e83350e9e0e0c34080230a0e20546a487d50f3e2fc45fa88610d022f2c5e886ad0d95087e3a2860b13d105160a28a18840b3134622847f1431051e05681250832051c3bc87fd1042114c38d886283eb03d43b941e3820a21b20f0c415156d07664978726812b02540e880931391073e28c85170bd60fba0dcc09d11cd067e26a88f0833309f41b58276832b4c0c2a285b1093e13449b882be831f02040098039063e2e1a0c3c09d15dd013e9728f0b009e3c8421c8f2c809f013c9728f0a809f063c10b804f082a3cac0c38f0f11d216fc2544187831e0854762820f1d9a07743c78761009e0fe40c3418f809e10540158f0f033e0aaa027c4151e5a4b94785804f0d9e10fc711404f9e5a4b94785818f082a196432b8f2d25ca3c2c0ca8f0f1d9a06642e0804f243e3b120cfc3f91e55013e28285dd009e027400981fd006e16143dd878f04fe0a043b08ed10c5a090c2b88f2b07f22cdc9cb87e283331774027809d1a2207ec10a82170bea18047628ef10b0a10cc3c78f190f36078c6a083031da2001c18891c2832b3cb45b2818f88663c620c3c4150952128c22283df1d9a0cec1028bf682cb0a7455d41518e7a11ec2488c56827f064c191887480bb341c48f805d095d01060a88001811e0ea439b873b0e62065409f819f00821a1c0fa81650eea06e499381e102ce2e7c49381870c5e13c40a5867b000208e428c81cf0b7617ec3d941878e620e941d48755058228a40ef89cb0d0a372a0b2c1650382059c0f880a282cb023c0208687031e0004020824d027e059410f894882cb061c39481f522020914020824d038207640b2819f0e76066439b83a90fc60fd45cf84a3261211ac5148955189d07d6000808f008207d40f0877509ea07f404e824d033e04fc0ca8737043e252428c87e307ea0ff41fc823483eb067c09f81950e6e0ea40fa821f0002146411c8a83256e149c615423982e64b6a0fac1f5043f034463941f589ea0104126808f0eea07743ca884b0f1e20242e4803703b202740b38687027e07d410f80071b960a1c1a48d71262a384c2198dfa843f172401b84dd0fc6087c17a857e843f197c1e48ab50df615ac00085370a5212c20fac041011e1dd40b38687027e38246c582e3023637046c584f51b4e0c0c34441e1811e01043438271031d076608d88588083067c1d4814b00da010427c83ca833f1cec394819f03b2196a0cfc92703f60854122873b0e52023c32d87e7049a1dd42c2878f000a067c27a81f5086644ac03f81e11add07d627a8df7225601c403f8d6705024e120cfc319262a059413a413fa6ba067c36d804103ea002c44b808f25ca1dd41268001074e436439d81990752216411c821f08d204fc304814a827f0e9c1d4835f1b46361c16a813e843f0e942368415077603d434c821f03be22fc1b642398f820766099912a833f07d4020808f0016225c0cf85052255067e0ec885900021ca40c383f5082a44044a080e9048a067a0ecc3a721b213d40ec8737100d07d60fa87310e521cdc11c860b130d08e627d80010b961cec39482690d4601b43088591004d063e68a818f02ca107211ac8e9095237a20fac14103e3059c9998274833f135427e8960826b06ac96140bd8356004c4ba409183e202445c283731885024637d83870c65017e0d5806d0026017c05e86db023e065403585e915da103420a86d70db6180c009809101324b7c13b891d0456022c44e8465108502f602f81ab00b20cec03580bd023e03fc44f806d0f1a052a05ec01300d6019c3a681ab00da04544b4813680bf01b402f80bb0295017e0d5818d03320ab4035806d00b206fc59684150db604d40c9840d1456197402f80bd179a004c5768a2503ea206c3be84cf214904d6059814a809306ac00983a5025a067c02c8049092a) (ReplayFast.packedGroup 6 0x1a4325814a80a32f8c0d5801706fe15542af81cf02fe0b8c2b08051179a48b41f88725158611a402e93010b6e25ba028c01700de06ac1bf811f01fe004c0148be30206062c2aa855f039e05fc171856102020124069805122c60e6c0be81e904d628a40ae89ca82fb06ac00b837f023e03fc00980290ac22f8c080804900a2062c8b18b77073505761c584eb04420b543388ee0820306ac00b837f023e03fc009802917c60404028c09900fe0142080cbe317ee005c1bf81ab023e0b8c2aa855f039e05fc11f8285020624fc2498be305c6005c1bf85550abe073c0d5817f047e0a1408f81030b1a05f456188450fba28a200bc013001a005c080815d0ee50dfe00980f302220e320c8c1ab0026064c02980b503210b96009806900ca0e32171c55f0efd0abe2f48136839f15542af8013035604142df80ef01e60fcc029882d039e2e642d586b927f908fe2af85610d41025e3d39341012d051e08281ab07a60e3206fc5d30cb5025e3d3806d140e0abc5ff8bf108f6304404b8c0d0e8e069c298858b10721f6451482a915f6260c2e980df1826008c5e140df97e2303429883ad06c60bc455e86a90a962f0a04bca07182206942888097157a15842aa8c1318161b8c5e193ed0706132204bcc11055e1e9c5f88a0717fe11ec0d78511012e3024082823f1826154c605866501be051a11fc1a527da08fa04bcbff17e214a41ea80970bb22f5204bc33d012e40b2157c2af181a2fc4608837f05ca0b8c5b6437f940e12445828bc285cb0dfc1728abc86ff0d8c1bf42af855e2f8c6074511866a2f0a1bfcbc30706304a172c38117850b8e1bf8bc285c31d4c25f421d85c20872028c20705262122003c2e500a2013c170800680a30b8c02842af855e281a260c1a103a110ee260843b087e3ee2260ce45087239020f1c18d09824d442d888ce800300040f14145800205120cac001032901860008060863f000418f450980021fa20d8c0010361063e000818e89fb00043f544f980021dc227ac00112851386000857c81430004050432580020c92183c001060d03e600080f889bb000447541538002054a26bc0010df1034e00080d286b300041ac44cf800222ea218c00108611336000894482bb00040ae43db80020f6a263c0010f0112fe00088aa896b0004491424980020922259c001110912c60008508843f000410f44af80022472256c0011209032e00080ca89570004487448f800221520afc00102bd11c6000862488bb000434e4453800221ca226c001116511160008532886f0004429441d8002228220dc0010d3d1066000845c84bf000412f42578002095a207c0010a210ff600084b287f3000425642d180020b421f9c001091d05fe000817e87df000423843e98002106a1f3c00107e50f7e00083e88793000435343b780020eda1d8c00107610c4600083108567000415942ad80020ab2145c001051506d600081b4833700040cd41898002062209bc001026d0c5601e82c085870bbc027421b95b22baa0cbc0010026086c0cb82530d6e17941e487050516178210dc001032e094c8f583410d6e004c161809107be19bc2268011003e17945f585cb0dae16ec0fa862504364b9418a43e18002083c49782cf08e211e403a43df86821adc1ef42c386821adc16183df919a0f22161d1eb0586094c00985cb07be193c09343df80021794434819a856300ec99a419787be065c389839a832f1adc1ef86d704a617948f5866f0026172c2dd810306820124158819707460f741e6820f07690f7e1a086b70dbe1d441d1804907350f265768a33109101668f583410d6e1d6451b81af00b21b7c16184fb17d50eee15489fa87572f1c51143a98e561d9a1d3c00113150e964ae84a0870f003c1c343a180da128a1c6c00103561f921c3c01f12250dee00080690a650dce0d7863a86db25c43c6436b84b64b8416b43698b9a103c8ef4367820600521afc64b094108e611c84c70a310bc600087531169074e00085f500261d4c14581d28547004c46f428189c61394027426780021b4c350424fa5421104178424d84ce230211ac641046a043a0e6c1cd2552124a0eec59d228e09f20a0d12b009d01de3218f2e809b18343bf4001a5ca0004026824d074a0ea40a0893105450006026824d03ba00042a08cce8003023c000836700ed07760a0824d0752485c1d5821711d90506047800126ba01da085c06500d200a2026c141049a13d41d2873b0e520ea49ae8077011e10fc1af9217109207ec32d82a31a7a4c4c0ee8d6f0f1e0a043cd824f19e201340858dee86bf01dc047824d074a0ea41af43678752085490b4141a6ba000412683a5075205044c2835f84ee4c4c151414182824cb4000824d06be10fc1b38e1305c634f21b3d32d1b250d7e6648cc105c633821a4c82d08c90c8e5da8278863f196432b869e8427084c7e543198a4e161a063c0c70b3d0c0e42382a911a22b6211ecb2f0552293211dd0b5218a10dc7524061888208ec11e8b6f00c2062217fca95064d074e300832503a50bce04e8ad715c10b0635e806e857f212c43f42bb810a20b421342ab813e167405142978ac6156c17f400385e6000a0dec1bd09c108e600884be8037006c11c428781fe12aa030c73300c1009600f802484d3135426642678672226a11cc00d07cd08d62f183e083a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1de0098634809b10543db4047835613844a7404380861c2c387856306c6081c0cd84be80870d8c0218077008621240238215009901863bb80e503a5013603080470c16158c021804d130a26244c1860d0d06024c1e18ab880ef2124023860b008603ec3a980470cb601842b0806d022212840c882e4808702848ff80a101f2119c04680770ac601842b0877d02aa46f43668043096e19142ba87770525055648d864881f3156c9aa8a2703f102362ad8047035601a407c816702aa03bc0d8836d0aea03fc32681f9011903e6023806100d201dc15140a1808e01dc03691a508b2472a03bc0470ac202840368077086e156c2b084a1144e499c4ae864b0a26072a050c71102d60e541cb85630ab6405c92581f9014246f436640a18ac205a41cb80610e5e1922030c561023608440ab8397072a0184050818324961c44386877d0c92081c07c90a48307028403080470ac2082c25240a180c2055c1cb884880c31d4c0ab8395072e0dbc0508211036e046c19480470ac2060c39587330f6e03e42b18163041a183495484a124ce01841258983101621741e182611309060e0ab8397040e10da0abc0a1023625640c182e5008d0286050839502ae0e5c02384b7067a0b220abc15701420e5c10d82110236158404e88490c9202ec24091d882af02840ab850881430564284821b01420d8c32440a182c203942b18211036e046c023856104f60a5c050853b00da01cc246421b8ea6011c009871f1b0908461088046836f0d0c02341ad84aa06dc0cb833306562b72023c1ad023606b41b1821b013a1ddc07280470af2062437486ed222639e44f2421b82d206b604e81ac83fb491c15b41e98512095a0e5c289095506b61b18aed0af2441c4f28207035a0e541b780130ac2072c3828609038e06241798c7107fa158c97c884e83972bb42bc893308da09540e541cf93ea0aa457541cb84362b6415489f4838f1c141ee41b795b60954197819716f106b60d58777035a06dc4ac8293030603941b191fd09c209041458aec836f06b43bb8363149106b61b19216831f172c1f385ba82131ad4084417f8dae2fac2f683b10d2d05f624b85550849056e04e815a82db2e1c0c7800f08b612820aec4f3079d056e10181c6825b01042df412b82c2056415684f4822b12dc051855507f104268ca887d035e1d6420c87c0820310ec1a340e3882a12a2069c04101360a8a05ec06b00ce19d43b9405b8aae0e92028c371187e0ddc632400f8aaa016c07181050956003c07183e500a20214212405180b605a400780e3020a014405e805b072216fc033810901a60402084c3bf081617bc35a854e820305ac36640e380b6003c8f985610abe05a40b5811501c60404035812b179a48b4392812d07a216842d184cb11c2142c26d81090476139c26c8f1a825b1b341428085176d04ae954849f015e1b6458c410181c6158400791f30abe016c0b48115035605fc972828481c7157c007805123e6050a02dd35d00b500ce01980e30395016e0808041017a016c13a411580be1a82084c12b08e5016e00780bd02020264009809b054617a4124855f00da15548f98561021208a4146805b022904ae2918972822b155420a840d25f22f3491683b30e4625aa084c00f00da47cc0a5410184fa02f207fc0130aea08ac15740d38aaa157c007841102121c8c91640bd801e01448f98aec80a301b40074017a2c604ac05e400f80a2005c007811b0aaa157c171856101220e6c069820700b5034e50a82170371016e0eb826680a3005c0078115023615542af82e3035601240968495014205b4a04811b042e31ec28082850371005e080803d0356003c08d805101a62c942aa855f05c603fc1b78a43012e0864561805b0c3231ec5f18501128e0a1400b813591ca2c6202dc555020200f404b8ac30432157c00780ff14860454255836f0356046c02880d3164a24bc12282e30ac21b1402c86d50592016c09a8be30be220f4134801716122c6405781fd035904d630a8135017606da07fc101007a06ac02880fe82034d740d5805107be056c07fc27d01a700e40ac83de812f4c5c13b4051842e003e0d58013001e064c0298191023e005440f816702d209e404b81ab001e064c08f801300a619d427c816901e601bc2aa81cf0abe34ac0b3819105c6158402886a101a6024421a40d3801e014c0d58193023e03cc0378169002600540c8881f25460944395812719f9025e007819300a6004c00a855f130501463058134802f2c9c5a383531675003e02881ab002e0dfc08f8103031615542af81cf02fe0b8c2b0800f00de034c07f916302020b4c04b813502ba28a204bc60b28120a1404b829d10d50576a0482848203005c1bf81ab01a6003c03781cf0aaa157c0bf82e30ac2040207fc0d3002e003c03781ab06fe047c07f80130052073c2aa855f02fe0b8c2b08099020304042c68983040e143c25a8284820311f442440d3802e003c0d5837f023e03fc009802900a2034c03f937524323f9a069c0510356005c1bf811f02060404028855503f2003c00981ab002e0dfc08f830d05c62032007c0510356005c1bf811f02061554171800f0072109406986cd0203128c19d910881a7005c1bf81ab023e155401e8069039e040c2af817f05c6485c3d382d301a601760ae80da80a315540e78be300a2) (ReplayFast.packedGroup 6 0x14c1f7815f041a11aa06fc4430fb503462508505001e451a065c0bf08e218a422d91c30d6e0a4c0f640bf88d602fc1eb40a58812182c535409984ba0902013c093004e14942988a79053a306a031c713267101860c486ef0959009e01385291509009e53a829d182d002610b860b0ba61804306800900c2196403183e9004e02640ae892717222c6204cc02700c2018c00480990306196430585d3042a18342e880a3096e065408a804302c20fe425984a103f20c1c20c80bf073d026601380130c16174c030865900c60fa4004860d013212840a480650306028c25b8559028e134a04cc55f0146060a013c60b0ba6018432c806307d2002404e8099004e13bc276809d004e1804305860d0026083c03480a50cc21b9c00f8372814b004c4a985bf075e0d92013c60b0c1a202c2df8026813318042fa8013173203443d58b910dde1524082811701f206c2031c0610012027410a86010c16183403180df014a044404c820f229e130c17b918101960d9204cc0990149037e03180df0222041c9728b1882231804306910f008213fa083c0df09aa018c0c180610012027410a86010c1a07ec107914f05ee0bec48587a1020e3a0c71b8e431c963a3c3f183c503b5041e083878f02b61652083c0050f36041c7dd87a52155041e21f8fd1057a3ec206fc0630012027410a860d03f61dfc06f8b19041e0bdc08383ff061212f43b4843f0f1e3f441a58fb0820f46044c140df8c1a1dfc10a80410ba21234446406380c21964004860b0ba6027430685f5002614d40c78063081e010c05180a51632010c30680df0942115c0ab40df97c6154c21284f903050296305860d0bea202c01384490f2d018e030860b00c6157418f406389f60184305800900c6028c021831e80c7183403084a10012060c305860d02f20d92030c0090c16174c04e82150c0218342fa87b701be1d4c3ad8063014a041c27b806111c64654330406189f613dc06f875b0ea61edc9498060820f082c052c60d0c16180410a85d300121edc06f87530eb6018c41d809d014a02643bf880b15924a4c47140a58c16037c3ad80090c0218341078927229e238c366803b06ca0bdc0ba4099a5ca13fa031c09d12c6026427884ed014a027447186cd0f9a0d943ce8062814b004c2e880a305d605844c293750c7502663bf880b0aca1b742a29429090622da004c60b0ba618040048bbd014a258c052860b0012037c3ad85d3177a20ec0b180410c1a18048878215020e02643d4879d012d02663068601221e010408385f5002602642b58113097616ec4548235046209bc64881df125902660098161013218ea083c013089e15ba052c60b0012037c3ad85d3177a20ec0b180410c1a18048878013014a13fc564856f0102026c3b940a58c1600242e98bbd02c6010410a86010c1a17d405281110102308c2148559228d029606f875b0ba62ef43db910f00c31954611933903960b5c05294288013058c30585d3042a196400483e70422074c38981dc8013058c0e681910cb201043068601221e182c2e9821503f6004c27f828500121bec02182f1020e018499483ef04de222c38b893f004e001c0f394192086165c824400982c607340c886590082182c2e982110b620c443068601221e027410a860b002613fc142820f064224fc0f3828509fe05dc004821b10e240047f984332011086e2158ee282ef180430581fb002608741238177127e009c777421182c6064432c86010c16174c10a85f5002616ec0e9933304ea18bc1d4839c83cf147c7a841d3802611420e6c01308a2182c2e986590322073400985f50c020fa42dd9329266618bc37785df173216fc2b541cd87d2180430585f500261c7c02188a914fe1c542778110832318340b64163a5ca085413e860b02c61b342618713063d058e10a827d04ee004c316808b0322058c1c8835112be079c144837a8323004c2fa8601042a09dc56186ef0c7218b48e18191039a182c2e9860d03a6196441f841d07ce22040138285127e242a0e9c2770c5a09f4471868f177a0e743d188d70452072c16b8093060a14c41d54191839a085413e82770c02182c2fa820f110605a4261895f1586022c2a68bd301620d741db87a903a606443db41cd97c6085413b80cd04fa182c30682110efe502449481cc8423182c3ad80df0b1e0854009855f0aba08bc31d420d810223cc3c4420b8c16174c08842058086028a0e5c0130b7619bc12381ca83f318042fa80130dde1c7c2b241d38882470c31688d90cf5072e1f6929909220cc20dec05302bd06de46b82d08323116c48841838c16174c972820f042e085430085f50026238c58c8e1f121619640c1841d0b76470c8c08277032213bc611898515be0bb41748f6683231efc4c24183a5ca238c32c82171216387c10a8b190c16174c0c1809d041e18042fa801303221efc48191c30c5a0c44190893e8323196430585d3097d060e972860b09aa174c0c188e30cb212fa0c1d2e5041e085c10a8b191c3e242c14287bf0c72460413b898482cf0bb416141578942107c2b34155944e024a0a8c151040904de9498b8712be025a065c6570cb24b94305855d0aa2126c2c7831f0112117424f8425026e032c27c82a509b9044617086a081f3138445440e585522302050caed029608a413a408d8cde0d54407801f0379)) (q (ReplayFast.packedGroup 6 0x23c06c801d073a07a404b408f8022037414386470739009605380090132047432186bd25ca046c0868051002602fc16086af082a17fc2f9901721ba09d413e822d011e16ec0658025116204a41d340cb858a0d12012d0dd0aee18741448024817f00e401e827c814f002401140998012026432c80a701321d4c39180090c86004c09980fd0bca02fc07b924706ce032c9ae81bf24324904115822d16020452099c133017f002404c8659039202fc3a9875b0e46014432180130d7a4d7419d939d052a46041c3887d032606fc11484cf0f0e0f1c00a80cb0d4215dc1ce89768267026432c87230c8603dc923911b0bca4b9406581bf243208ac116811500721a3a08ac64301ee002400982c10a7a22b2065c03b019502fe04c8659017e042697286dc817f0264391800901fa02fc04e81ac81fb014449b40bf8c861af404c872300260cec9238367017e02cc0df80f1056102fe32186bd00260cec1b3809926ba1d4c920839d03b902660048643202e026420a83148133405c00486430132105401d82c08133026480b92e501fa002402886430266105408a8c7b125e06fc884833b23be44942e38bdd033e06bc05f80730d1a1d941538b0e817f0b2c05f84a081fb405c00480510c86172c20a91df037e0a5204cc099202e0024321841503b102663219017001210541608103125e00ec08f818510b6486418d818906c20fba028c64300261d5c00485f10c1217f402880990f2603f435b83dd09be18ac90c918107c204fa04cc0090046004c32181b50daa137c2268051147a018400487570132209c31586e1073a09f40ea91d10839026632181b500a228f4304855f013218ac51381e4813317c42fe80130c8606d4377810d147a18243ab84c706bd014651e806108da17c400487570c86004c084810d089a1b5436d81b509be05244c0862b0dc202641f4814f035601441c28173016e054c13e4051801e0ca4972828500a22b641818b48829f0e744644149868204262fe87570c86004c07e86b7038e0f74466866b0d4903f630480090c860cec16083f70529037e4fc8b14812b386c781843f1e3d01e61c38bd280b701b4011c0230676029c03c8023121206340c28193068a10541e983de8047081c0118579242e02540f7801300f2029c20a8ab7031e31ec1b4802b125e0b0433c803b033e06e42ae805a812b029c03c81e115da485c8c09267014e01e401180430af2004c1038a5f0dda0d3c44086c10b9a17fc17980a3013a0bdc2508b190aba503a03cc0230af22bb490b8013040e010c2fe85f10e0a071c12f819b10ee160411b83988047029c57692170026081c011875700f206e404a85f10c12065c4c0802b0d7a24bc8dc84cf043e11dc26e8822812b081c90b80a70d7a0e3a03cc02315da027403c81cf014e127417980fd078613543bf80df1d06003c04a814f00462bb404e8079039e029c24e82f301fa0f0c26a877f001e055c0e840fd89aa0274290800f0ada04244f882a915cd01e6576802300f2029c07e82f30e9e06a4236858b10621fcc1e1840281fb008c3048aec80f314ac30482f2804701e404e80fd15de2bc404e89c9034a052401181ce829313540538aed093a003c05180950efe0bcc1e1852f1d05008e22588390fb2008c4f240fd8292053c03c84d5014e2bb404e80fd039e1274007877f05e607441e1852f02af0e241d1905481fb052419c814f00f2027429693e913c901e604e81ad01fa06e4053846d15da02740ab8aef15e2056c03c81d082b7027457884b902c22b9a0abc0fd013a05240a782a902ae12e44f84157813a057c35580a715da027424e800f05e60744260852926a503f604e88a7014e11b4576851d02ba055c07e8149029e0aa44f8815b039e127400782f303a21304294944a82b706a496640fd82ae057404e851d15de2bc457380fd02b607440b0c00f02bf073c28389e482b7029c2368aed013a03240b781cf0faa127424d881705e61dbc5714157813a14740dc80a708da2bb40ad81d102ae2bc403cc0c902de073c3eb849b0aa21f3c571807915d1055e0538aed013a053c154815702de073c3eb849b0aa21f3c4f6807913e5057604e8add0552279a0adc0f503560d142da41578b06029c90b913124ce301a0a7c09d077505261548708814f2bb404e80a712661d6c15c921700564a82053caed242e28f457689330eb615e441d87b7040e485c0a4810d220e0ca4009809d00564b9408d851b029e055c4f2815b05be429433482db019e1f341cd938906b622c4053415b8f6e146c499875b013a0c9c41980ab0f9a00b44124157868a05220a7c9c915de2bac57381a51b79052657692170026081c04e8a3d25ca05242f981570a3a2a1c4c0903f017a053c363415782922bb42ff9217147a1edc4998579040e1af49b78013013a491c1b383a313ca4ce448d414980562bb43db9217147a24cc3ad92a110fa4b949b7809d05e61f34281903d2146080c9d9414787421f0208ac18105410136380804d2235044619f87ad13b5041e10182ed038503e64278092819f48242e587530771032e06786ae814b1354247828480ab4c2402a81bc80c30024304806109360342030c6090cae17f42f880a50eae004c25088a301f202fc03086b10196089207cc0a50cae182425088a300261fdc3ab80390fb624bc8a380490bd2) (ReplayFast.packedGroup 6 0x1445ad8015001e2a6200ac9df027a0274577805d16c20e243cc8c9b0c8601c405980b7032602a43a189df00a22d6c47b91f3166e121c00a80f1238e0ca40604071a4820a4c0948b2a80bb04f44ef805116b61e6402e8071168602b42ae8553169a2d5c1de83c323e62cda038c9df00a22d6c24d91ff118101764ef805116b611d45f18b4280a301745b0874100a22a641c4817113bd01764e1805d0e9e277c0288a99060a155c1c08b57024a204a02ec18713be1d4c0288a9900e2017459580b1060a0e0456c847f028a2d0a02ec05115321d3c02e89de80e3061c2c1807101d20ca415b885f22322d8c8928393122901c60288a99169a061c4ef81a3212220bc8af8305175e2cac07286430b4901761ba812280a3270c02e804311ee01444ef80e50c8601c456c82b701ee0d9a038c15b16c1017624589de80a3277c0d3804316c21d04245858910721f6419492d9060900565a6801515322cdc05983c30f321dfc37d83050d422a0407081411d0d005600780b716b60c2c41b8b3713be010c5b08743257e20e43ec88f7016e064c0c68015070a458c194836f219d01368a3820f042e002403e807f00e2028c12281fb00a219547e080e3009a163c096805d09623ea48d08283203501768a3820f2756085c004807d00260fd41e1803f0caa038c251858f025a12c451487b3114618144018538809b0554251404ba28e141420980058146451c28283f500f601f41db8245074e2e1c994804d00960014262805d09ca3c5c21684151e3d017685d84150ba900160518b87074e451c03e807b076e013403f8071048a4c248128fd31e1246840158203020e41ec3c78283000a3ecc111827f245d012e122804a809b0e9c8a3804d00ba1412026c0a3228e01ec03e83b700fe01c412283a7170e4c2499481c100ea013413a40758b86010441b802b040601d40e2878f000a1f6c044865301b211f40d787c10b8e0c3a044c61f1f9a41dc111828304fe049c2d9407584060fd4219843900ea15cc20a8f1080eb1054a14405da28e014620a8134809b0b540b382ed08561c4c9fb8103238e13342778cd080970fd4015804b05aa059c17682031e123b8c3f1882b0cde13543ff404b882a1952022c60f08a500de0cc929117ad00863e080078062058c01880750c2a24bc9728013009a05fc003811b006e050a003c013006201d430a8045009a05fc0d78505125e1c8444f802107ba001c0c682b3037d001e0188075035e0354009861502fe4b941f980a5035e0fcc4978075059a004c30a817f26ba4b94003804a809b01140d780310c2a14140098551258610a4026869b0db60ed43dc814d08d501360228551006218542828429035e4b0c009804d113e1b7c0a68258809b24bc0188075008a4b9408d84050dcd011601884a8806f067c14284770042134408e8418800f0984003816707b21152018c009006e17f486e850525ca004c02880450c8218f401840458daa17f400485f10eae06d444c926b02d900de9ae80a7011200dc00492e50bfa17c43ab801300a209dc0228627113e18d404687930cda01743d3404584ee17f40048045009a014401b892f25ca17c43ab821f02be06dc63880f901b502269ae80538012037201bc11b001200dc44f85fd00261d5c0628721007601bc08b82ad0a0a24bc02980f502e6022409c8557027602c401141398ad604e41ce40898f82126c2a8808902760d6c3174173801217f48ba805301ea00240b7c1dd0045014e01d806f00a6045c1f94037801200ec0378117055a141497285fd0be21d5c36880370b6212bc238828b11521bcc07a81d6806f17c43ab8013031e1904018c657094d00be0188037005e39fa018c0311ee105b613b802282c71d642544161881a054a0afc21f0dbd057600e812682b70e0c18241578e7e3a2c3814153a542052a0a7c5cb019505360a681be81571c4c055414989f203c209fc1030f210426009814d1789013e3508a81009d00fe3b2810925de411c811813f007e00e47c69126808b015c2dc801d245d00fe972890b208e408c02284330dba40dc5c3816d007e234c04b413fa08e39943b2843d12164bbc81e4045a08e04243b292ef008a40dc4858b8704e2034a022c433204500fe09f87650292408c977803f07a240f42af9047087a10bc7328045206d052609f9047078210cc36e890b206e02045c3817d02d904fe0098765027e4bbc2549023208e242c2199037010202f45c3413fa07a12243be86dd00261d9401f83d1080e04fc0a78465069202d40a49328829f00fc0098045010207d20a4c01303e904fe732903d087a411a09ac0810ca904ce2d485a1019504a610c837c822b462c1d840fd8762032a06ec27d004503663b1810f11f5033631189208197185c0048610811f2d7c3fc4025a54215a200ec099014e4d7400e86430d7a1abc01c8051001201ac63d88f904ee046c08683450b8a172c01282890a124b940158679033e241c11e884f14d9009600486430d7a029c00e86af00d60264086935d0072014463d88f9068a17142e5827725ca046c93383e305fe150c80b84a1001231ec0cf864309ba033411e8135109e2c3a00ec0a7001202640288013125e17fc2f9801d05be032c3da401d801224bc20a883b014e190c5de90170022026408e85f3003e00949ae86bd0236043402880130a86))) (q (q (ReplayFast.packedGroup 6 0x1bec02740118012000e002806d0006004400c8039000a105400793b9228e4ca4392807f0b4e052a00cc0390bca083c00781af0a1a10c2008c0050022000c9ae841517ae003c01187cb0295004603680058006004400c86cf008200e400292e5001e451c5c381af025a047c0df850500fe4eac4748103042a09d401088a30e5a03ec00f889e8043024c2518147090a1ecca14401f8e26035c16e4019801e0e9a008c00500064b9400c8215041e007c010926701f60042010c4a30149004600f8a390266000c00c8005042a09dc0348217041e06bc00992e524ce00442f480370c76042c904801300ca01a40d7800f00424ee439182390b26238a008c08b0106021c0084021845e111422d84c2803f000c00c8005042a09dc0328069042e083c0d7800f00264b943ac86050bf21ef40a39267003e057c35886b50d66470c119863b01264adc1318a28803f09dc313889f08be089c11784448033008430c4005840e0012008c46b079223a2002c003000a004400780a325ca21249488a0f0521004619d805917ed001600185610146001402484a3041e499c424400597ae000e00880390172038c97280030b7a173c2e58005041e085c3028607011e006404b809f170e4eaca1a94288033010412d8039011e07ec009807f228e04f44e58079082e4edc08580c3137d001607180b9013a000c2e585cf0b4216f4008803925ca002c011814b2542010487393b7082e001409e8097035605ac0ac873501fe030c0194003802202e407192e50006083c8e986cf00be2e1c002935d082d000e07180b9002200e4972808f0006006400f804126ba09d402a806f012e027c5c393ab276e105c02682ed1395007e0088039011e183c0a593ab051e01048a381bf0cba025a00cc003002200e40478019003e451c014935d04e900a61388096803f4eac4b640198006004401c80e30172023c9728619008228e410a82170c6209d40768c2b1506024c2988019170e50a200cc39106d6272a001c0110072023c03f826f228e00640018619042e034a001c06d002201fc8a3804300321d7409e803901c602e4047826f0c8a0274972814b121a184c0508bd30f1a010408a9429082e02349db80c30ab20a7c00185b7211d0066008807f228e017c0088039003201bc0a583b50d7900660088039011e01fc10b914704de034a008c0e300264b940088215041e006430285f90d9a007c406808b12be0bdc31691c30c72499c18e88d7273e066405986930add007e13b87f88033038c9728011042e1a3c10a89010d9a02e4107801909f202140458095051e09dc17688ee8033038c008820f25ca1b345e980fb00da04cc9c1842726a2085c00988e30032178c230814f076e30dc48b401997b211a40a680728023038c00992e50d9a01440148011003e011460a9351084e4e0c950802300321974284811b11b20a6200cc0e325ca1b340288029003e011460a8427254210a41d9892f11c6006400980bd018215bc03385cb016d03062ab8916808b038c97286cd00a200a4497801f063a006405c80130c06078c0a592a111ea0de421381b5033616c434780bd004630a4033875123524d7402282d9120204040ff80de80cf15bc0a487a280a3103447486150c3214149c186668053038c97286cd005218542828153084d00a69ae802925ca038c36685b126a20ecc2d18901002601ac03380d500be0aec34783b7018207fc080833b00a20f3408940c181c602e40b292e5012a1a3c47183f50ae6255c73f402981c64b949ae86cd01820cec08080290c0617dc8e1816c80534b94071935d11c602e460a86cd26a224041fa801300d6019c06a82bb00521a3c1db808b03fe025429f80150ae60bb40e186c9211e41dc3c781b30ec216bc84440c181c64b949ae89010182049c47a816c8183094c97280e30d9a004c60a93510182035603582bb0a11030660a92e501c6040447180130d1e07fc00a86c90c36172c61440b9891201b407181610ef902de0a688ce8093105402440b38d6219ea052c80d04ed026e01d8047266901d603a80b300120d149ae80a704fa0c4c0048c7b0266029c2ce82750136003c23e875b0cae06249948361059d026e18980a5003a026c12186590cae223c26b40b3814a002463d920926ba02a413d8009015b007406d40a9a6ba02a4053409ba6ba029c2ce827d2256002403a935d014e026c535827c81374d74053827d00ea002404d864108d202e441b409b814a00749ae8075001231ec904809b19221cd204dc15100f901d600483450206105441d85ff0be64d74053827504fa0074056809b00ce10340958075021d02b69ae80a7074e09f2054c1f104f902969ae80a70086077202fc04700bd02460048061000d0236496893d20ce10b482b4017808e005a044c5272562475c18c407d8e6a036a024c0070c31011e023804901de03d46ab8c24808f011c8e8407b856e00fa024c023008f01b4023801301de0124032895a809301ec07781ab036201240b481ab0326011c270821504e5012603d83b6808f002400784a902d203bc07a8d57008603cc1e58009001e15942cc80910ef6343c0248a39026604fc023407b831a062c1724007882a001a018c6090061006e00c801a80eb0b1c2204035806a221a038c5cb06490176154897a80a306ec2d581f70b6219bc12340159386) (ReplayFast.packedGroup 6 0x48ec32d841b0002016409980af0f42108c2a285168017001c14d89b2800f001c00b801506de008c00580430722003c4f089d102221a04372802703521322005ca91053a26ba003c01902960dbc003886f0222005c00a800b000a006c340803713c1002e0888013003e1d8c005401f802e005400f852710522d8c15b846d2815004e24c8012803f005c013803e8037005c00a8531003e20a4355801a803f2d8c03d401b804e198a003c019000e052a00cc14b027a005c00a8329068a006c4f086810e7e007c3d380e1003200ec08c809b07b606745f18829022221bc044401f802e005400d89e10d0204f41ce814b068a0ca41b7801f17c647cc2a880050056008441486ab0a524f240ab88670e361b8c40c880502f62cfa010c75b24764464010819c803f005c00a873f0d020d14194811110de3edc044800510524a6c3b180c88037005c0a58345002a008c1c9801b0222210441485270801006e8f980370009005e00180910eae002c80b910d0c12001400b829b055211bc50240178016182401580048027016c3208bbd25ca006c2068d03037e013c01691f30ade1034681806b0c82004c9ae810f02ba009400b801f04ed00962068d03016a17fc2f9831d026204da00dd10d0eb61d4c320801b008e15bc01a802508420422015c3f5019a252c237848717c62752009c01312cd009600980f0802300448f98040802300243fb8205008607740219309001200442ff883680231d4c021870d14fe2e1c1d888a900560094008402b80121d4c0098641221a12640194011a61200240088609228e4b943ed813507d6002a013c333066a0052012c4fd074e0e5c4a6400d801206ac0068047023e0b4c011400da5ca009401785050056011c0098027001a1dca013c83700de124c01e895f02d90096003802f00220094282802b0356015c36180e709261a3c22d80eb025e15641e48026805f004c01580bd082a4b94028402b80561824012402b8356011c91282b6804b001c00886410062002403080391189004664884a10015001e23e92f30012004424e849b01a2001c15b849d093603440038c7b0a0a02644888127001e06bc38091db0b8e173c8f3816e8023127424d800901a214140038133084e124a005c0a700160044017804f004a172c01c82a3055609b4015403588fa15aa017c01d26ba002c008800900f900ae0048054802302a4005c0a70012002c138816b0096002c9728b87082d002e004802b07ea00c4099850526ba4b94017800b004a0044610843f1d2a0f0c6148427270610a432088c5217e14dc01d809505f2031a015d2e5004a00d4015804518520be408d8094808b011401a92e50016009447184c509c630a2022d35d041100ae97280490d1e00d400492e5001600ac0938031008a1b2400a81ff0875012697288e2808b4b940128c28806b4d74972890080574d7497291ff004a0024015864310761edc01182fd04fa0264016810d009a02ec266402ba5ca002436680a704ee029403c86390a2a118a012c02500124b7a012c009004609f402780990b9600c4031888305ae036a008d35d0006014c0088ea50006013c2e580090062398403187b703f900460018ea30ca200441e0935d005e38cc75084e3005639c417a8024805719f4001801126ba38cc0158e610236386c4b280351ca6011437d8049024215ec74f85470a7d01160158e61006a394c001801126ba38cc08d80311c3602741ab857b10e214241fa8e9f1d2a02140999382806b000c0088ea10056398408d8031042e386c01a8301068900ae75086c926ba38cc177800300620c12012d123004a1e542cd82be800b001400e809280531ab4465402780e600fa012c2650dfe011200fc461049e0e440124011a5ca002e00580110055002e02f80650296019402f87b70016013c845811b10fa11f400f81110f4e00b4049852500ba20a2005d01f00be049c7d782010f6e019488d908b10fa11f40058609049a07aa005c47d024e009c018800b005101960048217203e017c4e58127042a3dc417382ed05de0b548288f03211e3fc42e5871321b24ce430780ec80bf0074001401f89d2007c84784e71e050166979910080ab0c8c13a400b809e00243fb87b7013200e4005911b056e1824223892f01b64fdc1fd40518caa0204347404f80061b6c02780ab00e9013e36d80090b960d14081804f0026308c0ae881c809f172c00486db068a040c0098753009e12fc58b8643024e2072027c0090db60d142e581030b8a004c34a8415019d01162e181f2806f011401b87530cb6002423c40458092010c1d3804f006e01141fa800918f601dc2e686430e661dac43e847d22360adc01386dc809f00dc5de4045806e1d4c32d80130be217f402180490ea60fd431e8045074e0312024c049006200dc1fa87530cb618fc88680090196084c2e6804d814a008a024c03700261d4c1fa865b0f6e18f431f80450dbe196c31e883b221a00241fa80fd0b9a141425340458d2e053a01bc03707ea0106021800911b500de1fa8091006e4d7404c8133001214140cc8022806f4d741fa8037014e02c4048807500120d149798657086e0c5c13b895f023600240578b090d7e0be405640378cae0244099801300e100ce2d585b10b46097c63d4001835e0002014c8cd00c21eda010c3592299007e14084e88033)) (q (ReplayFast.packedGroup 3 0x17442089fe8003001c154814b000e005c005801914220cdc0028a130e7e48843ea8861000200a44ff4001802e284419b8a130d02068439f92210faa21843eb88350fa6215c2d68a0b0002004c5b1805c8003005c5088a130e7e0d14009805d00022f2c506844b0f4d0016003801714220cdc0a5802307261d2491081a10faa1f5c4308835002200143d386830026210402e4005802e2844420855d1412283400285868023284419b874924421f443e28393140200441b789ff056a005200cc29b000d00561a6821916ed00162948527000a47cc0884013a6924ac4088852923e60012000c105002e2f8c3ad91f3035e) (q (ReplayFast.packedGroup 1 0x140a58001004602fc006935d055609f2002c017029601d4000c0db000e0a6c00382a9004600040038391001e04440218017142628045088507065a) (ReplayFast.packedGroup 0 0x18009003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31604 : (runProg 6 (evenMask 217) (s31604,get4 s31604 0) p31604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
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
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31604 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,Z7606,(R u1 Z4 1)⟩,⟨(R u24 Z975 24),(R Z4801 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5482,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u116 Z2686 116),(R Z6636 u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,Z7742,(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),(R Z4896 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2040,Z5615,Z2040,Z2040⟩,⟨Z2978,Z6995,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4274,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R Z3198 u46 46),Z7129,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1512 32),(R Z5337 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6414,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z7260 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7646,(R u65 Z29 65)⟩,⟨Z1045,(R (R Z4821 u72 72) u90 90),Z1045,Z1045⟩,⟨Z1912,Z5500,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z6899 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4002 u72 72),Z7776,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),Z5076,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5784,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R Z3014 u90 90),(R Z7017 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨Z1389,Z5244,Z1389,Z1389⟩,⟨Z2244,Z6188,Z2244,Z2244⟩,⟨(R u127 Z3248 127),Z7157,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4704,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1551 u90 90),Z5397,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2526 113),Z6464,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,Z7320,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7672,(R u65 Z66 65)⟩,⟨Z1074,(R Z4843 u72 72),Z1074,Z1074⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5530 u90 90),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u127 Z2840 127),Z6925,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4048 u72 72),(R (R Z7825 u108 108) u118 118),(R Z375 u4 4)⟩,⟨Z1273,Z5098,Z1273,Z1273⟩,⟨Z2115,Z6034,Z2115,Z2115⟩,⟨(R u127 Z3063 127),Z7047,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z683,(R Z4392 u90 90),Z683,Z683⟩,⟨(R u76 Z1430 76),Z5288,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2319 u46 46),Z6230,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3267 63),Z7216,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z864,(R Z4764 u72 72),Z864,Z864⟩,⟨Z1712,(R Z5423 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6510,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,Z7424,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,Z7705,(R u65 Z129 65)⟩,⟨(R u24 Z1092 24),(R Z4879 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2016,(R Z5569 u90 90),Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6975,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,Z4182,Z478,Z478⟩,⟨Z1296,Z5198,Z1296,Z1296⟩,⟨Z2146,Z6098,Z2146,Z2146⟩,⟨Z3124,(R Z7102 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u110 Z712 110),Z4558,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1491,Z5312,Z1491,Z1491⟩,⟨(R u110 Z2390 110),Z6306,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3318,Z7239,Z3318,Z3318⟩⟩,⟨⟨Z940,(R Z4783 u72 72),Z940,Z940⟩,⟨Z1789,Z5444,Z1789,Z1789⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6562 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3639,Z7571,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R Z7621 u118 118),(R u1 Z12 1)⟩,⟨(R u116 Z1000 116),(R Z4807 u72 72),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u116 Z1850 116),Z5488,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2690 116),Z6670,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3918 u90 90),Z7748,(R u65 Z238 65)⟩,⟨Z1167,(R Z4901 u72 72),Z1167,Z1167⟩,⟨(R u38 Z2044 38),Z5648,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2987,Z7001,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),Z4298,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1362 u31 31),(R Z5223 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨(R Z3203 u46 46),(R Z7135 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z746 79),Z4660,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1516 32),Z5350,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2478 u46 46),Z6424,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3463,Z7266,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7652,(R u65 Z34 65)⟩,⟨Z1051,(R (R Z4825 u72 72) u90 90),Z1051,Z1051⟩,⟨(R Z1922 u102 102),Z5505,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),Z6905,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,(R Z4020 u72 72),Z7786,Z300⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5082,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5824,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z3018,(R Z7025 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4344,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2250,Z6196,Z2250,Z2250⟩,⟨(R u127 Z3252 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4720,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5404,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6474 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,Z7333,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R Z7681 u108 108),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),(R Z4848 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1983,(R Z5545 u90 90),Z1983,Z1983⟩,⟨(R u127 Z2849 127),Z6940,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4136 u90 90),(R Z7836 u108 108),(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),(R Z5102 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2125,Z6050,Z2125,Z2125⟩,⟨Z3087,Z7058,Z3087,Z3087⟩⟩,⟨⟨(R Z694 u46 46),(R Z4408 u90 90),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1452,Z5294,Z1452,Z1452⟩,⟨(R u110 Z2328 110),Z6246,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7221,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z888,(R Z4768 u72 72),Z888,Z888⟩,⟨(R Z1759 u102 102),(R Z5428 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2551 49),(R Z6526 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,Z7444,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3864,Z7711,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1096,(R Z4883 u72 72),Z1096,Z1096⟩,⟨Z2028,(R Z5573 u90 90),Z2028,Z2028⟩,⟨(R u113 Z2940 113),Z6981,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4194,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1300,Z5203,Z1300,Z1300⟩,⟨Z2156,Z6108,Z2156,Z2156⟩,⟨(R u127 Z3151 127),Z7108,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u110 Z716 110),Z4570,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1496,Z5317,Z1496,Z1496⟩,⟨(R u110 Z2397 110),Z6324,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3347,(R Z7246 u118 118),Z3347,Z3347⟩⟩,⟨⟨Z950,(R Z4787 u72 72),Z950,Z950⟩,⟨Z1800,Z5450,Z1800,Z1800⟩,⟨(R u113 Z2633 113),Z6574,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7633,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4811 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5492,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2694 116),(R Z6688 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z261,(R Z3984 u72 72),(R Z7754 u108 108),Z261⟩,⟨(R Z1177 u88 88),Z5058,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2048,Z5764,Z2048,Z2048⟩,⟨Z2992,(R Z7007 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4306,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1369,(R Z5229 u90 90),Z1369,Z1369⟩,⟨Z2231,Z6166,Z2231,Z2231⟩,⟨(R u110 Z3219 110),Z7145,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4674,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1534,Z5374,Z1534,Z1534⟩,⟨(R Z2505 u108 108),(R Z6432 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3489,(R Z7276 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7659,(R u1 Z42 1)⟩,⟨Z1058,(R Z4832 u72 72),Z1058,Z1058⟩,⟨(R u38 Z1928 38),(R Z5509 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2767 38),Z6909,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4030 u72 72),(R Z7798 u108 108),(R u15 Z320 15)⟩,⟨(R u24 Z1205 24),Z5086,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2104,Z5835,Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R Z7036 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4358,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1401 32),Z5271,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2259,Z6206,Z2259,Z2259⟩,⟨(R u127 Z3256 127),Z7181,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4752 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5412,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6490,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,(R Z7357 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3830,Z7690,(R Z113 u4 4)⟩,⟨Z1083,(R Z4863 u72 72),Z1083,Z1083⟩,⟨Z1999,(R Z5549 u90 90),Z1999,Z1999⟩,⟨Z2859,Z6962,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1287,Z5135,Z1287,Z1287⟩,⟨Z2134,Z6062,Z2134,Z2134⟩,⟨(R u116 Z3099 116),Z7081,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z702,(R Z4416 u90 90),Z702,Z702⟩,⟨(R Z1470 u31 31),Z5299,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u110 Z2375 110),Z6256,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3291 127),Z7228,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4772 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1763 u102 102),Z5433,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2575 113),Z6538,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3614,(R Z7448 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3874,(R (R Z7725 u108 108) u118 118),Z194⟩,⟨Z1119,(R Z4888 u72 72),Z1119,Z1119⟩,⟨(R u38 Z2032 38),(R Z5580 u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2952 113),Z6985,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4232,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1304,Z5207,Z1304,Z1304⟩,⟨(R u110 Z2169 110),Z6122,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3163 127),Z7117,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4584,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1501 32),Z5323,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2401,Z6346,Z2401,Z2401⟩,⟨Z3412,Z7250,Z3412,Z3412⟩⟩,⟨⟨Z964,(R Z4793 u72 72),Z964,Z964⟩,⟨Z1815,Z5466,Z1815,Z1815⟩,⟨(R u116 Z2678 116),Z6600,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3653,Z7590,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,Z7642,(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4816 u72 72) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1873 38),Z5496,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 Z2698 116),Z6893,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z281,(R Z3992 u72 72),(R Z7762 u108 108),Z281⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5071,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2062,Z5772,Z2062,Z2062⟩,⟨Z3003,(R Z7011 u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z603 76),(R Z4316 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1381,(R Z5234 u90 90),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6174,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3237 63),Z7151,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5379,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6450,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,Z7282,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3764,(R Z7665 u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1069,(R Z4837 u72 72),Z1069,Z1069⟩,⟨(R u38 Z1936 38),(R Z5517 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2814 63),(R Z6915 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4040 u72 72),Z7807,(R u79 Z344 79)⟩,⟨Z1248,Z5090,Z1248,Z1248⟩,⟨Z2109,Z5857,Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z7042,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4366,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1412 32),Z5276,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2315,(R Z6214 u108 108),Z2315,Z2315⟩,⟨(R u127 Z3260 127),Z7195,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5417,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6498,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3569,(R Z7381 u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3848,Z7696,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1088 24),(R Z4867 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2006,(R Z5563 u90 90),Z2006,Z2006⟩,⟨(R u116 Z2902 116),Z6970,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4170,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1292,Z5193,Z1292,Z1292⟩,⟨Z2139,Z6078,Z2139,Z2139⟩,⟨Z3110,Z7098,Z3110,Z3110⟩⟩,⟨⟨(R u110 Z706 110),Z4456,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1480,Z5307,Z1480,Z1480⟩,⟨(R u110 Z2381 110),(R Z6286 u118 118),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3296 127),(R Z7233 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z917,(R Z4778 u72 72),Z917,Z917⟩,⟨Z1772,Z5439,Z1772,Z1772⟩,⟨(R u49 Z2606 49),Z6546,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3619,(R (R Z7481 u108 108) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,Z7735,(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4892 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2036,(R Z5585 u90 90),Z2036,Z2036⟩,⟨(R u113 Z2958 113),Z6991,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4248,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1308,Z5212,Z1308,Z1308⟩,⟨(R u110 Z2180 110),Z6130,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3175,Z7122,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),Z4634,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1506,(R Z5327 u90 90),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6406,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,Z7256,Z3451,Z3451⟩⟩,⟨⟨Z969,(R Z4797 u72 72),Z969,Z969⟩,⟨Z1820,Z5470,Z1820,Z1820⟩,⟨(R u116 Z2682 116),(R Z6624 u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3671,Z7597,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7611,(R u1 Z5 1)⟩,⟨(R u24 Z981 24),(R Z4803 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5484,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u116 Z2687 116),(R Z6648 u118 118),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R Z7743 u108 108),(R u65 Z232 65)⟩,⟨(R u24 Z1133 24),(R Z4898 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u38 Z2041 38),Z5636,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2981,(R Z6996 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4276,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨Z2191,Z6142,Z2191,Z2191⟩,⟨(R Z3200 u46 46),Z7130,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z743 79),Z4648,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1513 32),(R Z5338 u90 90),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3458,(R Z7263 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7647 u108 108),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z4822 u72 72) u90 90),Z1046,Z1046⟩,⟨(R Z1918 u102 102),Z5501,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6900,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4010 u72 72),(R Z7777 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5078,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5817,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z3015 u90 90),(R Z7020 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4330,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨Z2245,Z6190,Z2245,Z2245⟩,⟨(R u127 Z3249 127),(R Z7158 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4708,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5399,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6466,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3519,Z7322,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R Z7673 u108 108),(R u65 Z67 65)⟩,⟨Z1075,(R Z4845 u72 72),Z1075,Z1075⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5531 u90 90),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u127 Z2841 127),(R Z6927 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z4126,(R Z7826 u108 108),Z406⟩,⟨Z1274,Z5099,Z1274,Z1274⟩,⟨Z2119,Z6036,Z2119,Z2119⟩,⟨Z3068,(R Z7048 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z688,(R Z4396 u90 90),Z688,Z688⟩,⟨(R u76 Z1440 76),Z5290,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2321,Z6232,Z2321,Z2321⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7217,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z885,(R Z4765 u72 72),Z885,Z885⟩,⟨(R u38 Z1723 38),(R Z5424 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2548 49),Z6512,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3585,Z7426,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7706,(R u65 Z130 65)⟩,⟨Z1093,(R Z4880 u72 72),Z1093,Z1093⟩,⟨Z2024,(R Z5570 u90 90),Z2024,Z2024⟩,⟨(R u49 Z2927 49),Z6976,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4184,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1297,Z5200,Z1297,Z1297⟩,⟨Z2150,Z6102,Z2150,Z2150⟩,⟨(R u63 Z3127 63),(R Z7105 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u110 Z713 110),Z4560,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1492,(R Z5313 u90 90),Z1492,Z1492⟩,⟨(R u110 Z2393 110),Z6310,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3320,Z7240,Z3320,Z3320⟩⟩,⟨⟨Z941,(R Z4784 u72 72),Z941,Z941⟩,⟨Z1791,Z5446,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6564 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3641,Z7572,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7622,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z4808 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5489,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2691 116),Z6672,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3978 u72 72),(R Z7749 u108 108),(R u65 Z239 65)⟩,⟨Z1168,(R Z4902 u72 72),Z1168,Z1168⟩,⟨(R u38 Z2045 38),Z5665,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2989,Z7002,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z4300,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1363 u31 31),(R Z5225 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2212,(R Z6150 u108 108),Z2212,Z2212⟩,⟨(R u110 Z3209 110),Z7136,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4664,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,Z5351,Z1519,Z1519⟩,⟨Z2479,Z6426,Z2479,Z2479⟩,⟨Z3465,(R Z7267 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7653,Z35⟩,⟨Z1052,(R Z4828 u72 72),Z1052,Z1052⟩,⟨Z1923,Z5506,Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6906,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4024 u72 72),(R (R Z7789 u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5083,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7026,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1395 32),Z5256,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2253,Z6198,Z2253,Z2253⟩,⟨(R u127 Z3253 127),(R Z7166 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4728,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5405,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2531 113),(R Z6476 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3547,Z7336,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R Z7687 u118 118),(R u65 Z71 65)⟩,⟨(R u24 Z1079 24),(R Z4860 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1989,(R Z5546 u90 90),Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R Z6941 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R Z7842 u118 118),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),(R Z5103 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2130,Z6054,Z2130,Z2130⟩,⟨(R Z3093 u52 52),(R Z7063 u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4412 u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1465,Z5295,Z1465,Z1465⟩,⟨(R u110 Z2329 110),Z6250,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3272 63),(R Z7222 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z889,(R Z4769 u72 72),Z889,Z889⟩,⟨(R Z1760 u102 102),(R Z5429 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6530,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3596,Z7445,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3866,(R Z7716 u118 118),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1107,(R Z4885 u72 72),Z1107,Z1107⟩,⟨Z2029,(R Z5574 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6982,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z484,Z4216,Z484,Z484⟩,⟨Z1301,Z5204,Z1301,Z1301⟩,⟨(R Z2157 u46 46),Z6110,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3152 127),Z7111,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u110 Z717 110),Z4572,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1497,Z5319,Z1497,Z1497⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6326,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3392,Z7247,Z3392,Z3392⟩⟩,⟨⟨Z951,(R Z4789 u72 72),Z951,Z951⟩,⟨Z1812,Z5451,Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z6576,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,Z7587,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7634,(R u65 Z22 65)⟩,⟨(R u116 Z1011 116),(R Z4812 u72 72),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5493,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2695 116),(R Z6710 u118 118),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3986 u72 72),(R Z7757 u118 118),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),(R Z5059 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2049,Z5768,Z2049,Z2049⟩,⟨Z2994,Z7008,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z594 76),Z4310,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1371,(R Z5231 u90 90),Z1371,Z1371⟩,⟨Z2235,Z6168,Z2235,Z2235⟩,⟨(R u110 Z3222 110),Z7146,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1535,Z5375,Z1535,Z1535⟩,⟨(R u49 Z2509 49),(R Z6442 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3491,Z7277,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,Z7660,(R u1 Z43 1)⟩,⟨Z1059,(R Z4834 u72 72),Z1059,Z1059⟩,⟨(R u38 Z1930 38),(R Z5511 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2773 38),Z6910,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4034 u72 72),(R Z7801 u118 118),(R u79 Z340 79)⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨Z2105,Z5839,Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z7038,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4360,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1405 32),Z5273,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2266 u12 12),Z6208,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3257 127),Z7189,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5413,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6492,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3563,(R Z7360 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3842,Z7691,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1085,(R Z4864 u72 72),Z1085,Z1085⟩,⟨Z2001,(R Z5559 u90 90),Z2001,Z2001⟩,⟨(R u24 Z2875 24),Z6964,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1289,Z5137,Z1289,Z1289⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨Z3101,Z7095,Z3101,Z3101⟩⟩,⟨⟨Z703,(R Z4419 u90 90),Z703,Z703⟩,⟨(R Z1471 u31 31),Z5300,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u110 Z2377 110),Z6258,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3292 127),Z7229,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z913,(R Z4774 u72 72),Z913,Z913⟩,⟨Z1765,Z5435,Z1765,Z1765⟩,⟨(R u113 Z2576 113),Z6540,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3615,(R Z7451 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R Z7726 u108 108),(R u1 Z200 1)⟩,⟨(R Z1123 u88 88),(R Z4889 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u38 Z2033 38),(R Z5581 u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2953 113),Z6986,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4240,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1305,(R Z5208 u90 90),Z1305,Z1305⟩,⟨Z2171,Z6124,Z2171,Z2171⟩,⟨(R u127 Z3164 127),Z7118,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4588,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1502 32),Z5324,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6348,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,Z7251,Z3417,Z3417⟩⟩,⟨⟨Z965,(R Z4794 u72 72),Z965,Z965⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨(R u116 Z2679 116),Z6604,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3654,Z7591,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,Z7643,(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4818 u72 72) u90 90),Z1025,Z1025⟩,⟨Z1886,Z5497,Z1886,Z1886⟩,⟨(R u116 Z2699 116),Z6894,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z290,(R (R Z3994 u72 72) u90 90),(R Z7768 u118 118),Z290⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5073,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2064,Z5775,Z2064,Z2064⟩,⟨Z3005,(R Z7014 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4318,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1382,Z5237,Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z6182,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3238 63),Z7152,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4692,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5380,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6452,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R (R Z7285 u108 108) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3765,Z7667,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,(R Z4839 u72 72),Z1070,Z1070⟩,⟨(R u38 Z1937 38),(R Z5519 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2826 63),Z6916,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4042 u72 72),(R (R Z7810 u108 108) u118 118),(R u79 Z346 79)⟩,⟨Z1256,Z5092,Z1256,Z1256⟩,⟨Z2110,Z5858,Z2110,Z2110⟩,⟨(R u127 Z3057 127),Z7043,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4368,Z669,Z669⟩,⟨(R Z1418 u12 12),Z5285,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2316 u46 46),(R Z6216 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3261 127),(R Z7200 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6500,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R (R Z7390 u108 108) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7697,(R u65 Z126 65)⟩,⟨(R u24 Z1089 24),(R Z4876 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2007,(R Z5564 u90 90),Z2007,Z2007⟩,⟨(R (R Z2909 u88 88) u118 118),Z6972,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1293,(R Z5194 u90 90),Z1293,Z1293⟩,⟨Z2140,(R Z6082 u108 108),Z2140,Z2140⟩,⟨(R u116 Z3112 116),Z7099,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u110 Z707 110),Z4488,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1481,Z5308,Z1481,Z1481⟩,⟨(R u110 Z2384 110),Z6290,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3298 127),(R Z7236 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z922,(R Z4780 u72 72),Z922,Z922⟩,⟨Z1782,Z5440,Z1782,Z1782⟩,⟨(R u49 Z2609 49),Z6548,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,Z7567,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R Z7739 u118 118),(R u65 Z221 65)⟩,⟨(R Z1127 u118 118),(R Z4893 u72 72),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2037,(R Z5586 u90 90),Z2037,Z2037⟩,⟨Z2961,Z6992,Z2961,Z2961⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨Z1310,Z5215,Z1310,Z1310⟩,⟨(R u110 Z2181 110),Z6132,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3177,(R Z7123 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1507,(R Z5328 u90 90),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6408,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,Z7257,Z3452,Z3452⟩⟩,⟨⟨Z970,(R Z4798 u72 72),Z970,Z970⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R u116 Z2683 116),Z6626,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3675,Z7598,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R Z7613 u108 108),(R u1 Z6 1)⟩,⟨(R (R Z994 u4 4) u52 52),(R Z4805 u72 72),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨Z1845,Z5486,Z1845,Z1845⟩,⟨(R u116 Z2688 116),Z6652,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7746 u118 118),(R u65 Z233 65)⟩,⟨Z1141,(R Z4899 u72 72),Z1141,Z1141⟩,⟨(R u38 Z2042 38),Z5639,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2984,(R Z6999 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4286,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1344,Z5221,Z1344,Z1344⟩,⟨Z2193,Z6144,Z2193,Z2193⟩,⟨(R Z3201 u46 46),Z7131,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z744 79),Z4652,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1514 32),(R Z5339 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2476 u46 46),Z6418,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3460,Z7264,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7650 u118 118),(R u65 Z31 65)⟩,⟨Z1048,(R (R Z4823 u72 72) u90 90),Z1048,Z1048⟩,⟨(R Z1919 u102 102),Z5503,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6901,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4012 u72 72),(R Z7780 u118 118),(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5080,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5819,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z3016 u90 90),Z7021,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4332,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1392,Z5248,Z1392,Z1392⟩,⟨Z2247,Z6192,Z2247,Z2247⟩,⟨(R u127 Z3250 127),(R Z7161 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4712,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5400,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6468,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3522,(R Z7330 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,Z7677,(R u65 Z68 65)⟩,⟨Z1076,(R Z4846 u72 72),Z1076,Z1076⟩,⟨Z1977,(R Z5543 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6930 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R Z7832 u118 118),(R u1 Z414 1)⟩,⟨Z1277,Z5100,Z1277,Z1277⟩,⟨Z2121,Z6038,Z2121,Z2121⟩,⟨Z3071,Z7052,Z3071,Z3071⟩⟩,⟨⟨Z692,(R Z4400 u90 90),Z692,Z692⟩,⟨(R (R Z1442 u90 90) u96 96),Z5292,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u110 Z2326 110),Z6234,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3269 63),Z7218,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z886,(R Z4766 u72 72),Z886,Z886⟩,⟨(R u38 Z1725 38),(R Z5425 u90 90),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2549 49),(R Z6514 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z7432 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3862,(R Z7707 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1094,(R Z4881 u72 72),Z1094,Z1094⟩,⟨Z2025,(R Z5571 u90 90),Z2025,Z2025⟩,⟨(R u49 Z2930 49),(R Z6977 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4186,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1298,Z5201,Z1298,Z1298⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R u63 Z3128 63),Z7106,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z714,Z4564,Z714,Z714⟩,⟨Z1493,Z5314,Z1493,Z1493⟩,⟨(R u110 (R Z2395 u102 102) 110),Z6312,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨Z3324,Z7241,Z3324,Z3324⟩⟩,⟨⟨Z948,(R (R Z4785 u72 72) u90 90),Z948,Z948⟩,⟨Z1796,Z5447,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6566,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3642,(R Z7573 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7626 u108 108),(R u65 Z19 65)⟩,⟨(R u116 Z1005 116),(R Z4809 u72 72),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5490,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2692 116),(R (R Z6682 u108 108) u118 118),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z244,(R Z3980 u72 72),(R Z7752 u118 118),Z244⟩,⟨Z1171,(R Z4903 u72 72),Z1171,Z1171⟩,⟨(R u38 Z2046 38),Z5692,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2990,Z7003,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),Z4302,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1364 u31 31),(R Z5227 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2214,(R Z6152 u108 108),Z2214,Z2214⟩,⟨(R u110 Z3213 110),Z7137,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4668,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1520,Z5360,Z1520,Z1520⟩,⟨(R u110 Z2494 110),Z6428,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3467,(R Z7270 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7655 u108 108),(R u1 Z40 1)⟩,⟨Z1053,(R Z4830 u72 72),Z1053,Z1053⟩,⟨(R u38 Z1925 38),Z5507,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),Z6907,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4026 u72 72),(R Z7796 u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),Z5084,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2084,Z5832,Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R (R Z7029 u108 108) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4354,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1398,Z5269,Z1398,Z1398⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨(R u127 Z3254 127),(R Z7172 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4732,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5406,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2532 113),(R Z6486 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3553,Z7342,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z7688,Z88⟩,⟨(R u24 Z1080 24),(R Z4861 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1990,(R Z5547 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R Z6944 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R (R Z7848 u108 108) u118 118),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),(R Z5113 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2131,Z6056,Z2131,Z2131⟩,⟨Z3094,Z7067,Z3094,Z3094⟩⟩,⟨⟨(R Z696 u46 46),(R Z4414 u90 90),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1468 u31 31),Z5296,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u110 Z2330 110),Z6252,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7226,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z902,(R (R Z4770 u72 72) u90 90),Z902,Z902⟩,⟨(R Z1761 u102 102),(R Z5430 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6532,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3602,Z7446,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3868,Z7717,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1108,(R Z4886 u72 72),Z1108,Z1108⟩,⟨Z2030,(R Z5576 u90 90),Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6983,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4228,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1302,Z5205,Z1302,Z1302⟩,⟨(R u110 Z2167 110),Z6118,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3154 127),Z7112,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z718,Z4576,Z718,Z718⟩,⟨Z1499,Z5320,Z1499,Z1499⟩,⟨(R u110 (R Z2399 u102 102) 110),(R Z6330 u108 108),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨Z3395,Z7248,Z3395,Z3395⟩⟩,⟨⟨Z960,(R Z4791 u72 72),Z960,Z960⟩,⟨Z1813,Z5452,Z1813,Z1813⟩,⟨(R u113 Z2635 113),(R Z6582 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,Z7636,(R u65 Z23 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4813 u72 72) u90 90),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5494,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2696 116),Z6891,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3988 u72 72),Z7758,(R u38 Z263 38)⟩,⟨(R Z1180 u88 88),Z5063,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2050,Z5769,Z2050,Z2050⟩,⟨Z2997,Z7009,Z2997,Z2997⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4312,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1375,(R Z5232 u90 90),Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z6170,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3225 u118 118),(R Z7147 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1536,Z5376,Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3493,(R Z7278 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7661,(R u1 Z44 1)⟩,⟨Z1063,(R Z4835 u72 72),Z1063,Z1063⟩,⟨(R u38 Z1931 38),(R Z5514 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2775,Z6911,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z341 79),(R Z4036 u72 72),Z7802,(R u79 Z341 79)⟩,⟨Z1236,(R Z5088 u90 90),Z1236,Z1236⟩,⟨Z2107,Z5841,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7040,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4362,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1407 32),Z5274,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2268 u12 12),Z6210,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3258 127),Z7191,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4754 u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5415,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6494,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3564,Z7370,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3843,(R Z7692 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1086,(R Z4865 u72 72),Z1086,Z1086⟩,⟨Z2002,(R Z5560 u90 90),Z2002,Z2002⟩,⟨(R Z2880 u52 52),Z6965,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1290,Z5172,Z1290,Z1290⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u116 Z3106 116),Z7096,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4420 u90 90),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1478,Z5301,Z1478,Z1478⟩,⟨(R u110 Z2378 110),Z6270,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3293 127),Z7230,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4776 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1770,Z5436,Z1770,Z1770⟩,⟨(R u113 Z2577 113),Z6542,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3616,(R Z7472 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3876,Z7733,(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4890 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u38 Z2034 38),(R Z5582 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2955 113),(R Z6987 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4244,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1306,Z5209,Z1306,Z1306⟩,⟨Z2172,Z6126,Z2172,Z2172⟩,⟨(R u127 Z3165 127),Z7119,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4624,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1503 32),Z5325,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6402,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z7252 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z966,(R Z4795 u72 72),Z966,Z966⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨(R u116 Z2680 116),(R Z6610 u108 108),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3656,(R Z7592 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,Z7644,(R u65 Z27 65)⟩,⟨Z1037,(R (R Z4819 u72 72) u90 90),Z1037,Z1037⟩,⟨Z1897,Z5498,Z1897,Z1897⟩,⟨Z2700,Z6895,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3996 u72 72) u90 90),(R Z7774 u118 118),(R Z294 u72 72)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5074 u90 90),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2073,Z5777,Z2073,Z2073⟩,⟨Z3012,Z7015,Z3012,Z3012⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4320,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1387,Z5240,Z1387,Z1387⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨(R u63 Z3241 63),(R Z7153 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨(R (R Z1549 u90 90) u96 96),Z5393,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7286 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3767,(R Z7668 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1071,(R Z4841 u72 72),Z1071,Z1071⟩,⟨(R u38 Z1940 38),(R Z5520 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2834 127),Z6919,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4044 u72 72),(R Z7817 u118 118),(R Z349 u72 72)⟩,⟨Z1259,Z5095,Z1259,Z1259⟩,⟨Z2112,Z5915,Z2112,Z2112⟩,⟨(R u127 Z3061 127),Z7044,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,(R Z4376 u90 90),Z671,Z671⟩,⟨(R u76 Z1428 76),Z5286,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2317 u46 46),(R Z6226 u118 118),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3263 127),Z7201,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4760 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6502,Z2541,Z2541⟩,⟨Z3574,Z7413,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,Z7699,(R u65 Z127 65)⟩,⟨(R u24 Z1090 24),(R Z4877 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2009,(R Z5566 u90 90),Z2009,Z2009⟩,⟨Z2912,Z6973,Z2912,Z2912⟩⟩,⟨⟨Z455,Z4176,Z455,Z455⟩,⟨Z1294,Z5195,Z1294,Z1294⟩,⟨Z2144,(R Z6094 u118 118),Z2144,Z2144⟩,⟨(R u116 Z3115 116),Z7100,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u110 Z710 110),Z4492,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1482,Z5310,Z1482,Z1482⟩,⟨(R u110 Z2386 110),Z6292,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R Z3316 u96 96),Z7237,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z934,(R Z4781 u72 72),Z934,Z934⟩,⟨Z1783,Z5441,Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R Z6550 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,Z7568,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,Z7740,(R u65 Z225 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4894 u72 72),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2038,Z5610,Z2038,Z2038⟩,⟨Z2965,Z6993,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4256,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1311,Z5216,Z1311,Z1311⟩,⟨Z2182,Z6134,Z2182,Z2182⟩,⟨Z3184,Z7127,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z737 15),Z4638,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1510,(R Z5330 u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3454,Z7258,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4799 u72 72) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1829,Z5472,Z1829,Z1829⟩,⟨(R u116 Z2684 116),Z6632,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3680,(R Z7600 u108 108),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3688,Z7617,(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z4806 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z5487,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2689 116),(R Z6654 u108 108),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7747,(R u65 Z237 65)⟩,⟨Z1142,(R Z4900 u72 72),Z1142,Z1142⟩,⟨(R u38 Z2043 38),Z5641,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2986,Z7000,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),Z4292,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1355,(R Z5222 u90 90),Z1355,Z1355⟩,⟨Z2197,Z6146,Z2197,Z2197⟩,⟨(R Z3202 u46 46),(R Z7132 u108 108),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z745 79),Z4656,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1515 32),Z5349,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2477 u46 46),Z6422,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3462,Z7265,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7651,(R u65 Z32 65)⟩,⟨Z1049,(R (R Z4824 u72 72) u90 90),Z1049,Z1049⟩,⟨(R Z1920 u102 102),Z5504,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6902,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4018 u72 72),Z7781,(R (R Z299 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5081,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2081 u72 72),Z5821,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z3017 u90 90),(R Z7022 u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4342,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1393,Z5251,Z1393,Z1393⟩,⟨Z2248,Z6194,Z2248,Z2248⟩,⟨(R u127 Z3251 127),Z7162,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4716,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5401,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6470,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,Z7331,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R (R Z7680 u108 108) u118 118),(R u65 Z69 65)⟩,⟨(R u24 Z1077 24),(R Z4847 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1978,(R Z5544 u90 90),Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6939,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R (R Z7835 u108 108) u118 118),(R u1 Z415 1)⟩,⟨Z1280,Z5101,Z1280,Z1280⟩,⟨Z2122,Z6042,Z2122,Z2122⟩,⟨Z3075,Z7056,Z3075,Z3075⟩⟩,⟨⟨(R Z693 u46 46),(R Z4404 u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R u110 Z2327 110),Z6242,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3270 63),Z7220,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z887,(R Z4767 u72 72),Z887,Z887⟩,⟨Z1736,(R Z5427 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2550 49),(R Z6516 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,(R Z7442 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3863,(R Z7710 u118 118),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1095,(R Z4882 u72 72),Z1095,Z1095⟩,⟨Z2027,(R Z5572 u90 90),Z2027,Z2027⟩,⟨(R u49 Z2932 49),(R Z6980 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4188,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1299,Z5202,Z1299,Z1299⟩,⟨Z2152,Z6106,Z2152,Z2152⟩,⟨(R u63 Z3140 63),Z7107,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u110 Z715 110),Z4568,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1494,Z5315,Z1494,Z1494⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6318,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3325,(R Z7243 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z949,(R Z4786 u72 72),Z949,Z949⟩,⟨Z1798,Z5448,Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z6568,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7632 u118 118),(R u65 Z20 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4810 u72 72),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u116 Z1856 116),Z5491,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2693 116),(R Z6686 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z247,(R Z3982 u72 72),Z7753,Z247⟩,⟨(R Z1176 u88 88),Z5057,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2047,Z5699,Z2047,Z2047⟩,⟨Z2991,(R Z7004 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z557 79),Z4304,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1366 u31 31),(R Z5228 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2229,(R Z6162 u118 118),Z2229,Z2229⟩,⟨(R u110 Z3215 110),Z7144,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z749 79),Z4672,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1525,Z5362,Z1525,Z1525⟩,⟨(R u110 Z2495 110),(R Z6430 u108 108),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3488,(R Z7273 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7658 u118 118),(R u1 Z41 1)⟩,⟨Z1057,(R Z4831 u72 72),Z1057,Z1057⟩,⟨(R u38 Z1927 38),Z5508,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2750 u118 118),Z6908,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4028 u72 72),Z7797,(R u15 Z317 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5085,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2096,Z5833,Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z7030 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4356,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1399 32),Z5270,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2256,Z6202,Z2256,Z2256⟩,⟨(R u127 Z3255 127),Z7177,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4751 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1659,Z5409,Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R Z6488 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,Z7355,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,Z7689,(R u1 Z104 1)⟩,⟨Z1082,(R Z4862 u72 72),Z1082,Z1082⟩,⟨Z1998,(R Z5548 u90 90),Z1998,Z1998⟩,⟨Z2855,Z6960,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),(R Z5114 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2133,Z6058,Z2133,Z2133⟩,⟨(R Z3096 u52 52),Z7069,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4415 u90 90),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1469 u31 31),Z5298,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2347,Z6254,Z2347,Z2347⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7227,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z903,(R Z4771 u72 72),Z903,Z903⟩,⟨Z1762,Z5431,Z1762,Z1762⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6536,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3613,Z7447,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3873,Z7722,(R (R u68 Z190 68) u72 72)⟩,⟨Z1110,(R Z4887 u72 72),Z1110,Z1110⟩,⟨(R u38 Z2031 38),(R Z5579 u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2947 113),Z6984,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4230,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1303,Z5206,Z1303,Z1303⟩,⟨(R u110 Z2168 110),Z6120,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3162 127),(R Z7113 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4580,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨(R u110 (R Z2400 u102 102) 110),(R Z6342 u118 118),(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨Z3397,Z7249,Z3397,Z3397⟩⟩,⟨⟨Z961,(R Z4792 u72 72),Z961,Z961⟩,⟨Z1814,Z5465,Z1814,Z1814⟩,⟨(R u113 Z2636 113),(R Z6594 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3652,Z7589,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7638 u108 108),(R u65 Z24 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4814 u72 72) u90 90),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1871,Z5495,Z1871,Z1871⟩,⟨(R u116 Z2697 116),Z6892,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3990 u72 72),(R (R Z7761 u108 108) u118 118),(R u38 Z267 38)⟩,⟨Z1181,Z5067,Z1181,Z1181⟩,⟨Z2061,Z5770,Z2061,Z2061⟩,⟨Z3002,Z7010,Z3002,Z3002⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4314 u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1376,(R Z5233 u90 90),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z6172,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7150 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4684,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1546,Z5378,Z1546,Z1546⟩,⟨(R u49 Z2514 49),Z6448,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,(R Z7281 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7662 u108 108),(R u1 Z45 1)⟩,⟨Z1064,(R Z4836 u72 72),Z1064,Z1064⟩,⟨(R u38 Z1934 38),(R Z5516 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2806,(R Z6912 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),(R Z4038 u72 72),(R Z7806 u118 118),(R u79 Z343 79)⟩,⟨Z1247,Z5089,Z1247,Z1247⟩,⟨Z2108,Z5848,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7041,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4364,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1409,Z5275,Z1409,Z1409⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7193,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4755 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6496,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,(R Z7378 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3847,(R Z7695 u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1087 24),(R Z4866 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2004,(R Z5562 u90 90),Z2004,Z2004⟩,⟨(R u116 Z2891 116),(R Z6969 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1291,Z5191,Z1291,Z1291⟩,⟨Z2138,Z6076,Z2138,Z2138⟩,⟨(R u116 Z3108 116),Z7097,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z705,Z4448,Z705,Z705⟩,⟨Z1479,Z5305,Z1479,Z1479⟩,⟨(R u110 Z2380 110),(R Z6274 u108 108),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3295 127),Z7231,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4777 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1771,Z5437,Z1771,Z1771⟩,⟨Z2594,Z6544,Z2594,Z2594⟩,⟨Z3618,(R Z7477 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3878,Z7734,(R u1 Z211 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4891 u72 72),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2035,(R Z5584 u90 90),Z2035,Z2035⟩,⟨(R u113 Z2956 113),(R Z6990 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4246,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u110 Z2179 110),Z6128,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3166 127),Z7121,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4628,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 Z1504 32),Z5326,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6404,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z7255 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z967,(R Z4796 u72 72),Z967,Z967⟩,⟨Z1819,Z5469,Z1819,Z1819⟩,⟨(R u116 Z2681 116),(R Z6622 u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3661,Z7596,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,Z7645,(R u65 Z28 65)⟩,⟨Z1038,(R (R Z4820 u72 72) u90 90),Z1038,Z1038⟩,⟨Z1911,Z5499,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z6896 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3998 u72 72),Z7775,(R (R Z295 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5075,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2077 u102 102),Z5783,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z3013 u90 90),Z7016,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4322,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1388,Z5241,Z1388,Z1388⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7156 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4700,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1550 u96 96),Z5394,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2525 113),Z6456,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3514,(R Z7292 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3773,(R Z7671 u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1072,(R Z4842 u72 72),Z1072,Z1072⟩,⟨(R u38 Z1943 38),(R Z5525 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),Z6922,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4046 u72 72),(R Z7821 u118 118),(R u24 Z369 24)⟩,⟨Z1260,Z5096,Z1260,Z1260⟩,⟨Z2113,Z6030,Z2113,Z2113⟩,⟨(R u127 Z3062 127),Z7046,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z679,(R Z4384 u90 90),Z679,Z679⟩,⟨Z1429,Z5287,Z1429,Z1429⟩,⟨(R Z2318 u46 46),(R Z6228 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3265 63),Z7215,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4762 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5421 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6508,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,Z7422,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,Z7704,(R u65 Z128 65)⟩,⟨(R u24 Z1091 24),(R Z4878 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2013,(R Z5568 u90 90),Z2013,Z2013⟩,⟨(R u49 Z2920 49),Z6974,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨Z1295,Z5196,Z1295,Z1295⟩,⟨Z2145,(R Z6096 u118 118),Z2145,Z2145⟩,⟨(R Z3120 u108 108),Z7101,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z711,Z4500,Z711,Z711⟩,⟨Z1490,Z5311,Z1490,Z1490⟩,⟨(R u110 Z2387 110),Z6298,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3317,Z7238,Z3317,Z3317⟩⟩,⟨⟨Z935,(R Z4782 u72 72),Z935,Z935⟩,⟨Z1788,Z5442,Z1788,Z1788⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6552 u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3637,Z7569,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,Z7741,(R u65 Z226 65)⟩,⟨Z1129,(R Z4895 u72 72),Z1129,Z1129⟩,⟨Z2039,Z5611,Z2039,Z2039⟩,⟨Z2977,Z6994,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4260 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1312,Z5218,Z1312,Z1312⟩,⟨(R Z2186 u108 108),Z6136,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3195,Z7128,Z3195,Z3195⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4640,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1511 32),(R Z5333 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6412,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,Z7259,Z3455,Z3455⟩⟩,⟨⟨Z972,(R Z4800 u72 72),Z972,Z972⟩,⟨(R Z1840 u4 4),Z5481,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u116 Z2685 116),(R Z6634 u108 108),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3682,Z7604,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31604 ok31604)
