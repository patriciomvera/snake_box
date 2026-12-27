import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 882780299124572168) (lf 90117)) (node (lf 1400995) (lf 123156241842240) (lf 8560118003799113007142) (lf 1400995)) (node (lf 1026932878448541828) (lf 837768491032854580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 134155384815652) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3293533) (lf 9002812825677532119052) (lf 5033517067)) (node (lf 1351139265865924620) (lf 837753097467265048) (lf 8560118010396182773810) (lf 1351139265865924620)) (node (lf 51132458688581) (lf 1008918473160097856) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 1044957721445335096) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876947) (lf 918823944382414872) (lf 8560090972305744085012) (lf 10268876947)) (node (lf 1098981675520925874) (lf 981870486713860124) (lf 1098979471933669432) (lf 1098981675520925874)) (node (lf 16376283332) (lf 9298239996915272777818) (lf 16376283332) (lf 16376283332)) (node (lf 1153058410315284712) (lf 115455096930384) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51129237069845) (lf 927837191689322542) (lf 846777889042399268) (lf 51129237069845)) (node (lf 102816351084699) (lf 98960341893160) (lf 111056849141834) (lf 102816351084699)) (node (lf 794719) (lf 76972190007308) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 666607514057605128) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3359035) (lf 74774039101448) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1080976071694614604) (lf 945847187119161382) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 9150503893848021368884) (lf 4765294601) (lf 4765294601)) (node (lf 131957033582820) (lf 1004400584847409194) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13758472331) (lf 3285391) (lf 7453367388276404027404) (lf 13758472331)) (node (lf 92484965266054652776169490) (lf 8855247886883911794712) (lf 97862709542962) (lf 92484965266054652776169490)) (node (lf 112713566560397) (lf 1135039055815114816) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936103172250566708) (lf 103360469106748) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893319) (lf 783715955829489692) (lf 882786896194338836) (lf 10268893319)) (node (lf 135801968418967) (lf 9297969746852769595420) (lf 103360267681852) (lf 135801968418967)) (node (lf 135804116066455) (lf 860280996443275272) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 122609640079442) (lf 16846315739) (lf 16846315739))) (node (node (lf 720662262378037388) (lf 927848737702264884) (lf 891820483057057828) (lf 720662262378037388)) (node (lf 4094124061) (lf 1116994970222805032) (lf 115455969394770) (lf 4094124061)) (node (lf 15101313184) (lf 882810540257738772) (lf 15101313184) (lf 15101313184)) (node (lf 17249050849) (lf 74772964999176) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 666609716570521612) (lf 9463472261)) (node (lf 31338833158153) (lf 1008923977362178134) (lf 828755797172748330) (lf 31338833158153)) (node (lf 7047159817) (lf 9298276004821570879540) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930637) (lf 1099000916034355242) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3473785) (lf 76973062357004) (lf 13892706439)) (node (lf 31339638579237) (lf 1116976278525181976) (lf 7748479288848530505784) (lf 31339638579237)) (node (lf 1071978770998051014) (lf 9298167931624653324364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 107758515617860) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 1116999920441557020) (lf 1098959680724369428) (lf 84628054144109948558278664)) (node (lf 66524279136281) (lf 1116978477548437532) (lf 8560181070686570725444) (lf 66524279136281)) (node (lf 1794139) (lf 122604674023432) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 127556167467100) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 927841589735833654) (lf 115454224498724) (lf 1319055)) (node (lf 139100905971869) (lf 981897974504865832) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892515) (lf 1098959680724262932) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 7231889363602151653384) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 1098955282677268492) (lf 11208351879)) (node (lf 837765199679471754) (lf 1135030259721961539) (lf 93464663031850) (lf 837765199679471754)) (node (lf 120410282221707) (lf 9298167919530025418806) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 122607492759602) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 100066497421366) (lf 81369766330388) (lf 12013707411)) (node (lf 64325524299813) (lf 9298122867041077215256) (lf 909828285704781880) (lf 64325524299813)) (node (lf 1728595) (lf 9150666037728258162766) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 122608834805830) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828750302635262088) (lf 117660831105064) (lf 891806189405683748) (lf 828750302635262088)) (node (lf 101717040857240) (lf 9150548916650155622428) (lf 108857557385286) (lf 101717040857240)) (node (lf 53332555817037) (lf 860285394758287372) (lf 53332555817037) (lf 53332555817037)) (node (lf 974943) (lf 5460866824533992112136) (lf 974943) (lf 974943))) (node (node (lf 6509830173) (lf 963877535123947578) (lf 134148204101668) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 1135039055815114792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 111063492804644) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 7305739390291907379208) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 891787498379329544) (lf 155659)) (node (lf 6778331173) (lf 136350381572160) (lf 8560136018197622521894) (lf 6778331173)) (node (lf 47834057990151) (lf 927840484519837748) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 1004406082137194534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3440993) (lf 7453313345080875483148) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 963853888912687128) (lf 846774592386596914) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 981897974504865856) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 882810542942093372) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 828743700665794580) (lf 99516339658901)) (node (lf 1499191) (lf 1134992876326158364) (lf 8560172059089269456956) (lf 1499191)) (node (lf 134154513055892) (lf 9298276029010826690656) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315186360) (lf 12818546768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 1008913530592428078) (lf 101160438923300) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 1080962874132037672) (lf 1098993765584617552) (lf 9224227824150620029098)) (node (lf 1843423) (lf 105012756578316) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 666607517010395144) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 1044909887320686600) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 963883583041880142) (lf 1044926379995136038) (lf 127005875364007)) (node (lf 7047159879) (lf 9150512901047276126260) (lf 7047159879) (lf 7047159879)) (node (lf 1925227) (lf 891817740988891178) (lf 1925227) (lf 1925227))) (node (node (lf 13758603405) (lf 3482023) (lf 8560172032700990390284) (lf 13758603405)) (node (lf 100617462112403) (lf 7527091320773662916632) (lf 97862709608498) (lf 100617462112403)) (node (lf 13758972044) (lf 9298086866831360507980) (lf 13758972044) (lf 13758972044)) (node (lf 16980549875) (lf 1099000917242314812) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 81369766690836) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 837755296893321244) (lf 945859281747066940) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 882810539452432392) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413179532) (lf 1008905283517022260) (lf 107759387836452) (lf 846764701413179532)) (node (lf 35738221977629) (lf 119852807749672) (lf 134148203970648) (lf 35738221977629)) (node (lf 942181) (lf 81370236452884) (lf 942181) (lf 942181)) (node (lf 1157563659344281824) (lf 6272640657369000624136) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 747674506507878412) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 1135024762163740739) (lf 846770194608521258) (lf 10920724715757726105608)) (node (lf 1663051) (lf 1080963973643763766) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 882810542271004722) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171593) (lf 3219847) (lf 1044912086343942156) (lf 1171593)) (node (lf 33538661834773) (lf 8043699234030272217112) (lf 846777892263657528) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 107764958199876) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107194376) (lf 107214061027368) (lf 846767993437601828) (lf 84628054252200188107194376)) (node (lf 31339638497305) (lf 8043699236229295472668) (lf 909834884116725828) (lf 31339638497305)) (node (lf 104575551798932480008470554) (lf 105012488142856) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975676) (lf 14966161500) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269903) (lf 981884785264377910) (lf 7248412708) (lf 1269903)) (node (lf 138551150198940) (lf 981902372551442472) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 105014769303588) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 765686709618032648) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 8560036924712169029644) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 1135039060579942512) (lf 945849386142416938) (lf 8633913991695749628042)) (node (lf 129206509461643) (lf 1080966172667019322) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695761) (lf 882810542673657912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 734172511369134104) (lf 6272640663966070390804) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 8855446045267516456984) (lf 1044936275599687736) (lf 93091568007182266614972436)) (node (lf 12470512453668770955282) (lf 9150566962934502342742) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 1098987168514957382) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 131952334995496) (lf 1044928579017981988) (lf 6107389979)) (node (lf 136351858475160) (lf 9150566931048665137180) (lf 1098987168514834502) (lf 136351858475160)) (node (lf 51133398229021) (lf 860290892316508172) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591))) (node (node (lf 10805813401) (lf 1080966176089964602) (lf 765703201487142950) (lf 10805813401)) (node (lf 581699) (lf 8264952088618760306734) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 14965932068) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 8560117987306438590472) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 891787500258377736) (lf 1204357)) (node (lf 1368103) (lf 927853684363739212) (lf 891803991053746214) (lf 1368103)) (node (lf 1035945575865442498) (lf 1080962874132135988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 1004418176765280294) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624369291) (lf 3539297) (lf 8560117989505461846028) (lf 13624369291)) (node (lf 11745419407) (lf 1116976278524985368) (lf 882803388868755506) (lf 11745419407)) (node (lf 44535388872717) (lf 1008923970718318656) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 105015977574460) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312389) (lf 1008913529116033048) (lf 828743702544842772) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 6862999529118679597084) (lf 8560181066288524214332) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 12818571352) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615723) (lf 127550328922192) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 819754099167117364) (lf 101162317971492) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 918834384642424872) (lf 134148203937872) (lf 1548349)) (node (lf 1843297) (lf 1099000914021089292) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 747672307484622856) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 74774039199752) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 801734199408476202) (lf 1035927981061849222)) (node (lf 7047094341) (lf 9298122882434240004148) (lf 7047094341) (lf 7047094341)) (node (lf 16040943819) (lf 93464864358442) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3277173) (lf 8560181039900245147660) (lf 5301985295)) (node (lf 133603213631667) (lf 9297978751853001097240) (lf 1044932977064902706) (lf 133603213631667)) (node (lf 44535523139655) (lf 9150548943038434689100) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028021) (lf 1004413780731969604) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7896026202252887867526) (lf 927848736091652124) (lf 81370035191828) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 8855274910680699322396) (lf 1098981670956761148) (lf 31339772813353)) (node (lf 53332287348761) (lf 1004411577682149384) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 127550328922200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 516129) (lf 1116991674574110772) (lf 945864778902454308) (lf 516129)) (node (lf 68723839311901) (lf 138546787123240) (lf 127550597431388) (lf 68723839311901)) (node (lf 1892581) (lf 81370236518420) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 747672310303211528) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 846753699786424332) (lf 1543577607)) (node (lf 1400875) (lf 1117012565295038554) (lf 882798991359115306) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 8855355989767643299894) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 97862910869554) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319049) (lf 3539325) (lf 1098955282677858316) (lf 1319049)) (node (lf 64324987412501) (lf 9298077831044803428376) (lf 882806687940509752) (lf 64324987412501)) (node (lf 6510223439) (lf 9298122896727891165262) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 1098986069003329604) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 107214597963816) (lf 91265639432228) (lf 88520954912905)) (node (lf 66524816023593) (lf 9298077833243826683932) (lf 1098986069003206724) (lf 66524816023593)) (node (lf 138003407855819) (lf 860268902083624972) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 127550597431391) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 1116992774085738550) (lf 127550328864804) (lf 1564823)) (node (lf 516155) (lf 1008926169741606952) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 122607894986788) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 7305712368694143107080) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 7231889365801174908940) (lf 2751668233)) (node (lf 4093992973) (lf 7526974227183351070744) (lf 93465736871978) (lf 4093992973)) (node (lf 8634004080183119200394) (lf 8855355991966666555450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323209296) (lf 105015709139000) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 810737553325326360) (lf 8560054943508725055508) (lf 1220629)) (node (lf 103915996995733) (lf 9298275989428408090648) (lf 101161244491832) (lf 103915996995733)) (node (lf 16309248211) (lf 9298167937122211463254) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955257345633878072) (lf 1004418179181199434) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698127515) (lf 138549404860456) (lf 846774590507466788) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 1098987168514900038) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 909832137485139980) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 7453115184498247565320) (lf 2056439) (lf 2056439))) (node (node (lf 15100813465) (lf 112161125400640) (lf 765703203366191142) (lf 15100813465)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 6376063012) (lf 7047274567) (lf 7047274567)) (node (lf 3375401) (lf 7305757404690416893960) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 945830694042075144) (lf 1204359)) (node (lf 30239321546759) (lf 1008918473160097827) (lf 91265639776294) (lf 30239321546759)) (node (lf 8486466157489704943750) (lf 7896125296833490157620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 105014501408806) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946263557) (lf 3309923) (lf 846753701665669132) (lf 1946263557)) (node (lf 1974447) (lf 7527082313574408159256) (lf 8560181060790966075442) (lf 1974447)) (node (lf 59929625468997) (lf 1080987063388209216) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936103172250681444) (lf 105015977639996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691192343) (lf 1134996726496591896) (lf 846758099980615700) (lf 3691192343)) (node (lf 101717107859607) (lf 8043591149838238384156) (lf 909830484728037436) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 860268901815189512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599027) (lf 134153237332048) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638229) (lf 98966985769012) (lf 103360267517988) (lf 103914654638229)) (node (lf 68723839311931) (lf 1135007169977434152) (lf 127550597431376) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 860280997248581652) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 882780298319003656) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 666609713080860684) (lf 4630618117)) (node (lf 57727112241189) (lf 1135020366734786638) (lf 7305739408983605051434) (lf 57727112241189)) (node (lf 7046995977) (lf 9150593965840568942644) (lf 7046995977) (lf 7046995977)) (node (lf 15772246187) (lf 1044957720505810986) (lf 15772246187) (lf 15772246187))) (node (node (lf 1695887) (lf 3375481) (lf 909804097791148044) (lf 1695887)) (node (lf 8929061900174174208146) (lf 963853888912883736) (lf 1098976173398786098) (lf 8929061900174174208146)) (node (lf 100949364644900102929465358) (lf 9150566957436944203852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 945863686705791044) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945329673) (lf 1008895937198424092) (lf 1044916484390486036) (lf 48929945329673)) (node (lf 35737953558553) (lf 927827290380304412) (lf 9003056046445689634876) (lf 35737953558553)) (node (lf 8120967257) (lf 122604673957896) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658419772) (lf 14966161496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 837769597188259894) (lf 108858899480612) (lf 778263)) (node (lf 8389107741) (lf 1008918473160097832) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1044957719029415956) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 747672312182259720) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 76971719819276) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 1080987068958376032) (lf 891806190613872682) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 8265123229802647207990) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 122607492595762) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3441023) (lf 828743699055018004) (lf 5570207763)) (node (lf 31339638464533) (lf 9150512885654113337368) (lf 891813886658396216) (lf 31339638464533)) (node (lf 7583965261) (lf 9298140911126400680014) (lf 7583965261) (lf 7583965261)) (node (lf 16577650871) (lf 122608834707526) (lf 16577650871) (lf 16577650871))) (node (node (lf 720660063086346376) (lf 112161125400616) (lf 801734195516096548) (lf 720660063086346376)) (node (lf 101717107974297) (lf 9150512887853136592924) (lf 107759388000324) (lf 101717107974297)) (node (lf 999919527894007962) (lf 860278797688422412) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007735) (lf 1099005867393450088) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 107214866481210) (lf 7248511012) (lf 8191210140627507527822)) (node (lf 1564855) (lf 1080987063388209192) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 107758515421220) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 801715507710803976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 83572078723204) (lf 3178845) (lf 765688908641288204) (lf 83572078723204)) (node (lf 7315365925) (lf 9150287705672744402968) (lf 6936804531906789441586) (lf 7315365925)) (node (lf 44535388921925) (lf 9298140900131284402234) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663541480) (lf 101161445818424) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182836929063844724740) (lf 837759151089598488) (lf 6936777493816350752788) (lf 10182836929063844724740)) (node (lf 134702859493557) (lf 85766202261532) (lf 1044936275599786040) (lf 134702859493557)) (node (lf 16443400389) (lf 8855446081551400173658) (lf 16443400389) (lf 16443400389)) (node (lf 141303956283625) (lf 111057922941002) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 97862709297188) (lf 14698111115)) (node (lf 138001394393267) (lf 918829986595848232) (lf 111056580640842) (lf 138001394393267)) (node (lf 12839492374438441861148) (lf 122604942393356) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 630578720796672008) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 117658683621440) (lf 7231952430489609371686) (lf 319523)) (node (lf 11953940561512599404548) (lf 819754092523339828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 127558314950692) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 8560136001704948105224) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 882780299661443080) (lf 155653)) (node (lf 1466531) (lf 123158389325888) (lf 828753598149492774) (lf 1466531)) (node (lf 1630279) (lf 9150422829054728552500) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 860280998456541222) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3318163) (lf 6936804511016068513804) (lf 9597722763)) (node (lf 1351139265865875468) (lf 83567179005976) (lf 828760195219259442) (lf 1351139265865875468)) (node (lf 59928551710789) (lf 1080976068271767616) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 105015709368376) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 918841536568459288) (lf 801722104780570644) (lf 10537312403)) (node (lf 1098979476296319124) (lf 1008892084880736284) (lf 7305793462074738245692) (lf 1098979476296319124)) (node (lf 14094467220) (lf 9298276025712291807322) (lf 14094467220) (lf 14094467220)) (node (lf 9445854497302812360888) (lf 122609640030288) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 927848737299611694) (lf 882806686598234148) (lf 51129505521685)) (node (lf 138001260109995) (lf 918833285130780712) (lf 111057922883658) (lf 138001260109995)) (node (lf 778331) (lf 122604942458892) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 6272559592575707807752) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1098953083654373384) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1117004868713644108) (lf 1044926379995103270) (lf 88859811120682653817520134)) (node (lf 5973352519) (lf 9298077846437966217268) (lf 5973352519) (lf 5973352519)) (node (lf 136355080093924) (lf 860290894329774122) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112710479093899) (lf 3375473) (lf 882782498147827724) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 9150395792063801491480) (lf 1044932977064804402) (lf 92487031301390908245950482)) (node (lf 13758972100) (lf 8043708269816829296716) (lf 13758972100) (lf 13758972100)) (node (lf 139104933028083) (lf 1044957721713770556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 878300893853155356) (lf 882786896731209748) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 819740898383806492) (lf 1044938474622943292) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1004400582565707784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 1044950569250971730) (lf 16846315707) (lf 16846315707))) (node (node (lf 846764701413228692) (lf 963877534721294388) (lf 107757508788260) (lf 846764701413228692)) (node (lf 8389107771) (lf 1135009369000722472) (lf 1044950569519480914) (lf 8389107771)) (node (lf 140752589668512) (lf 1004411578487455764) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018097) (lf 1044909887320260616) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 8559955859918876213260) (lf 10000343173)) (node (lf 57728185999397) (lf 1080981571400237142) (lf 7231970447087142141994) (lf 57728185999397)) (node (lf 12101532535098593296452) (lf 918834384642506806) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 8389533805) (lf 860288695843356722) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3506553) (lf 1098955282677628940) (lf 13892968591)) (node (lf 31339638579221) (lf 1134990677303099416) (lf 846777890921480248) (lf 31339638579221)) (node (lf 999912930287337614) (lf 9150666036628746534988) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 122608700588100) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 1134996726765027356) (lf 765703198936973348) (lf 84628054252200188107210772)) (node (lf 35737953542185) (lf 1134992876326354972) (lf 891820485607211076) (lf 35737953542185)) (node (lf 51133398278219) (lf 122604674056200) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 127550328922204) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 927848737836482614) (lf 5906235428) (lf 1564833)) (node (lf 103916332548252) (lf 1008919572671741992) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 7305676339897124077576) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 6272640659568023879692) (lf 13355835527)) (node (lf 1053944579064422562) (lf 1135030264486920288) (lf 1044928579018293290) (lf 1053944579064422562)) (node (lf 129206375243915) (lf 918836583665762362) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040714415) (lf 1098983324385181746) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 102265520676922) (lf 1044916484390027284) (lf 14161191059)) (node (lf 64325524299797) (lf 8265123213309972791320) (lf 909828287046959160) (lf 64325524299797)) (node (lf 12470512453668972421186) (lf 9298239990318203011150) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 1044943972181205062) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 119857706909736) (lf 93463857414180) (lf 1269787)) (node (lf 136351858475188) (lf 9298122869240100470812) (lf 108857825820742) (lf 136351858475188)) (node (lf 68725987057755) (lf 1004400582834143244) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 630578717038575624) (lf 909407) (lf 909407))) (node (node (lf 4362346521) (lf 981886984287633466) (lf 6567806593440074252326) (lf 4362346521)) (node (lf 11806492703664705601568) (lf 1135043453861691432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 122609103093796) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 828737103596027912) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 891787498916200456) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 136352529055808) (lf 846767996659007526) (lf 3557072901)) (node (lf 127008023109831) (lf 963869282075672628) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1004410480183771174) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3473761) (lf 828739302619283468) (lf 11476787339)) (node (lf 11745452199) (lf 981868287690604568) (lf 846774592655032370) (lf 11745452199)) (node (lf 59928551710733) (lf 1008919572671742016) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 882808887433527356) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537345173) (lf 981874339165716504) (lf 828743701202665492) (lf 10537345173)) (node (lf 31339772796967) (lf 6641611578635998052380) (lf 891816085681651772) (lf 31339772796967)) (node (lf 16376168596) (lf 9298276037806919712880) (lf 16376168596) (lf 16376168596)) (node (lf 1153058410180968632) (lf 6376095824) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51131384569869) (lf 1080959579020197934) (lf 101160975794212) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1116991671687872552) (lf 6174736464) (lf 9224227824150620029082)) (node (lf 1827035) (lf 122604942622732) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8559955857719852957704) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3350935) (lf 74774039166984) (lf 1089541)) (node (lf 819750800901554310) (lf 981897979403911246) (lf 1044926380263669798) (lf 819750800901554310)) (node (lf 5973270537) (lf 9298086853637220974644) (lf 5973270537) (lf 5973270537)) (node (lf 7315742795) (lf 1004411579963850794) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093893) (lf 3506545) (lf 882782500026875916) (lf 112710479093893)) (node (lf 133602945179827) (lf 8043600154838469885976) (lf 1044932977064869938) (lf 133602945179827)) (node (lf 112713499443340) (lf 8043744298613848326220) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662517) (lf 891820484734795844) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282159239) (lf 89620667170844) (lf 81370035126292) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 7527109337371195686940) (lf 103360267747388) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 882780300131205128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 12818546776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270363) (lf 1008913530995081268) (lf 1098986069003108388) (lf 270363)) (node (lf 68723839311925) (lf 123151745286184) (lf 127550597431384) (lf 68723839311925)) (node (lf 942183) (lf 122605479264276) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 6789149491433807593480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 765688905285795852) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 1135024766928781398) (lf 8560136020396645777450) (lf 10920940896786378440740)) (node (lf 50033081294923) (lf 1116992771199598646) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 1004410480989077554) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805682313) (lf 3391869) (lf 76973062422540) (lf 10805682313)) (node (lf 64325524299827) (lf 8265060162915189489688) (lf 9002857885863061717048) (lf 64325524299827)) (node (lf 5436465229) (lf 8265105228598277226574) (lf 5436465229) (lf 5436465229)) (node (lf 16712130791) (lf 107759388057668) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 98966985670696) (lf 891803990382395428) (lf 84122774184073)) (node (lf 66524279119913) (lf 8265060165114212745244) (lf 107758045757508) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946108) (lf 134148203995228) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1564827) (lf 1008906383028650038) (lf 134148203872292) (lf 1564827)) (node (lf 138551150149788) (lf 1008923970718318632) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990819) (lf 122606955348004) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8560054936911655288840) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 747674511205515276) (lf 7305658333200028598407)) (node (lf 4093992997) (lf 1135043456478969976) (lf 1044928579018358826) (lf 4093992997)) (node (lf 129207314768011) (lf 1116994970222854202) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242088) (lf 1004410481391730744) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 747678909252026388) (lf 14161240211)) (node (lf 103916265447603) (lf 9150593950447406153752) (lf 101162318168120) (lf 103916265447603)) (node (lf 14698602707) (lf 9298140915524447191126) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950812216) (lf 1099000917913403462) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361555) (lf 131954482479144) (lf 93465736462372) (lf 10537361555)) (node (lf 136351858458776) (lf 9298140883638609985564) (lf 108857825886278) (lf 136351858458776)) (node (lf 68725718605853) (lf 882810539720867852) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 6936606350433440595976) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 1116994973108994106) (lf 765703202024013862) (lf 1319069)) (node (lf 614467) (lf 9150395804158429397038) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 115461539381284) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 828737105475076104) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 9002902895471056437256) (lf 1335429)) (node (lf 30239724216359) (lf 927853686511222860) (lf 891803991590617126) (lf 30239724216359)) (node (lf 963883583311200390) (lf 1116991671687970868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 122606687289382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3162467) (lf 828739304498331660) (lf 13624500363)) (node (lf 16040452263) (lf 1134990677302902808) (lf 882803389405626418) (lf 16040452263)) (node (lf 59929625501773) (lf 1008926169741606976) (lf 59929625501773) (lf 59929625501773)) (node (lf 16309182643) (lf 103360469008444) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147990677) (lf 1080971123154092056) (lf 9002839851673342902292) (lf 12147990677)) (node (lf 101717107957927) (lf 810733699129049116) (lf 891816087560699964) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 127556167467103) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389615707) (lf 127558314950736) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 878301994975412276) (lf 1098979471933243428) (lf 86322065875085)) (node (lf 35738222026805) (lf 1008906378532012072) (lf 127550328897616) (lf 35738222026805)) (node (lf 53332555800657) (lf 105013292859412) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 765686706262540296) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1044909887589253128) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1080977171206242382) (lf 9002812842170206535722) (lf 8486322024707295297670)) (node (lf 5436383241) (lf 8265123228703135580212) (lf 5436383241) (lf 5436383241)) (node (lf 16040943787) (lf 1004418177033715754) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171595) (lf 3309941) (lf 891789699281633292) (lf 1171595)) (node (lf 6863008549520194945170) (lf 7527109335172172431384) (lf 97863783383090) (lf 6863008549520194945170)) (node (lf 61028197556295) (lf 9298122895628379537484) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 107764957970500) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 963877533110681628) (lf 1044916484390453268) (lf 1253401)) (node (lf 31339772813337) (lf 9150422815860589019164) (lf 1044938474623041596) (lf 31339772813337)) (node (lf 8120901719) (lf 1004413776705437704) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 127558314950744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 1116991671687995444) (lf 108857557303332) (lf 778273)) (node (lf 4094074909) (lf 927853678659469352) (lf 134148204101724) (lf 4094074909)) (node (lf 1925349) (lf 122605479329812) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 747672310840082440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 882782497342259212) (lf 2617319431)) (node (lf 3959808043) (lf 1117012567442522202) (lf 8560172049193664806954) (lf 3959808043)) (node (lf 99739700883462732043010058) (lf 9150503894947532996662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 122607492530226) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970460827784) (lf 3359103) (lf 747678904554389524) (lf 87970460827784)) (node (lf 33538930286629) (lf 8043708241229526974488) (lf 882806688208945208) (lf 33538930286629)) (node (lf 7583965263) (lf 8265123242996786741326) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 1099000917779185732) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349909) (lf 102265520603176) (lf 1044926379994693668) (lf 101715631349909)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 945863679793578052) (lf 66524816023577)) (node (lf 120410684874907) (lf 1004384090159480844) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 127558314983528) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 7248478244) (lf 1826967)) (node (lf 516151) (lf 1080983764853276712) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 105015977410596) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 801715505831755784) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061028098481635332) (lf 3539287) (lf 7305676342096147333132) (lf 9740061028098481635332)) (node (lf 7315365931) (lf 7895909108658213191704) (lf 1098971775352143914) (lf 7315365931)) (node (lf 8634058123378647646346) (lf 9298077849736501100602) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132188991568) (lf 122607895183416) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 765693307761541140) (lf 29139004497941)) (node (lf 134702859460787) (lf 810733698323644444) (lf 1044936275599753272) (lf 134702859460787)) (node (lf 14698569875) (lf 9150666042126304673878) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 111057050468426) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 138551552344104) (lf 891810587452260388) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9150666010240467468316) (lf 108858899660870) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 1004413776973873164) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 630578719991365640) (lf 2056431) (lf 2056431))) (node (node (lf 1843361) (lf 112163272884288) (lf 9002776811174164250662) (lf 1843361)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 14965997604) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 846751502105542664) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 74772696924168) (lf 1335431)) (node (lf 56628540153895) (lf 1008918477656555596) (lf 1044926379995037734) (lf 56628540153895)) (node (lf 5436399685) (lf 8043699249423435006004) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803301) (lf 122606687453222) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167620109) (lf 3342691) (lf 846753701934104588) (lf 5167620109)) (node (lf 1966254) (lf 7896017195049270280216) (lf 9002902918560800620594) (lf 1966254)) (node (lf 51132458639373) (lf 1117015860944044096) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936103172250681396) (lf 103360469073980) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838675991) (lf 1135014318682636312) (lf 8560136008302017871892) (lf 5838675991)) (node (lf 135802102669479) (lf 8264952078723155656732) (lf 909830484996472892) (lf 135802102669479)) (node (lf 135804116164807) (lf 1004384089891045384) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 134148203995216) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638221) (lf 107214463828020) (lf 1044938474622779428) (lf 103914654638221)) (node (lf 4094124085) (lf 102258876825640) (lf 1099005860212703312) (lf 4094124085)) (node (lf 106390194929471084095471648) (lf 860285395295158292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 891787497707962376) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 6567707499954620760076) (lf 2483200005)) (node (lf 31338833174537) (lf 1135020368882270286) (lf 828755795293700138) (lf 31338833174537)) (node (lf 7047159889) (lf 9298167918430513791028) (lf 7047159889) (lf 7047159889)) (node (lf 1126030764498567338) (lf 105014769844266) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222795) (lf 3408249) (lf 76971720179724) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 981868287690801176) (lf 7231970454783723536440) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 9298140910026889052236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549813) (lf 1004418178778546244) (lf 16980549813) (lf 16980549813))) (node (node (lf 48932092846101) (lf 1008913529384468508) (lf 81371108966420) (lf 48932092846101)) (node (lf 66524816023607) (lf 981870486714056732) (lf 1098981670956924988) (lf 66524816023607)) (node (lf 6510288921) (lf 945860934235734024) (lf 6510288921) (lf 6510288921)) (node (lf 114852675792889672658288700) (lf 134153237332056) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 878304194132918326) (lf 1098987168514752548) (lf 86441664369572614215221262)) (node (lf 103916399665309) (lf 1080976068271767592) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 105013293449236) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 6567806576947399835656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 76971988254732) (lf 10134560903)) (node (lf 102816082649227) (lf 1117015863829921888) (lf 8560181056392919564330) (lf 102816082649227)) (node (lf 129206509478091) (lf 9150566945342316298294) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 105015306584114) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3506559) (lf 846758097832935444) (lf 5570453523)) (node (lf 64325255864357) (lf 8043744270026546003992) (lf 891813887195267128) (lf 64325255864357)) (node (lf 62128917192781) (lf 8855446074954330406990) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150697582724241866934) (lf 1004418178912763974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828750302635278484) (lf 113260637044776) (lf 828755793682972708) (lf 828750302635278484)) (node (lf 136901614297269) (lf 9298086840443081441308) (lf 107759388033092) (lf 136901614297269)) (node (lf 1126021967331868826) (lf 1004393985764278284) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007727) (lf 134153237332076) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 918836589504331834) (lf 134148203970596) (lf 1318945)) (node (lf 1564847) (lf 1117015860944044072) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 122608700391460) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 9002812823478508863496) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1138699) (lf 3195229) (lf 8560054939110678544396) (lf 1138699)) (node (lf 7315169293) (lf 9297861658262689251352) (lf 828760193340211250) (lf 7315169293)) (node (lf 51132727140427) (lf 9298167921729048674362) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990771) (lf 122607895248952) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931262867980292) (lf 878304192119652376) (lf 7305712375291212873748) (lf 10182836931262867980292)) (node (lf 134702591025301) (lf 918820090991149084) (lf 101162318266424) (lf 134702591025301)) (node (lf 14161584277) (lf 9150593986731289870426) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283577) (lf 122609103372362) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 95668450885678) (lf 1044932977064558628) (lf 14698373275)) (node (lf 103916399583387) (lf 1008901980485435432) (lf 111056849076298) (lf 103916399583387)) (node (lf 105181121531399715726917660) (lf 945860934504169484) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023647) (lf 8559919828922833928200) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 117660831105088) (lf 828753596270444582) (lf 352291)) (node (lf 15369609413) (lf 7896026217641687826484) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 12818677796) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 846751503984590856) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3506479) (lf 8560172030501967134728) (lf 548869)) (node (lf 3557105701) (lf 131952334995520) (lf 846767994779959334) (lf 3557105701)) (node (lf 5839118407) (lf 9297996781644673400884) (lf 5839118407) (lf 5839118407)) (node (lf 16577781927) (lf 1004400584578973734) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3375457) (lf 7231952416195958210572) (lf 10403029131)) (node (lf 1433647) (lf 918817891967893528) (lf 9002839868166017318962) (lf 1433647)) (node (lf 42336231399437) (lf 1117004865827602496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 101162318291000) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147925139) (lf 927848735823216664) (lf 9002812830075578630164) (lf 12147925139)) (node (lf 1098981675319574676) (lf 1080949679992406044) (lf 882808886426894396) (lf 1098981675319574676)) (node (lf 16376283284) (lf 9150666047623862812768) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315284664) (lf 6376063056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 981880387217866798) (lf 891813885987192868) (lf 33537050976269)) (node (lf 138001260109979) (lf 981883680853491752) (lf 111057922916426) (lf 138001260109979)) (node (lf 778327) (lf 1044940126306500620) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 6789068426640514777096) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3440955) (lf 945830695786921992) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1135019267223158860) (lf 91266713583654) (lf 88859811120685952352403462)) (node (lf 7047094343) (lf 8265069185507607035956) (lf 7047094343) (lf 7047094343)) (node (lf 136355549880550) (lf 882810541734133802) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10537246853) (lf 3408241) (lf 882782498684698636) (lf 10537246853)) (node (lf 92487031319405306755432466) (lf 9297969744653746339864) (lf 1098976173398556722) (lf 92487031319405306755432466)) (node (lf 112713499443340) (lf 8265069198701746569292) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114419) (lf 105015977803836) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429659287) (lf 819744752848519196) (lf 9002893894868871446548) (lf 14429659287)) (node (lf 9076653869361651925158) (lf 7527091322972686172188) (lf 103361341423676) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 860288693024784392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 1044957723190165586) (lf 16846250203) (lf 16846250203))) (node (node (lf 846764701413228684) (lf 981883685752750132) (lf 107758045659172) (lf 846764701413228684)) (node (lf 68723570860061) (lf 112155286831144) (lf 127550328897624) (lf 68723570860061)) (node (lf 140752589668512) (lf 1004413777510744084) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018081) (lf 74774038741000) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 666609717912698892) (lf 13221568645)) (node (lf 57727112224777) (lf 1117010366271782998) (lf 846770193803214890) (lf 57727112224777)) (node (lf 12101532535098593296392) (lf 963870381587300406) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7584194637) (lf 1004403883919212594) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722761) (lf 3539321) (lf 945832893468000268) (lf 9597722761)) (node (lf 64325255864371) (lf 7600977376260437671960) (lf 846777891189915704) (lf 64325255864371)) (node (lf 1071978770998050958) (lf 9298239989218691383372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 1044942872669577284) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 1135014318951071772) (lf 801731996492808228) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 7600977378459460927516) (lf 909834882774548548) (lf 35737953542169)) (node (lf 67626206978131) (lf 1044909887320743944) (lf 67626206978131) (lf 67626206978131)) (node (lf 140754468946164) (lf 127558314950748) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1826977) (lf 963870386754863158) (lf 6174670884) (lf 1826977)) (node (lf 138551150198964) (lf 1080977167783411752) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925315) (lf 105014500835364) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 765686708812726280) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 6789149493632830849036) (lf 11208417415)) (node (lf 1053937981793255562) (lf 1117024662070427760) (lf 93465736773674) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 927843783054721082) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1099000916571226162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 10939293760) (lf 81371108507668) (lf 12013723795)) (node (lf 64324987297813) (lf 9150566928849641881624) (lf 101160975990840) (lf 64324987297813)) (node (lf 12470404365078690807826) (lf 8265123247394833252438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66527500640313) (lf 1044957722384859206) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 123156241842216) (lf 93464394285092) (lf 3959660571)) (node (lf 1116994424628740248) (lf 8265123215508996046876) (lf 1044943972181082182) (lf 1116994424628740248)) (node (lf 53332555816989) (lf 860288693293219852) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 6124949611188743929864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830169) (lf 1008908582051905594) (lf 6789167522324991524902) (lf 6509830169)) (node (lf 11806492703664705568800) (lf 810743594733699118) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 12818448420) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 828737104132898824) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 891787499184635912) (lf 1106053)) (node (lf 6778429477) (lf 138549404860480) (lf 882796791798988838) (lf 6778429477)) (node (lf 118211393151111) (lf 981883680853590068) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454243881) (lf 1004411579695415334) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624270987) (lf 3490145) (lf 828739303156154380) (lf 13624270987)) (node (lf 11745452175) (lf 1008889885857480728) (lf 8560136024794692288562) (lf 11745452175)) (node (lf 51132727140421) (lf 1080977167783411776) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880243) (lf 1004411581171810364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 981891931351760920) (lf 828743701471100948) (lf 10268876933)) (node (lf 65424633258023) (lf 7527055294175667142684) (lf 891816086218522684) (lf 65424633258023)) (node (lf 1761367) (lf 107764958093380) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 14966030416) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 1116988376039227438) (lf 101161244229668) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 1135006070465789992) (lf 127550328864848) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1098983321835044876) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 666607518889443336) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1098953083654438920) (lf 872488965)) (node (lf 1035927981531652258) (lf 981897981551394894) (lf 1098969576329019430) (lf 1035927981531652258)) (node (lf 7047012361) (lf 8265105214304626065460) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 1004413778987139114) (lf 7315742763) (lf 7315742763))) (node (node (lf 918820095354028164) (lf 3539313) (lf 891789697402585100) (lf 918820095354028164)) (node (lf 133603213615283) (lf 8264961083723387158552) (lf 97863783350322) (lf 133603213615283)) (node (lf 13758922892) (lf 8265105227498765598796) (lf 13758922892) (lf 13758922892)) (node (lf 139104933028069) (lf 1004411581708681284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 107212853215260) (lf 1044916484390387732) (lf 14429642887)) (node (lf 1515577) (lf 7600896313666168111132) (lf 1044938474623008828) (lf 1515577)) (node (lf 6510288983) (lf 1004410478170505224) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 6376095832) (lf 2072701) (lf 2072701))) (node (node (lf 270359) (lf 1080971125033140276) (lf 909835981346619428) (lf 270359)) (node (lf 4362575901) (lf 131948912050216) (lf 1099005860212703320) (lf 4362575901)) (node (lf 942187) (lf 1004418175557320724) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 6936723444023752441864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3244363) (lf 801717702841630732) (lf 1105927)) (node (lf 10920940896786378440712) (lf 1008926174237950042) (lf 846770195682263082) (lf 10920940896786378440712)) (node (lf 58829979639883) (lf 1135007169977516086) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1004411580500721714) (lf 1957999) (lf 1957999))) (node (node (lf 1155209) (lf 3416479) (lf 76973062455308) (lf 1155209)) (node (lf 29140480991253) (lf 8855355973274968883224) (lf 7305793459875714990136) (lf 29140480991253)) (node (lf 53331750412365) (lf 8855401038958056620110) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 122608700719172) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 107214463729704) (lf 91264834125860) (lf 101715094462613)) (node (lf 66524279119897) (lf 8855355975473992138780) (lf 1044942872669454404) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 1098953083654496264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128700) (lf 134155384815708) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1826971) (lf 1008913531129298998) (lf 115454627168292) (lf 1826971)) (node (lf 1564735) (lf 1080981565829988392) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 105015306240036) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 765686710691774472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3359063) (lf 6789167508031340363788) (lf 1122313)) (node (lf 2885984269) (lf 702645107438092312) (lf 93465736839210) (lf 2885984269)) (node (lf 8634058124478226456770) (lf 1135009369000771642) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577312605488510992464) (lf 1004411580903374904) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161436819) (lf 107212584583192) (lf 6567806583544469602324) (lf 14161436819)) (node (lf 101716973740181) (lf 9298167903037351002136) (lf 1098979471933440056) (lf 101716973740181)) (node (lf 16309215443) (lf 8855446079352376918102) (lf 16309215443) (lf 16309215443)) (node (lf 113643491687329514818043960) (lf 111057050402890) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361547) (lf 136350381572136) (lf 1098971775351734308) (lf 10537361547)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1044943972181147718) (lf 1531963)) (node (lf 68725987057741) (lf 882782499154460684) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 7231754255613330292744) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 1135009371618508858) (lf 765703202292449318) (lf 15100813469)) (node (lf 680003) (lf 9297969756748374245422) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 122609640030244) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211559) (lf 9002839845076273135624) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 909801896888844296) (lf 1597573)) (node (lf 25841275035655) (lf 963882481382768716) (lf 909818390100131878) (lf 25841275035655)) (node (lf 1035941177349128326) (lf 1135006070465888308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161833) (lf 122606687322150) (lf 7584161833) (lf 7584161833))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 9002839847275296391180) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 6715425574329711493144) (lf 891810588123512882) (lf 131403384971407)) (node (lf 51132727140365) (lf 1117012562409111616) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007157) (lf 122608163618876) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 1116982327987077144) (lf 846758099175309332) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 7527082315773431414812) (lf 9002902924058358759484) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 12818677855) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 7248535632) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 837768497676632116) (lf 103359462211620) (lf 103914386186389)) (node (lf 4362575931) (lf 1080963973643681832) (lf 7248511056) (lf 4362575931)) (node (lf 70925010313297) (lf 122605478903828) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034753) (lf 828737101985251336) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 9003056017858387312648) (lf 1409392645)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 6936804527508742930474) (lf 31338833174565)) (node (lf 7047159877) (lf 9150566944242804670516) (lf 7047159877) (lf 7047159877)) (node (lf 16846250187) (lf 105014769680426) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171591) (lf 3342709) (lf 909804096448970764) (lf 1171591)) (node (lf 8929061901273753084066) (lf 9150422813661565763608) (lf 1098976173398655026) (lf 8929061901273753084066)) (node (lf 43435743043599) (lf 8265123241897275113548) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205941) (lf 107758515519556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 48929945346057) (lf 981874339434151964) (lf 81371108933652) (lf 48929945346057)) (node (lf 66524279136309) (lf 9297996768450533867548) (lf 103361341521980) (lf 66524279136309)) (node (lf 5973401625) (lf 105012487913480) (lf 5973401625) (lf 5973401625)) (node (lf 68727329235005) (lf 12818677848) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 1116999922052169780) (lf 108857825738788) (lf 221199)) (node (lf 8389107765) (lf 963882476215304232) (lf 1099005860212736104) (lf 8389107765)) (node (lf 1990885) (lf 105013293318164) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 747672311108517896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 891789696731217932) (lf 4764803079)) (node (lf 3154468875) (lf 1135026965952036954) (lf 882798992701292586) (lf 3154468875)) (node (lf 99740291179273090748661770) (lf 8265069186607118663734) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 1004418177570586674) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3383707) (lf 765693303332306964) (lf 1204243)) (node (lf 33538930286613) (lf 8265069170114444247064) (lf 8560172056890246201400) (lf 33538930286613)) (node (lf 62128917192783) (lf 8855419053356566134862) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 1004413780866187334) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 10939269160) (lf 91266713174052) (lf 101715094446217)) (node (lf 66524279021593) (lf 8265069172313467502620) (lf 107758314258500) (lf 66524279021593)) (node (lf 138003407790235) (lf 105012755988492) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 1099005865245966440) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 134148203937828) (lf 1564815)) (node (lf 516143) (lf 1117012562409111592) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 122608163455012) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 801715506368626696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10268778631) (lf 3391835) (lf 765688907835981836) (lf 10268778631)) (node (lf 7315218445) (lf 8043483061248158040088) (lf 1044928579286925354) (lf 7315218445)) (node (lf 8634058124478159274122) (lf 8265123232001670463546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 1004418177973239864) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 819744752580083736) (lf 9002776801278559600660) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 819740897712603164) (lf 101162318233656) (lf 134702322573461)) (node (lf 133605361377491) (lf 9298239994716249522262) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554745) (lf 122609103208522) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 810743601377476654) (lf 97861903990820) (lf 14698111123)) (node (lf 103916399648939) (lf 9298239962830412316700) (lf 1044943972449714246) (lf 103916399648939)) (node (lf 12839492374438441861196) (lf 105012756348940) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056415) (lf 7748263089678137262088) (lf 2056415) (lf 2056415))) (node (node (lf 1335331) (lf 113260637044800) (lf 801732000385220646) (lf 1335331)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 12818546724) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 846751502642413576) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 74772965359624) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1008918473160097859) (lf 91266713518118) (lf 88858040197222780681601030)) (node (lf 5973270597) (lf 8265060178308352278580) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465828) (lf 1099000915765919782) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 846753703007846412) (lf 9887797112474035109892)) (node (lf 1466419) (lf 8043591147639215128600) (lf 945853783786258482) (lf 1466419)) (node (lf 59928551661581) (lf 1135030259721961536) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724918087124272316468) (lf 122608163684412) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838921751) (lf 89620666974236) (lf 846758101054357524) (lf 5838921751)) (node (lf 135802102669463) (lf 8855247889082935050268) (lf 945859281344397372) (lf 135802102669463)) (node (lf 118211661586583) (lf 122604673597448) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 134155384815696) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 918841538447507508) (lf 103361341259812) (lf 103914386137229)) (node (lf 33539064504349) (lf 1008908577555300392) (lf 134148204101712) (lf 33539064504349)) (node (lf 106390194929471083827036192) (lf 1004400583371014164) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050873) (lf 74772159692808) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 6789068428839538032652) (lf 4630683653)) (node (lf 57728185999399) (lf 981902379597906006) (lf 828755795830571050) (lf 57728185999399)) (node (lf 5973352457) (lf 9150666023434607001652) (lf 5973352457) (lf 5973352457)) (node (lf 68726792478797) (lf 122606955888682) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892706443) (lf 3424633) (lf 76971988615180) (lf 13892706443)) (node (lf 1482805) (lf 1008889885857677336) (lf 7453331383668640809016) (lf 1482805)) (node (lf 131405532717255) (lf 8855446073854818779212) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443547829) (lf 107758515585092) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846089) (lf 1080953531236483100) (lf 1098959680724238356) (lf 48932092846089)) (node (lf 31339772715033) (lf 1008892084880932892) (lf 891820483728162884) (lf 31339772715033)) (node (lf 66526963769369) (lf 1004418174752014344) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 134148203995224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 100066497396790) (lf 111056043720740) (lf 1319067)) (node (lf 139100906021045) (lf 1117004865827602472) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 122605479493652) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 6789167505832317108232) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 1044912086343516172) (lf 11208302727)) (node (lf 129205167055019) (lf 1117015865977405536) (lf 891806191956049962) (lf 129205167055019)) (node (lf 113813212455051) (lf 8855446061760190873654) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 1044957721042681906) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3539327) (lf 891794094777729044) (lf 10134659219)) (node (lf 64325255864341) (lf 8265105198911463276568) (lf 8560181064089500958776) (lf 64325255864341)) (node (lf 7584096337) (lf 9150593980134220103758) (lf 7584096337) (lf 7584096337)) (node (lf 2039929) (lf 108858027212870) (lf 2039929) (lf 2039929))) (node (node (lf 828746454143238280) (lf 113262784528424) (lf 846770192460890148) (lf 828746454143238280)) (node (lf 136901614297241) (lf 8043744272225569259548) (lf 1044942872938086468) (lf 136901614297241)) (node (lf 1126021967331803290) (lf 860280996711710732) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007711) (lf 134148204101727) (lf 1007711) (lf 1007711))) (node (node (lf 2214830105) (lf 927843788759089210) (lf 127550597431332) (lf 2214830105)) (node (lf 11806208975238779568160) (lf 1135030259721961512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 108864469516324) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 6936804508817045258248) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033271307) (lf 3244381) (lf 765688909715030028) (lf 5033271307)) (node (lf 7315365901) (lf 810731499300388888) (lf 828760193877082162) (lf 7315365901)) (node (lf 59928820162635) (lf 927853678659469376) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679251) (lf 122607895281720) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836931263069331460) (lf 89620398735384) (lf 801722102901522452) (lf 10182836931263069331460)) (node (lf 134702859460757) (lf 927827290380107804) (lf 1098979471933538360) (lf 134702859460757)) (node (lf 16443400341) (lf 9298167939321234718810) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 1098989367538212938) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 107214061174830) (lf 97863783039012) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 819754091852234792) (lf 111057922818122) (lf 138001394393259)) (node (lf 12839492372788972978204) (lf 1004418175020449804) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023615) (lf 630578721870413832) (lf 2023615) (lf 2023615))) (node (node (lf 417827) (lf 119857706909760) (lf 828753596807315494) (lf 417827)) (node (lf 13758931077) (lf 8264961099116549947444) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 14966161444) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 9002857859474782650376) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 882780301003620360) (lf 155655)) (node (lf 2751766533) (lf 131954482479168) (lf 846767995585265702) (lf 2751766533)) (node (lf 56630687948871) (lf 918833285130879028) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 1004403883113906214) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3408225) (lf 7305739392490930634764) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 927825091356852248) (lf 846774591849726002) (lf 11142328850567594852366)) (node (lf 59929625469003) (lf 1135019264605519936) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 963859940656201752) (lf 6936804515414115024916) (lf 86321931657349)) (node (lf 1098981675520925844) (lf 1116978477548240924) (lf 882808886963765308) (lf 1098981675520925844)) (node (lf 134154513055892) (lf 9298240000213807661152) (lf 134154513055892) (lf 134154513055892)) (node (lf 1121531563521933496) (lf 14965997648) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 1008901984982138926) (lf 909828284765110308) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 1008905279020367912) (lf 115454627168336) (lf 7010609527555859234970)) (node (lf 778319) (lf 1044957718492545036) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 6936642379230459625480) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3473723) (lf 74772965425160) (lf 1597587)) (node (lf 100617059360903) (lf 963883580894396494) (lf 1098969576328855590) (lf 100617059360903)) (node (lf 5436399625) (lf 8855364995867386429492) (lf 5436399625) (lf 5436399625)) (node (lf 136355549880548) (lf 1004410480452206634) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 13758472325) (lf 3457393) (lf 882782498953134092) (lf 13758472325)) (node (lf 102816619602099) (lf 819738699360550936) (lf 945853784188928050) (lf 102816619602099)) (node (lf 112713499443340) (lf 8855365009061525962828) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905641320629) (lf 122608163848252) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 9002902902068126203924) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 9150404801462079504412) (lf 1098981670956695612) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1004403881100640264) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 122609640243282) (lf 16846250171) (lf 16846250171))) (node (node (lf 846763051944411276) (lf 981891933230809140) (lf 1044942872669356068) (lf 846763051944411276)) (node (lf 4362575925) (lf 117653516058664) (lf 7248511064) (lf 4362575925)) (node (lf 843877) (lf 105013293219860) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 1098953083654012936) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3490121) (lf 9002677717688710758412) (lf 10000375941)) (node (lf 57728185999369) (lf 1117010368419266646) (lf 846770194340085802) (lf 57728185999369)) (node (lf 12101532535098593280008) (lf 1008906378532094006) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8389501029) (lf 860290894866645042) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171597) (lf 3187075) (lf 76971988680716) (lf 1171597)) (node (lf 33538661834789) (lf 7896125281440327368728) (lf 8560136028093227171896) (lf 33538661834789)) (node (lf 1071978770998018190) (lf 9298276018015710412876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 1044957722250641476) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 95668450738216) (lf 828753594659684388) (lf 84628054252200188107210760)) (node (lf 66524816023605) (lf 7896125283639350624284) (lf 909834883042984004) (lf 66524816023605)) (node (lf 67626072694811) (lf 1044957718224109576) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 7248535644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269911) (lf 963877534855512118) (lf 127550328799268) (lf 1269911)) (node (lf 1135011022429913244) (lf 1117005965339246632) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925283) (lf 122606686879780) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 765686709349597192) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 747674509326467084) (lf 13355901063)) (node (lf 1053944578863022218) (lf 1135039058432458864) (lf 1098971775352045610) (lf 1053944578863022218)) (node (lf 120410416439435) (lf 1008908577555349562) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 860290895269298232) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 119857706909763) (lf 1098959680723779604) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9298140881439586730008) (lf 101161244426296) (lf 93091568025198314593337364)) (node (lf 12470512451469747699730) (lf 8855419057754612645974) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943320) (lf 122608834936902) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 123158389325864) (lf 93464662720548) (lf 6107144219)) (node (lf 1116994424628740248) (lf 8855419025868775440412) (lf 108858899562566) (lf 1116994424628740248)) (node (lf 68725718605901) (lf 1004403881369075724) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 6272523563778688778248) (lf 2105595) (lf 2105595))) (node (node (lf 6510092321) (lf 1008913531397734458) (lf 6936741474914936373286) (lf 6510092321)) (node (lf 565315) (lf 7527082325669036064814) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 6375997476) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 828737104401334280) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 8560181037701221892104) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 138551552344128) (lf 882796792335859750) (lf 88255274414891845003001860)) (node (lf 127007486173319) (lf 1008905279020466228) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500738601) (lf 1004413778718703654) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476885643) (lf 3514795) (lf 828739303424589836) (lf 11476885643)) (node (lf 16040452267) (lf 1080947480969150488) (lf 9002857882564526833714) (lf 16040452267)) (node (lf 59928820162629) (lf 981902372551442496) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315731) (lf 1004413780195098684) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147957909) (lf 1008895936929988632) (lf 8560117993903508357140) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 6715425576528734748700) (lf 891816086486958140) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 122609103093823) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 127556167467088) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 1135002774548742190) (lf 1044936275599491108) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 100059853537320) (lf 7248478288) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1098955282677751820) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 9002677715489687502856) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1044909887320719368) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1008919577168183374) (lf 801734198334734378) (lf 1035923583015338118)) (node (lf 5973352517) (lf 9150548929844295155764) (lf 5973352517) (lf 5973352517)) (node (lf 7181262891) (lf 105014769614890) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3178869) (lf 891789697939456012) (lf 1171471)) (node (lf 102816619585683) (lf 9150404799263056248856) (lf 1098976173398622258) (lf 102816619585683)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 909834883244310596) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429905047) (lf 927831143905607708) (lf 1098959680724140052) (lf 14429905047)) (node (lf 35737953558581) (lf 8264979100320919928860) (lf 103361341489212) (lf 35737953558581)) (node (lf 66526963769431) (lf 891787499385962504) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926889558125) (lf 14966030424) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 1116991671687872547) (lf 108857020432420) (lf 270351)) (node (lf 8389140541) (lf 136347495432232) (lf 134148204101720) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 105013293285396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 7305658325498614562824) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3260747) (lf 828739301008506892) (lf 1006706695)) (node (lf 10920940896786378424328) (lf 1008926176385433690) (lf 882798990822244394) (lf 10920940896786378424328)) (node (lf 50033081278475) (lf 8265060179407863906358) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 1004413779524010034) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319053) (lf 3506557) (lf 1044912086612508684) (lf 1319053)) (node (lf 64324987412517) (lf 9150503878454858579992) (lf 882806687403638840) (lf 64324987412517)) (node (lf 62127843434573) (lf 9150548944137946316878) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130743) (lf 1098986074036666436) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 100066497314856) (lf 91265370996772) (lf 101715094462601)) (node (lf 35737953443865) (lf 9150503880653881835548) (lf 107759387934788) (lf 35737953443865)) (node (lf 104576584825607806998102042) (lf 1099000913752653832) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140754468896956) (lf 127556167499880) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1237135) (lf 1080971125167358006) (lf 6174736420) (lf 1237135)) (node (lf 532543) (lf 1117010363385823272) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 122607492284452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 9002776794681489833992) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666164741) (lf 3424599) (lf 6936741460621285212172) (lf 22541666164741)) (node (lf 7315218469) (lf 702645109048705048) (lf 1044928579018391594) (lf 7315218469)) (node (lf 8043708269824413548682) (lf 8265060181606887161914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242064) (lf 1004413779926663224) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7748434236364146507923) (lf 783715955561054232) (lf 6789167512429386874900) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 9150666008041444212760) (lf 945857082723811384) (lf 134702591025331)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445145505848) (lf 122609103142986) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550643867) (lf 136352529055784) (lf 828760191729549348) (lf 12550643867)) (node (lf 32439015923739) (lf 9150593952646429409308) (lf 108858899628102) (lf 32439015923739)) (node (lf 53332555702301) (lf 1004411577950584844) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 7305541231908302716936) (lf 2105535) (lf 2105535))) (node (node (lf 1319065) (lf 1135014320964337722) (lf 8560054953404329705510) (lf 1319065)) (node (lf 1614019) (lf 8043699246124900122670) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 12818513956) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 7231970428395444469768) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 909801897425715208) (lf 1138823)) (node (lf 56628003282983) (lf 963882483530252364) (lf 91265371340838) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 7600977391653600460852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 1044957720237375526) (lf 8121032745) (lf 8121032745))) (node (node (lf 1155085) (lf 3260771) (lf 846753701128798220) (lf 1155085)) (node (lf 8781505959233624260750) (lf 810731500105793560) (lf 891810588660383794) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1135026961187029056) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867061) (lf 1004418178241675324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 846758099712180244) (lf 1237015)) (node (lf 135802102669491) (lf 7600869292068403839004) (lf 909830484191166524) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 1004379691844468744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 14966161488) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186381) (lf 878304193998700596) (lf 103359999082532) (lf 103914386186381)) (node (lf 35738222026781) (lf 1116992771199516712) (lf 134148203970640) (lf 35738222026781)) (node (lf 53332555735073) (lf 1004393986301149204) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657969249) (lf 846751500763168776) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 1098953083654602760) (lf 2483134469)) (node (lf 22542605918217) (lf 1117005970372755534) (lf 7231952432688632627242) (lf 22542605918217)) (node (lf 5973254153) (lf 8855446060660679245876) (lf 5973254153) (lf 5973254153)) (node (lf 16846250155) (lf 122606955724842) (lf 16846250155) (lf 16846250155))) (node (node (lf 1433743) (lf 3252619) (lf 909804096717406220) (lf 1433743)) (node (lf 8929043885775664726162) (lf 918817891968090136) (lf 9003056040948131495986) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 8855419052257054507084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712114357) (lf 122608700489796) (lf 16712114357) (lf 16712114357))) (node (node (lf 31337759285257) (lf 981891931620196380) (lf 1098959680724205588) (lf 31337759285257)) (node (lf 35737953558569) (lf 918820090991345692) (lf 1044938474891575356) (lf 35737953558569)) (node (lf 66526426882073) (lf 74773166686216) (lf 66526426882073) (lf 66526426882073)) (node (lf 68726792364093) (lf 7248535640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 1135014320561684532) (lf 1044943972181000228) (lf 188431)) (node (lf 68723570810909) (lf 981896874993221672) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 1044940126843371540) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8560036922513145774088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 76971182948364) (lf 4765048839)) (node (lf 7181033515) (lf 1080987066810892384) (lf 891806190077001770) (lf 7181033515)) (node (lf 99740291233316286277107722) (lf 8855364996966898057270) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 105015306551346) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3408255) (lf 801722100888141844) (lf 3422724115)) (node (lf 64325524332597) (lf 8855364980474223640600) (lf 882806689282687032) (lf 64325524332597)) (node (lf 6510223437) (lf 9150566958536455831630) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 108858027147334) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789122479188201341064) (lf 13086752808) (lf 1098969576328445988) (lf 6789122479188201341064)) (node (lf 94300641405253634983526424) (lf 8855364982673246896156) (lf 1044942872669519940) (lf 94300641405253634983526424)) (node (lf 1126021967331868874) (lf 122604942032908) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056863) (lf 1099005860212703327) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 102265520652346) (lf 127550328897572) (lf 1826959)) (node (lf 1564859) (lf 1135026961187029032) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 107764957872164) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 8560090965708674318344) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778629) (lf 3490139) (lf 765688908372852748) (lf 10268778629)) (node (lf 4093943821) (lf 8264843990133075312664) (lf 1098971775352274986) (lf 4093943821)) (node (lf 1679437) (lf 8855419042361449857082) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 105015709204536) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331474) (lf 878301993096364056) (lf 6789203541226405904404) (lf 10182836931263069331474)) (node (lf 103916265447573) (lf 837755296490520604) (lf 1098979471933505592) (lf 103916265447573)) (node (lf 8929206034056095482002) (lf 9298276023513268551766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 1044957722653294666) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 878300895061114926) (lf 97862440861732) (lf 12550627467)) (node (lf 103916399648923) (lf 9298275991627431346204) (lf 9003056051943247773766) (lf 103916399648923)) (node (lf 12839366271999406604316) (lf 76972189941772) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056383) (lf 630578720528236552) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 113262784528448) (lf 6936804525309719674918) (lf 303139)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 127550328922148) (lf 16040927463) (lf 16040927463)) (node (lf 3506473) (lf 846751502910849032) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1044909887320621064) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1008918479804039244) (lf 1098969576328790054) (lf 88859811120685952419553314)) (node (lf 7047012421) (lf 8855355988668131672116) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621465828) (lf 860285396771553322) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537246859) (lf 3260781) (lf 7305793435686459179020) (lf 10537246859)) (node (lf 32439284441139) (lf 8264952076524132401176) (lf 97862441107506) (lf 32439284441139)) (node (lf 59929625468941) (lf 1117024657037197376) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936101522781798452) (lf 105015977672764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 107212853018652) (lf 9002857866071852417044) (lf 10268893331)) (node (lf 100617327796375) (lf 9150395794262824747036) (lf 103359999246396) (lf 100617327796375)) (node (lf 135804116164759) (lf 1004393985495842824) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 115455096979538) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 927840490224205876) (lf 1098981670956531748) (lf 6936696433977169445004)) (node (lf 68723570860085) (lf 1080966172666970152) (lf 1044950569250914386) (lf 68723570860085)) (node (lf 17181712606) (lf 860290892853379092) (lf 17181712606) (lf 17181712606)) (node (lf 17249050865) (lf 74772696563720) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 666609716033650700) (lf 4630814725)) (node (lf 57727112241161) (lf 1008923975214694486) (lf 8560118005998136262698) (lf 57727112241161)) (node (lf 7047094281) (lf 9298239976024551850036) (lf 7047094281) (lf 7047094281)) (node (lf 8389501035) (lf 1098983323848310826) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222791) (lf 3449251) (lf 1044912086343876620) (lf 11745222791)) (node (lf 33538930286643) (lf 1080947480969347096) (lf 846777890384609336) (lf 33538930286643)) (node (lf 113813078204559) (lf 9150593979034708475980) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513076) (lf 122608700555332) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84626873552489231146975240) (lf 1116982328255512604) (lf 9003056024455457079316) (lf 84626873552489231146975240)) (node (lf 66524279136297) (lf 1080949679992602652) (lf 891820484265033796) (lf 66524279136297)) (node (lf 8120901657) (lf 74773166751752) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 134155384815704) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 107214598045750) (lf 111056580591652) (lf 1319063)) (node (lf 139100906021021) (lf 1135019264605519912) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1098983322371915796) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 6936741458422261956616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 76973061996556) (lf 13355786375)) (node (lf 129205167022219) (lf 1135030262339436640) (lf 93464394596394) (lf 129205167022219)) (node (lf 129207314784459) (lf 9150593966940080570422) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 105015306715186) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 89620667195420) (lf 81369229459476) (lf 10403094675)) (node (lf 33538661720085) (lf 9150548914451132366872) (lf 909828285167910968) (lf 33538661720085)) (node (lf 12396716473473078771788) (lf 9298167932724164952142) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 66528306077785) (lf 122608834773062) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 828750302635278472) (lf 117658683621416) (lf 882798990016725028) (lf 828750302635278472)) (node (lf 136901614280857) (lf 8265105201110486532124) (lf 1098986069003436100) (lf 136901614280857)) (node (lf 9224371956382669815962) (lf 1004396184787566604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 134155384815724) (lf 974959) (lf 974959))) (node (node (lf 4362346525) (lf 963872585778118714) (lf 1099005860212703268) (lf 4362346525)) (node (lf 11806492703664705601592) (lf 1117024657037197352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 122608834625572) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 7231952413996934955016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033287691) (lf 3277149) (lf 801717706734059532) (lf 5033287691)) (node (lf 1351112876378849292) (lf 819738698689347608) (lf 828760194145517618) (lf 1351112876378849292)) (node (lf 44535388921869) (lf 981896874993221696) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679219) (lf 1044936275599810616) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 107212584779800) (lf 801722103438393364) (lf 86321931657363)) (node (lf 846777897163571348) (lf 963856087935942684) (lf 1044936275868319800) (lf 846777897163571348)) (node (lf 16443285653) (lf 9150666044325327929434) (lf 16443285653) (lf 16443285653)) (node (lf 141303956185273) (lf 1099000918181838922) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 918829992434565166) (lf 1098976173398310948) (lf 1286173)) (node (lf 138001394393243) (lf 837768490630152232) (lf 1098989367538090058) (lf 138001394393243)) (node (lf 1826911) (lf 105012756414476) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 9002641686692668473352) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 119859854393408) (lf 828753597075750950) (lf 1368227)) (node (lf 15369543813) (lf 9150404814656219037748) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 134153237332004) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 7305793433487435923464) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p36665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f54a4e86d50a5152ae3cf942f2936173aa54c96f14160d3c48b54a78b021e6c2cc94a5a88a4f42a51c3f30c72173a625c5bf003a08c21c5c3d70715168e0f885a2972f312c1a78339172d312e5d7833d189552860e281d302ad2abe5578a91066e2b02a4fc76b0e95527602e8230a93718143008784854707f41514c6b87420eb463554998e3e0e2aa17c79f285d1eee44187baa92f07bc0af54958652048c0958078a92707fc2fe822ca92307ac1df90cc871b0f5c1c6548f87ae1c7c1c650cd82de069285cc6390126099a85bc6610cba173a2d2c7a70b49429e8539357085a4cfa853c43908424db2850d0a1216e429c24190cca16f428485b8481215542de24390a1a17242dc24c90a0a1df3ef48778139247952363b887670e11522e65b8cc50ac632f2a44c1250a4d4d6e244848526b5521e01c83f8a90b06f40e3815887f317741fc483f910620faa41c1bd038e057a3e1c8830f85520633b86750f0951fe42087c590561f12a3ec5bb0b7a1caaa3dc5b30b6a1caa9eac60727a951e63c587130c82159c39e866f114b232c46688a487c71e341e781e7075e0f8aa3bc78f07c151d6a3587bea8e71c643ce8784a8e30fc42c7858d083151be37b86ff0f0951b609c80f8811b0a5c04680c308e151ae4638806a8d3190c3228cc0a6bf07bc8d5c0b901a505860b085e30bbe4d7a0b0d1a90bb646aa0aec15d037e0582a33c0ed09ed0c3e1e9830ea8830f3ca20422f83fe01a4149822ea8cb0c4c9ea5463a696127485d5461811211baa26c58d27ba00a40b581d8a8870f3c3cb9443289a517e41687ff91aa1ffa0eac1c303aa034aa2ec88728b723343e85459824a057a38cc71b0e32173a332c6310cc9515e0ff822ea7ab07fc9ea5455846e4722a29c5e70dfa187aa28c1670a99513e3288670a89b19441098288898b163c06184c4a89702242395449a002408424e8f72a88f16040f394410b36511641a888d911e2232a21c3d3066e51060f383e4a877011c06e8028a86f1c5c0b48370a8670f5c393942f8caa1e12a16c58b07ae1ca43c2542980961002a11c6af0e9106a634980ed056d069e0d381bd0351508616880d701f5506e1a7833d18854fce2ec820e8f73023c2e085bf0b7609a40b980288f6b1f8446487b88f5b462c97a87ad283650a484693f323fa08dc0668fe48f5b1eb497985e925a24bd4a1687ad25e61f9c3da883f0bd24b441f3918b007e508aa0dc7ad25e617a4968918b007e07dc2f392f725ea17442dc85b3041e09bca0d942ea7e716e42d9826f28364fcc91e470b8e3e1e12383c70b0ed21c1aa0fc79f0e891eb697287ad087e3f92a0ec71d0e891ec643688d50f8d1eb697a918b2836508497b85d10b7216dc3d6918b2876507c968804525ea00a4a1b910b00765104a0e91fd28661f943d888b1287e4bc2a20c67d0cfe4bbc076927ca87f1cc434f541da3164bd43f587ad0b7216c4a0e54378f5a462c2dc85b7283e4b44022802925ea39dc73d827b286e4232a1ec27b211950ee2dc85b705ca0b3c885927d00860384014543987ce0fe2a1bc0cb018a03723d6c7ad231600dc066908ca86b09e497a47ad8f5a0174a1991fc913b22dc44e543383f2508497b85d10b7216cc8c592f50472083c137942f84f20b3ca17923c8f5b462c97a87ad0fd709bc91e47ad8b6616e402f92db0be201748fe87df0f5a1fac02681f9047208841428264a8630b84399869ea84317aca10542f84ce4b0c1ba927ca85b123c972542b8f6222c434f542984f6462aa13c6d9025e0c9aa12c43125e5508e2e883f8a8434b44a0fc43125c95076145822ea83709bc13d923d010e42320a8c15102960762a0cc5e1007a0fe2a0bc0d901f5505636c812f0a4d504e0f081bb0b321f6446a8884a8230fb433e80d909d1503e07d940d8fca1f0645087c0a8171bcc37c8784a8130124200540782361b0c0a386ef280b1f3444788c2a8071c742ad540184023e4a9ffc5890b494fde1f993f6a7fb17f418c806504614fee9fc815302294fe606e81d9029a04529fbc639012611c29fac08727e70a2c13253f1822a033c06ec0df01ba07629f7c807118e22ba262c66309891d3e13991668e9b1d343b3874ea7db019c014445584060bd49e64005800a000422a47ef8b1e13123dbc7b70fdd21264638848a7d704940ec53e9903a0d5a433c7b110cd20363d8880c88ab18ac22a53e7909a22dc43247ed8fda232440453e591921fb29f1c031005a415a428c7b510a14f8646387eaa7bf07ac05281a0a7bb04a40968028a7b704ac0938028a7b3048408f8028a7af1c740b8855aa7ab01a411853d38b16116426253d1879e0f8a9e7c2ed01c20ada19ac335068e0cbc1a18b96866b0cd46258331175d0cd619a834b171d4f360708689056d4f2e0df81c703494f265678cbf0a6232c29e3c16d02e211ca9e1c41f087210d480553c188764c22942d28527864f029ddd3bb278e0afc1699174a78f4a1c1609194a7874f0c8cf82c1251d4a1694282d7057e0b4c8bf53c58ede1d9c0b7838aa7870b1416d9170a7834f04942d28505960b848b75285a3260b1c94253c1a30249e416792caa77f13742698ca4a77b0d141a38916a77749ec8c482c7257d4ee63b6876702f6156a7b0d3b91ec200b401890389ec34ee47c080371ec14ee6017803500763d8a9dbc1e707c1) (ReplayFast.packedGroup 6 0x30a4a83c0b929d154164538670aa0705940c854f38f3653caa80c459185153fe2548c4b22cd53f604480aca9f31c742ae54f5906e22b2a78cb8b18820f2ca7a94f1187215b42b18c21186a05c4a7c8aa303d2042ca4354f98a760794038839103d602a40d080f129f2304aa7dd4ef0b3953e61a788b7029253de3e68834a9eb0f2c1c894f503d2304c1e283d702de53c461c94a70a5a30bc085858d024a056406481d8a9eb2a8c6208b8b072253c461c878d03ca14ec2cc8891106e304ca79c34f107153c6a7583caa9df223445554df82c60762a63c653051153062fe949ca96b17a42fd8622a967219c41e54ad8e26152aa55cc35089222a2a54c1cf02bd52564588886a90f02a40d054318cb253a4a1887eea8ef05c461a546d80b2016c0ec545180161f6aa23c659098d18362ea869d0c1a22842d7543f8cb219e2a18cc3508921c4c454542f8f1a15c42cc542390420dc2a10c0ed0d260ae2a09c1ff29554fc602393f0a80f1604a0953f583fe537a9f9c3d9292902361f9808ca76f14dca03535b83fe52b2557c02f28d923762ed943e91b7178ca1848d9879e511a46bc58b298d23561ed94c0919b122c9ad48cb893a521a464c71b285d231ea5994a8917f52d455748b7879e51da1fcc3e707f122a62c19450911f07dc9f94883807a508243bc79d2845166e10093f4854307f415043e5879e0f92143c3d5050d09660fd825887a716042cd431187a60c42111c1f90445087e0fc821e844307e4110421d83f20872112c1f904490a261ea8288841f07dc10742a583fa0a9241cc3cf276d0f861e783e087bf0f3c1ef43dd879e0f72273c3ed09cd138e1f684e289cb0fb427245498b0615222a6c5830a9912e62c384b88fb320e43ec4837907220da40dc83910351f3e41c87ce8377223c0dd47d5911e1f5242dc88f10b5211e44788769057223c42347cd911e1f323f4c82b0fd1204641588108017220c005488191062202430c88310c11ef644187bc90d3220c43448a79152229a42cc8a910b1211645488448ffb22a43fe47f591521fd240ac8bf102921be45f886e908722fc42148b1919a232a43ac8cd10e9208e46688229027233440947fb919a1fea44bc8d5112d1ece46a87b290db2354436485391aa214a410c8d51041205e46a881691432284458487f914221fa40fc8a1103d21f645b887c909b22dc426485d91922172449c8c711251eae46387aa90c7231c431476591ba1d92469c8d70ec9226e46d8764913323643b2489791a61d922d7c8970b5d225644a85ae9127224c2d747dd913616ba3edc8990b5d06ee3ed81ba8fb31f740dd47b38fb206ea005c7b300151ebe3d7800a8f571eac00547d183c216042cd8887119a1f440b2818f11961c5439d888511aa20841688370a9db12b4239437187a20dc21b9c3d106e5153e2c1854e8a97160c2a545158b0a145228cc5850a31144e2c285128a2f161428b44b78b0e12da25dc58709754efe26c93be88a70fac229445787d6115a228c3eb08a113a61f684e88b3316042cc54d584025352a66c1e72999530e1eb94c2a807162ca0145a58b1216922d1c5890b45527e3b9949ea93b07fca4e54898b1a5222a51c201294552661eb9498a92302a4a4854658c0e5192a20c79b288151861f99460a8cf1a4ca33544b87e6512aa0cc3e7283153ae0f693fea86f0f44a1b542987de50a2a04c3ef28110a5e1ed82968993163c264426184020982132c20104c9098e100826288030fbc20045578b16155a23ac3f308e911be1f9846e88db0fcc23653cf84064f3a9e6c2032799130e2c784c28983163c26044c78b1e131a192c3d906490ca61ec832886570f64195438f87ae0e3a1c4c3d707110e1e1eb8386846307fc118422d83fe08b2119c1ff0465099e10082668567080c15942b784060ada27bc3f509ed08ae0ff822a882f0fc420b452b8b1a14aa294c58d0a51149e2c6852686470f64191432787b20c9a15dc20305750ad610182b48573080c15c4269840209a220cc3f1083110561f8841488230fc4208441387e2104a238c3f308e111ce1f984728a47163429145258b1a1492a74c65927a5157e2c5855e8ab7162c2ad45598b1615622aec58b0ab94f1e1f993c68b4316242d0459f8b12167a05fc3f1017d42e61ae94ce9897080485c45cd8b9a312aa0ac58d282906a610181a8a84f0f64a1353fd83fe4ff2a73c5e70d7d53960a188890f9722fc3e54bff822e048c0928bff185e1b1c188422f8c0e08baa71c6431fd553862de86be900f201c46388af0d391fce45f87f2a9bf0494a56815890e3223c4384819917e2062a6ec06103b1536e9f782a2a9b31a74a6bc83f11655356146808b04c9534e3e188b2817f01a43038418817702fc05d8028a9a316fc00e9456a99f0f643678123064d53362c0879b0b31532e38e8748a99305940c754c782f202cc0ec47d790721f5aa53c1e7294d53160f78156a9871c7c1c454c184ba0e222cec5810b3952fe2fe8622a97b195c32a85cea9770f640918322a97305ac01454b7911222f645f88bca96b52d4a5b8a83067629faa5bc35306822e3aa5ac355067e0d4455354b3a96623b41a98956a9670d541a888fea96317f430f4ab594f20e8455a54af854651ac41d4b978ed21dc43a24aaf972e2aba635c3f507de141a599cc6b16820e5459954ad8b1a)) (q (ReplayFast.packedGroup 6 0x569462055a98f1e028ca2d88b12ad61cf4601870d0719569e3249324ab4b2c7c05183b9264215c4ad1cc392b4307cc2d0559f84de4912aced16304f24992acdd01f1f3a08e47d855998c864c92acbc1a70e9a13fc256559590ea221aac9c1ed0b4956469e881912b1f1f5441a558d8146425ca8681870e9a12b427f9114ab17089c1578028ab1315bc1d6950ca79b05bc866871f03b20e2c0d1809f014a4f343a4544d814a5132ac3d3db035156160b5816d005151de051856128ed560e0ec831f052d560643a8854a91f05bca4753cda7b64f32abfc16b0206068aabec7690ee21d2aabdc71f0e9530be3cd8c2eaaf31b443c25577889612e632984b88d1b1a343c255758ca60a1a617c3af07c654346179573906a22342ce4c2f81464f2cab78563037a07a461a8aa30a6230bc27595718ab61dc4293556f8146158ca3bd477034955b63d093feaad705941cb8190a89f0ec4a2755698ef20a5aab3c5710f1a0f4aab2c0a30aca1d2c38e8c34aac7059438a8372aac306a41c553eb8b1a4faaaafc78f2abb4f44aadc73d2ab322c44174107908a222a07fc10701fe00a2aabd4e908b2030405e85592aab13cc014555390de145aaa8c7a129d5553e085815caa5305c4a94554d83ce5432a7dd4fb0cdd02ae055811103412ffe0b38165186a300c38e8bfe9cfb1e6473e554b8f42167aaa4c7e91081551e38b844b0a99550e1f09511a9ee051aa87d3db0651542605884baa9e31ca42af4e7da9fe53d43374bff88b21f5e0bd855c815f1f5c46840a3815e2ffc61c8e7d0f3e53c4a879509077e5444601829901522fac051825324ca547e13d9074aa2354442c98c03053202a45f580a304a641daa89c1690e2e0dca83bd07704f649b2a88cc03053202a45f580a304a641e413d9270aa1339f4057879f17fe30e44da89b1163e54242b28c350e3a550ca8d94bd0cf20f0c31185f928595426a848bff1872544458f5509963e543c5ff8c392a261594a84551397fe30e40578e7d0f3e544aa87ce7d17fe30e41c88c212a1e547c609550f98422ffc61c8391163e07842b7950f17fe30e4aa2c4d71841550e35487449cfb2ffc61c839118821e3460981e71cfa0f2ca8a950d106a158c4468c350b3a05c41e287290ab613ac2968c2eaa7f05a42a64e7daa7e30841e58c4117fe30e41e283d702de39f42b19509aa1230d273ec0a903d60e445ff8c391826079ca8a88310f962e2caa1806d01920684078810b15460dac1a7813f1cfa045c0ec5543815207ac5ff8c39235655062688c28aa7f2ffc26b8c38aa7b07040e78158aa77048c19455398bfa54d2a9bc459094554d602e94568147098462580a3095154ce0d58372aa6317f4a2b552d8236051aa27c78f27a12ffe057860d8f4e167a057c3911826513c61c81e717fe1e1c9e8882d0ffe20d4446952d0f520efc057860caa5f05c42ae552da89e30e43068bff0ece1e1c61e8b8b07222c7c0f08c1329fe20d4419888d114e185426e86712a1a167432785650a5a30a461a8c2f08b213ac2ab55198c0e105aa27c70f289d54060e480d2a89f2ffc3d083ca9367059c2b589af8e261532306cbff187a0e44610860d1872136c3d495191826547c58f4711848a4082306cb8b187a2ffc3c38c210f421834387c1ed0b4118366098c410c820e444d989af163e15cca7f882f106622c4453873f0e7a1d6c388870f0c1a19aa5ffc391187a2ffca80944f077e304ca7587991872079c9e88835105a549e44687ff015f304c0f38c3d0f32300c4da89b1015207ac05780d305360f6c26e859d0a7614b45518c2f021601dc03a944d02da0682a27cb1f0b3e30e41c88c13171630f40ef8bff09ba54342b28c3529fe20cc45387990c2a19c4a27864f2a4e2faaa94c4590ab954065ff8c3d072231043c583cb29d630e460981e727a220cc45395292a1a158c61a81712a0154ae0f4810b03415406620878b078a190c394866f0aba193ca80552989ba30f2a93cc292a471164262475588b219ce0bd87290ab919b633987550cd953fe0ef950a97ff308461e94f117160e442cf8c390f2e136ca7f8c412a322c7c60983cf03ce5454322950d106220d44198561103222344538c350b3a19bc339858b27ae05c4275864f0ca2090c11c8c2f18522fac29883db01862a8c0f48bff03b154661c881e10ade543aa7fc4db0f2e0e44320856d29fe0f4c0f38c12a9ff221c44588b1114e53faa85c79927a153fe39e875b0cdd53c6a78950b2a463084a758c39077e300c05495190952312c14c8beb04a653fc8b195258b264592a8ccb8b187a137430a951907f612b2057c0af016e2fac3288253050d548ea78950b18260e44a7595219872547e0f3879b27a220d444684d70b3a54342968561185e30d4a8ec58d09d64f5aa8ac79b27a1542ea789515163e167c61c856f1842159461a871d2a36162c4da89b12a161d141e186a907ae05eca5e855d0cf21e1422f85f90b9d542ea789515163e167c61c856f1842159461a871d2a362e2c61e95092a15546e35c8744aa33189c8e35517a8ba0642a8acb1f0b3e30e40f094f10722543ca89c39109ba134461e8c290b1e02e432c8c130786131c33c94a707ae1c7c2fd852d0f0a188c61785e70bd2146c280551183c20e44a87cc132a1b1e6c9e8944507a5542e3138615238d542626e84d1187a) (q (ReplayFast.packedGroup 6 0x39261eb83d91d9e586c7245637810e09a2b1ac3d707b6589e31c809304d156ce9e48cad2b662b1a6acd6271ab158ce5679631ac62314a9e4c50d279214bc29b8acaac630ce41a08c84ac571754168962aac5f178c167820eac5b161c05881baa81b035c166940cac5719fc70c56298eee072c27c855aac4f0f641ed9492ac3f017c20b462f810218bc22b4e198dbe1a72701c17f2c3d37161ed96009ab337146ac8e0304de38626accdc52c3a3562b12c3d707b2588e0768693057558860228400ac3f1cb41e4561d87ae0f6cb08561b8d120ad2b0cc3971809585e1eb83c2ac2b2c4c58883991641584e36f80a2ac23021c130540d81f25034447560f807603e4a06820eac1b17ec20b560b953e2a742b18aa4ac131a74b03c8a10fc9356670c827b1ab15816afe8362ac0719fc34e56018cf20a6aaffd5ff066e0cf454b55ff94fa0ce45c055fd8ede1df438055fb86be57e6087815aabef017411555d58a6e5752afac3ab116d0f461e88715112d1a4641b87648d1b1a4434655f3a2124bb41729188abe317aca0455ef8d521ae485b46e78d8614cc37355ed838e157a25cc0b1097157ae0928158abd302a4af3c1eb03491ed63da820ea7db0764ad893ecabcb05ec394855aabc71e743578704a79b1e349e655e1816602d401454eb8f4a53aa0b5c16d02d6577e03b807500510dc60b2871506e14dee2b0844b099a4deaaeec7a527fd576e363811d062157661dc82532ac5575e2b88190abab046c3618514aba7158c65c55d1ab6200a2ae7d3db00520aa4193543b810e0804a1d55cd9fd604e48884ce189ba3382ae5c4dd09a22d5aae4c4dd1a01545e0f081670aca545c2cc5469a8d2341c3248cbcab8f18445ec4add99de2bac2998adc99df14d429f8ceeab8b06240c59040ab871b0cada88c3111a21c42ce81ad0a2957063088be2ab7f14e42968ce90ac633daadbc53b2b6d1cfe321873eab7b04bc29555bb8ac629eaadcc1e5028d56de29c8adf8a5a2b7aadac6c30dd54d1e85088cd268e12749c255b38a7a4f22ad8c0eb01ce07625b5c56d0ade15845b555af89d6148aad6d5ad0ada15c453855ad95a215bc53d4c778e2a1c4c63b55ab83c60eac3c7834507c156a61eb816f03b12bc6578856315c9569e0559521005133862688ce0aaa704743639553106151de132865b28ed569633180c3098d568e1b995a327a154560f38253072a1c5c0b4951506e6568e411882eab33330c26e8cbeab2f517c143548f877e523aac6c1e72a29189e0b794988c4b18942d88626ab130404086802891b31d9c46c558789d6149aaa2d54502ea0acaab7c053044555160d49545056955ae31b8266aacb1c4c39e48299052063aab0d56116de15cc65f55618ae215b45a755458d22156a42cc859111554860b581030341544607082b2a95704bc2945431824a14a29e6c599292a1cea61ecc3d09d61dc42ad53b987ea0fcc2ac4c4182de068a61ec4eb0ab2149c23093dc987311840bc855c985f006408a4c2988b2304a42bd55310ad30860ba81d898271d9c3b58c038aba26d60e487ee936302bc0c848298faa20a23e8c5710fa126be0e4855c91b305ecab093b88faf13aca0a40a3814626d44d888d918421f5c0f58c2f182630a42c780b9075e0e546208c030f3e0f5c9e647d78fae236461095931872028c4d78c412a8a30d60549596935f1f5c61088d92b2630e4aa28c2f185202e461086590fde112446c95931872028c60981e72a2a20d442381eb015253a40d2956f186a058c4d74c2f91b21f5c610959309a230e2610cc3d11b207ac61785a118712ffea8883e4963f010ca36802891b3568c3eb954511b2310458f8c1303be028c6108097075a545441a87d517fe30f43cf874b2aca1c7cab58c0297ff304c58f8c21075a025c46c8c410f36077c3eb84d5185202e45ff95910aca30d422c87ef0ed65592610cc13163e0eb446c8c41163e304c0ef80a32a2a20d44238c2f187a1e7c3a584a92aca1c3438e94aa91b3304c3cd8b1f03be1f5c1d8944f0ae220bca188c2109b630f446c80972a421924ac881632b5150c658f8c1303be513c41a88470ae250c43eb5541875a5642a93c7cb10620f92a90c0870fae13346148299018e196413294778c721fba46ccb1f18260ec4051864911b150c66178c3d2a8202e4a184c2f89ba1f5a5f5c4590b42167c0de87670ab9236604d909c8faf1f5c617955118722fac0548c21018e029404f8c1303d6028c4da89b128ee0e5460183d702de52640d180e1005223642b08c350b164f5cac381d891b31e6c78688d903b204849ed88bea8ef1f5c5f580a91842304c61795512a4130be3eb8beb0152308460980a318820ebcad34beb98261f5c0f580a3185e30f414c8beb219a0694601816d072a094c1309244985f304c3eb8c2f2aa230e40f381eb0146199c8668c03072a5534a8a9477106a20b4a938c20985f1f5c0f58c41185e30e4ac485a5187956266208c13075e028cacc4c2f98261f5c0f38c2eaa1b048c0ad4b8b84d6415a3ebd5a5163e1f5c6108b8b019e5434ab68c38aa1b0784ac48c1297171f5c6108b1f0136028c5c590968faf2c7c3eb8b8b875a304a3ebcb1f2b4a552c61c81e10146304ca868565186a1c74ac69325014203347f9919504de49143eb828b171608dc90247d784ca098431c87d6ab4b) (ReplayFast.packedGroup 6 0x14e45e54e999e66350421f8f0699df1b742c4858d0a7a33ba744c0e309ed39c618983609ccf0b346b14e638a6e30b272fc3f528cd395e18482a29c8f0b941074d5b9ade02fc6ad4e4380be104a71fc6c302361e541a983e510621f2c43788bd028e145c21686ee9c4b1ca40bd838c9c3f1e3c389955c9c3314f42b686eb296e16626f2c0692a3137161de949894eb29d4add8a768e171e7c3854dbf81ae19fc16880f928ea0a926ddc1bd2a0136be2ea8e189b4f07ccaee4d9f86da099a6cdc6210c461964a374d998516515a03ec07d091237126c6c26d1f9935c6a3786229acb17ec20a4d61857235462e182669a930dd46254d358ee6155a694c869101d2ff63bc867891b70dd413348838e3a155a3f0c63908e51cbe1ba82b88c7b0c4c118436f8db256f2186c03700623db2150d4b32871087e9f287e080ff352403f8e89043e0a84186836f058e0b346cf436f86de3a642178e9086df00fc2f28de50fce1f0c186836f1b5e10bc6d3436f81ae03ec0c48f2b085e3c22186ce251c8d0a867338d68843f3a246a4807f06de087c1508d611aa20c346c642a1843e366c18185e5007e0a843f387c3107e50e43bb83d70ede3ae43a283c702fe03ec06b8e5b0932397a10fc5e5007e18f4b0e8ecf0bca00fc15087e7107e50e475c803f05421f9c3e1961d07ae087c721872f02fe236c1e1472f81fa04ec72b42a18bca00fc6f2421f81ae00fc6ac87df0fce51ac3e180f91a520c2c11a80d71ab21dbc0e183d9043e0a849ff872f0a7e14ec62f86b717f91cbe1298e348c7b35646b08d511aca035c1668235041e1f9c3e18d3486df3524744807f06de35846a8830d1d663632186c2cd01ae0e442f2803f07ce35641eb83db0cfe3624186820f04de35746b88261090618ac03d94391ce252ba1b7cd4900fe0dba1e6cde10dd50dbeb0e836f1b3209bc6dd436f9d66366cb0e8dbf1c7e035c33f83cd0e5d0c3633f80d707ce07e43ef87e70fca51ac3e1883f1142220c07c94390d3e18f444985f306de0c326dfce1f04de397a6cdcdbf1b360b947314ecf9d9e36ec1668e5e9d9f3b3c1378d989d9f0b341378e1e9d7336d424c8dba9d670be41eb83d9078a1abc1b14e899a9235ae6b5961d2c8134ee2f1867f041e0a8c3f6d46b0fbd087e69d87df041e16a42d382a30fda087a69dd3e128d634ea397c03b0bc61cbc1074e7183f2086410d94508fa7077cac8472f87ae1f9c3f287c3114203ec701869e861b19fc15182a50d3e1a74185830d2ac61cbc29f86ef117a20921b7c67f01ae1f7c3f387e528d61f0c41f88a105460a9444180f928721a7c34e830b061a0dbc0ee853f0ae61e240c886ef117a1f4a6dfc2cf059a36fa734c0db0d0213a2733c2791b11392618583569c4b09acb0e8e1e9bcb0f341074de1906e231263ccc7918f6159459a47dd854a20443ee4dcd8f2a1bac462883707c9364e3ca83e49a9335246eb4d7b8a8613a26a4cde5085e37ba69dc21f1a4b16ac15148db8d760f2203fc07f1aaa34ec46d8dff05e6374cb0e8dc904e637ea46dc07f1bf601fcb128deb0cfa236c6aa8d3b057a375c692963b1b260f5c1ec82bb0022035400f8d4911ba37d26a5c17f0159352601e88b30f8620fc07d941902fe11dc0564d259bf6170c78c8dc91a4a37346a44d258b863c646e48d251a93364c17882731ba534962e196251bd619f415e8d251166352434f4d258cfa34926a4c7311be934eeb1283d707b2544415a86890a11349641f8d2508ee5062692c869107e13a4a0c85410906512c6f04d198d3a534c07d48db80fe375c2ee8dfa80ff01fc2f285df1d9101fe03f88db1a4a34646a84d259a4a01fc46d8d491af6356401f823505b2083c3f387bb1c4a20fc3e1943908ee0b6401f80cd2c4a0f5c1ec8d3b1a96036434480fb057605fc6d0c011003e02b26bdc6952c4a14226a4cd59007e08d416c820f0fce1f0cb128d7b01b234d607c813b1afd349603f88db1a4a34a6738842f1ced3496b12854d0a0d34660668d190866369a2a6c3d707b21a2417782b4879b58746ac8237019a352203fc8db1a6a589414e8d591a1a35ac75c8da1007634947248e6700fe083c11b8d2880ff19f406c83ed1ab207e41e687df0fce1f9443187c31142139c274941701f21a7434f85370d86046c389856b02ce07743c486ef276e230c029884703761eac03f854c9ccf00ec6b58e671ab1392614e8d25007635647248ecf05de39a4733c235041e1f9c3dd8d291c4b014c09b80729a4b0af41728e4891b734d41eb83d92c7654442e182f111b635ac7448f1904d6389246dc3d907ae544417682bd1ab200fc46d88b50fd2083c11a8d25019a359246dc3d907ae544417882ed2c7616d42de84551d661b7479d88db1cce1b8c74c48db8cf61b7446d85b50b7a188c7a74f3b8c463d5278cc3d707b658da759c3d908aa0f5ca8882bd2c7619ec34e8f3b085e3c62692cd59046a08dc6924d758dc21a7269aceb31a6a10c46ba4d35887210c40668d349c7f38fc1378f5a9d6735ac7598d29819a34a2759c43f1d6537162a184569ab31e043b78d591b893526690826f1a915906712826f1d9158fe333829a9ae33574b1a8d70a88702c4a21563d8dba0da26e6c0d701b23734b128deaac770f5c1ec80e1057558e608d95b5280b50140a155ffabfe2df2b0dc5c30d7d)))) (q (q (ReplayFast.packedGroup 6 0x175c2c6858b07ea519c07184f70cf61a6434e87311bfa0b3c7304db9800a3cbc22084291a87350ca158ee09b0f16342c785f30be2385405f8ee0909f213c664ccc91b79351e2a18e68999309ec6ca4af18d12038417a82b8909f13f427f80970eda16242c6877b0b1612ac5788cc91d7e3aec7588ec30a8623343158cab196a01f4298852f109e2b2465c88670e120d7473484551c9533260028cc9086a3cba664c3e7119620ec4248005199210d477a4cc98c5601f413d8dec95e3025c25580050eda16242c6877b0b163bec7a48f391e4e3b3424285430bae00e46558cb5287214c4297883b159232e4431870906ba39a422a8e60800b00147994899917a2262002caf11cba00143bf876d09f213fc7a28f251e6636e409c8d4728563b942878f091b0e128477b86791e26150c6644d879cba13e47928f33000a13fc6dc81391a8e50ac772850f1e8a16242c681c5039a361c0d081870a762d7a784ce5d09f23c94799800509fe36e409c8d4728563b942878f450b1216347898593195a3c2424a8d869d0319f474094169d47572467e4e5d800a3ccc29a8f591e661db43ba85890b1a3d147898f530e8a164c3988cf095b352dc377448382360794298878d29ca1662237c4830c562194433884d107a115c00083f8880f017ca3840059d4600147928ad91eb23d4c2378ef71e561dd43b685890ef6162c79987011e8a1d142a187311a0614bc67e40f58c56121c2a18450800b3d4c56c8f590bb60fbc2378ef70c560fac07a8f2b03a616340e2858b28ce13ec72e8db903fa19fc06b82d11e8a056424388dd285622bc4598ee51092224c3e18407000a03e2a15c58d0b1e390a763d42b107938e660e8b150aca306a6fcd6370a012b6607a8f2b03a616340e2858f09f213fc7928f3302b2143c7218ee488df16342c5858f2c1638e456c8f251bf236e407184f70b8611d40448d8704ea3d4a236c58d0b16163c237846d003e170c27b4df99ea637e46c3960b04ea38e26fcc58d0b160fcc56c8f2528ce397406b858f28c23d4c23b84a11d8e177401e943910821f1407c82cd1bf1582e2c5858f2ab3024c31c8474aa231a2415c4ea39e662bc6763842f1e252b667958f330a1e56f47724a9d8b12163c54e4ac5899a13545664aa3958a136c56b4a9d95aa14bc56c40f581ea2bc47a2858915da3ccc2c98f1281eb03d47a285890b162bc453a8a9d038a0734a888ea303460ed417d8aa2aa2303d47a285890b162bc453a8a9d05f2558ca888f532ab206746dc8df904de0b3471c83751cb955666c3827b1bf15466aac8738aa230be41e240f59e8a3d6407a87311ea503d607a8db91e8a16242c58af114ea58ec0ce8d872c16558c7ac858f15ce040c6fc82cf1cba58dc79285431dee546415c85c308ea024ca8855199e8a2bc4b0595631eb237e41678e5d01ea36e42c4858b14ea58ec0ce95191b0d58ee7a28af12c16558c7ac8ea305c237e2b05c0f51b723d142c4858b15e255d60898a7481eb3d647a285890b162bc453a817f153a07140e680f1034655d415e82eb1cba37e406b867f0076178c07a87bf0f8651ac45982a30d3a0c24b1e55759e8a2bc47ac956305ca37e2ab1c5890b16582a578cdf92ac636e457895bb1e562a8c1668e5d2c6e3c94b1d95751dc958ee2c7858d017e385c7a295631b722bc455182cd1cba58dc792858b0d5e104cade805f1dee351c2a182371d322b92b1bc58d0b16397aadec58d0b16163c20884130b76005c23a55758a1e3ccaab1caf11e8a3cac2c5858f2aea37e4add84fd09fe3d4c7998f251d8e177c2878499007e50e4772883b2ac6218c00f801901c251c472e85bb1cd211d42a18ef6ab771dd43b68744ab2f159456455759bf255d40ce8d8704f63d4aac8c49b287155d63ba876d0e95558e2c7858d022a00342094af195e22a72a82c6bb0e91534e06b867f0bc600ec07c8e81a9a61a7a578c7750eda1d2c17c8744957707140e6858b15ca159453c8aab87822ac254ecaab0eea1db43a2876d0ef62aac3818f591e8a16242c58abb2a0a2bc474085630d2e2a72740ce81154a0d2c549550595da2a7c34b8aea95773d142c4876d0ef62aac3818f591d025414aae8abb15d555762c4858b14ea07140e685630ac22b440899486aa0b162c3b6877b15561c0c7ac8e8115ca2aee3718f3295573d142c4858b2a0a2a8c55586bb14eb29d455d8ae30ae22b9a55dc5650ad62bb2555d50515463a047a281c5039a2aac558c11303452aae0e9877b0b160f04179832715622aac55d833b0d6e2b92558c5890b162ac455e8aad06761adc5754ab18ac62b0c558833b0d6e2bc2551cf451e5616242c58a9f153a158c55286af154614bc799551986ea54461368e38aa0b3a0479581d30b1a1dec2c78df905b20b046dc8e5d08aa3ccc27e8329017e3c942878ee4aa0302c4aba4f098b1a162c2c48ce50b1e332c65694611e1132ce2c6858b1956158c65954ef8eea1db47aac6bb0e893cae7958f54a95f02c43299596a8a33c641f253b7a9de19c27a7c4dd1e9d3d5678985890b1a163c7aa8f5b9996134c6764f559e2613742c6858f1e9f13446664cc98b1216342c5858f19ca339c26a8cc89e771e641ef4f2b8efe1db433c4f19aa0a20ca784c44b1ded3b3e0f3879b0e26158c1d595f51d73556439d4e998b12163474c8eb38a66) (ReplayFast.packedGroup 6 0x592635b8706ac7b0d7c0ad419182ce0642b1dc1e1031d06460f08190ac271e4cada555d91223bfe41b94409c833bfcb058e40a9b719fc151547f85ca0b446e754718b1a162c2b7856519552d762c4858d0b162d1c5ae856116bd38562eb84291c29503e2b18ad09c2b38542eb4d7b81b235ea746c2ef056d395e06c80d71ca9383e2c6858b1c0f1a1c27b4db98d121afa6cfc03b281e083a6c3d47f01f5356e16c820e9a7b224c314963a9a630be41b54adf9c2610a42eb4abb8ad62d7a54ec0d70cfe536cb154a9b899e2f0a529c58d0b1e36e22ebc5d71ded17c618983628baf593c698942b1bbe09ec77345ab9c5609bc773444da8d607f444982a50c52367a203c60b0bde17cc2f88adf1a3e101c706844d109e16ac54d8abb1dc2381a2d5c60b0bde17cc2f88adf1a3e101c226884f0bae381c5298a9d09fe593477b444d8be617c456f8d1f089a17bc7068e0f059a0b6454d85ab1c0d2b7e2209470957711341608e0e953716342c7964a94a7113416d8e0e889b17c42f9844d1ded1efe0228ec28c7b091410745a7ac0e083a226c44d0be217cc3df8a9d0dbe584c3bd860b0eda1c042d3884f021e18f22d3c44d0be217cc3df8a9d0dbe584c3bd860b0eda1c0456f85ef01e2169c31ec58b15ca16245758d87157655722d3c1d3038a05641ac942b293a3832226cadf0be217cc2f7844d0272169c68f85d7a85638342d5c05d0c7911362f985f10ef6182c3b687bf0e022a7436f807d109e356c21a844d1ae6361c69e85d68b4f17c42f987bf153a1b7c2d385ab0d3a22bca3585ef0272347ca158e0d1c9a527406b8e568f7f17c42f987bf2c9213e4b2647bf95be17c42f985ab0bde182cb2687bf14a6383cb1e81331536028c06c803b0272347ca158e0d293a0c241898e4d05463a3440787c301f605fcb28c6af0795294eb268a530be617c4b27c4411a3d294e56f85f10be616ac2f7860b28563834a4e805d0c7a0c247268e0f01b60a8c40787c32c7a1f0601d80f88f7f2b7c2f885f30b4e16ac2f782fb05de0be47078a530076036474680f90f7e1f04a3587e5041e091468f942b1c1a393472b949c9d1b04e468f942b1d1a09dc698c0cd1ab52b7e2f985f12c9e5924703860b15be383c121884f00fa356c77b85a70b5610d42268d730bae13fc54e8d31115e22d443187e9041e000c27485431b0d593e3058adf109e17cc2f88ef709f6593621a844cac97393405f8e0495bf074c0e280f102b617c42f98ef71c0e04ec3bd860b0eda1c24372858915d6163456f56498b1a163c70880bf1db5591e02080789a63169c2d58d749a3f16342c78d31017e347ab09c6950be217cc3b6877b0c161c04b098ef69c0f16342c78e6d017e381a6adc58d0b1e356ab22c239048a347a707c58d0b1e383ab21c08704c9398e0ce8ee4953716242c68a9b1cc62a7a54dc52f0a7a2a6ab20c50f19d158f627f884eac77162c2c7808908e935ce2c5858f094251826afcd5f2c1635ca7a6cf5f1e9a1cdc75455c98a8639baac8c3451eb3050ca7b83e09a033bec2a18f2696eb34045ba4f5381b61a043ee407d9eb23d4c03e960b29cb09d46e554718be617c477b54678e621a627acc0051eb201f2a0bc01f02293d66ade8ee708523ce2680cd010aca341a7a9c07d2c1638f613d826d1c793d260aa81149e8b038408a4f33a856377a795c5f300a608fc1104f258b561a72772c2f70795383e2f985f11b73371c05f8dde9b2f079c3cd83e5288a533268dc4d51b5501f603e884e94a716342c785f30be2365c05f8da2909f00146d984410852346ca158da280fb213c6dc807d14a6383c27d80050eda1dec3808ee51a7b13ec7898543088210a469e942b1db53c4e2c4858d0b1633ec784c52d19d13b962c4858b0b1e3c842a18cfb19ae3a662688f069c1f36e4427807d14a613ec0028e0f0dbe001430b8e9928563b7c70ac4251e0d383e2c4858d0b163cfc79485431a6714e42998ce49a5b34b437086df1cf534b679f86e51d0d294e0028a531de9316e699942b1da9294e21d8eee8baf16342c785f30be2383c05f8ed4889b16342c785f30be2382c05f8eac80fb36e442780050eda16343bd858f0e0201f47588ed31d7e1b7c2eb844d14a6150c75d84291d123ab42de841094a7382c75f81d30b1216343bd858b19d233ec52985010a62519c5728e4b0656055462d830b1cd511367698ebf0dbe17541f5858d0b16163c05f8ead0be234b42a18ebb07ea519c7448e4b089a19ec0fe8893115e1a741678dda9a5b074c2c4858d0ef6162c6748cfb14a6140429894671d122b942de8155064e52722ebc0051d7e1104696407d8ef6213c3b687011b7200142eb80392b2221043f48ee500fa1b8436f8e7b1c2a37cc11c888f059e37e472c4e15800a3bdc7098ee1085a350203ece1500f93bde2c6858f1c2602fc76f4ee5800a10d479f4ee180860554761c05d00f138562eb85ab0be617c454e80390b1a163cac8883d11421a643988e1b16b302fc7734a9d8b1a163c70e80bf1dd501f624d80390bae0f9c04b858d0b16385477f8f3f2b2220ec424807d0a020fd4a338e6503fa224c22684a5197111362c4858d0b1e113466e8ccf0aca14c45ac810b15393a262c6858b1d1101f62c6858b0b5a19ec03e8e891e51385601c85d72b2220f44508e150a01397607082b89c2b)) (q (ReplayFast.packedGroup 6 0x12ee05884d109755d9e0ef83a907c15bfe1a396feaecb0f0c3a5573182321b14b985759868a028aa09c7810ee61dfc3bc94bd282608041019758aec70c9c192812b28ad5d863b9877905625d66bac832a879b0d4cad5869707995d7e2768526aebb071ca01575b83fa3d4abacc1c7071d5d5e27884590aad5d560238114aea705bc1dd82a707155d4635d964eae9f07fc1018324ae9b18ccb21482986e20e940b28828ae9717dc30e56558cbe5952ba4d73d0b9d5d1e00a802301593d661a28f58ae8b13c4b3c574387221d2a7acc1e301e60ea47ac574189da5cfe2938523025a1052b9ec3f507e2148a349c20307ea1a4c2e7573b82460d74a4b573985a245dab9bd3dd0a511bc627694888ddb1bc43a986ecae6b022c1325733a71a4d2c20f9360ab0314fc65f5547aa8e5604abb55b9823256e225dc11d097502be38981670e7602bc0c755438236550a25dc4050d8e12ea9e6d2e925b2107c9674e1981b2367a3acc7890ada14f40f293cd0eb23862b98d4050dd55cbe1539426ae5b498c21c924eae5704bc1955729823a1452b71c76b0ef21c02a2ed45d0b3159a63c98bde9faf59a4b718fd723bd5c9e94d91cb21be0b448ba57258a622f3a8bdc05f09853f5e16882e522f5215e7d182cf1fad12ee42b84baae4714ec29f8d04acd759ac8e3572183d65982b8fc0f10a1159aeb3591a29b8b0a9c6e2571d838e0caab8dc119061d540e1d09502ae330e9cb5c57178d86145ab8ac7970b395b8eb3490e2a1f743ecb7154b9810a16e42db80a529714f0e1e08748a14f429c9e157139f3a468c21c91c6ae234eac9ba842327311ed63da8072ae1f14e4b86c4d12d715c2e01f9438ade75bcc810570989a6322ab83c6c506821bbab82c6bd0bd95c0e35e83fb0bd9211607481d8888f21142235701887e492ab7fc3a929995bf60978328915700fc107482b905622aab7dc031006e3df2b7cc3c91ff55bde8109399085a4d9ab7ac0871f895bce9a7842126cd5bc6927925708423f12b77d133059a4aaaab2c0e92d9552560ef83b1116d511e43a882e9363059c4d89564835b13345dd414986ea0c0a0a2c149035a051239fc571288e525439f56ed8dba18923e8c78d0fa1312619f8c48add72eb419d8b94add30d5455f56e780ca08c2b72ca8f175a0ce45ca472f85e61cbaaa1c1e32a85435616890d4ad13470cb4491d0adc746ec86e82d122e55b86a10832aadbf5a2421191b6ad3b5a748d4849120bd2b663c98ad8adb75b6cb6ed6dd087a10bc7cc56dda34610dc7ce56db9f3e470c21991a4991b320c64c84cd19195b660bd838eadaf01a4a2b56d5991a134464c56bf80ca5afab69c6430c8a2efab68cf9f087e4742b67c1e32d9b5b341f056b39f3a5acc8d156cd9bc21bba9e1d0292786400ab65c37705715b2613296c7801e005c03c56a783c614ec26896a6ad8b017402d832aad871e4c0f2853d0b395ac68c196b11f295b061ba9652ad7f0c6411856bd883a46bab5ad6b52d7a3e6420e8f9aad7b10ac21b91a0ad77053c29456b983ce5a9ab5bc085032e02b2b5acf9f234a10848d956b3884246bab58c4212309041e083859c908b211446056af86f6099ab56c6c72d57101428b56a981ba0452a66d4cd288a20e2b53c79b2ae620e2b52d5b109ed5a8e2b3844b27095a86087830695b314e456c859cad3f017c6b254b7a96e1672b4ec48f092e414ab4dc0e5056d5a665dd864917c15a5e02f8414ad2b2f841d78bacad272ec41dc8af8ad23035ca6d568f802e0992b46c08f04c93d4e1f68f52ac7314dcb1c55c38a5e570aac5c2032b1535d62ea8d74ab7314ecadc54678bb6519a71fc5331c7d34ee1678d3aa81b00eca06473f8f161cfaaebc1e12bad1f461cf87d0811b0f6c046490983c224220c8c565032118f62ec863c9ab700ec6ad4a9d85a22a72385c3d70e1558b61ea962caaef02c4abb554782d2551aab3c3ad29fd0c3601f830c86e30e941b8544f83be513aa23c1e12acd235639388d491970f9c46548398f3620e29ebc0b9288d385e2c593d695bf2b7c70b568b933e13444d45689887610948d9568784060804b42c3c507965a0e0b7838ea9fb012425094fca9571b64a5556818bee17e43c24e49846a0b047244d998bfa3662b3fc5e92c4159f62f49408861f1b14187567b89d659e60b8855aab7301c419e95b8acef019c2095675acea10cc213933eaceb402c20d9002ace7071c0df81a0ace318c423a566f8bfe1052b36c06303b1599eb3390ff058e4382b33c2df059245dab32c1eb016a0762807d66d201e599c2169664a01f59b48079001084a4012b36d66f2cce59b4b32566fa01e3ffab36d667087e4cf2b32d6652699599e2199666acd7107c21891aea5374a6c16682e525494a6e89782cf21f943ee87d82cf059a449a87dd0fb05ca4a6ab34d669256e0b948805669859e0b3489f5667887210849b25665887e109c9a0500fa01e407c20f9008a01f10c420d900ea9bb526c118812129b9598e34682b8acc3163c05c81d8acbf078c0a149098aca1662483c9071212173ab2ec6dd279232b429e8ac6ac2714bcb09565b8902150c6a3857d2cb321f44325657948a14c452d42e7853e0b9ab2ac65b0b9d55060f0879b2a81594e0438266ac9f1dac3b98744ac9b1e743804c2183de235caef858b1841592e0f580a92355) (q (ReplayFast.packedGroup 6 0x4552c29d191212609b4920545584f65152c28d0291f6608e47cf584f84ea09f48ae580b84ea60d2c04d84f3015515611b9808a0ef41dc8b2827520b1487690e9455204106b65e281ad17b1613e13a827b1f2561365dc84d51765612e93690cb04da474a915c49708fa42d2900d2012456477411b9032a40348047d282391f714806122920098cf4b947f2843f25e52cbe5978c66b0930eb45825847a9ea19aac22cbab075a2c0ac21c1ef01a519be337950ab083326c19f8c46b07f2eac5c9833b17b53f2e2128fcab07b134c26e8bc29c7f078c71f466fa9ea19bac1dcfb51f4208e48175839a0ba08dc83458379eca08e47bd5835a0ba08fc8245833a3ae08fc8a85831950a2ef41a98ba4a403455411f91dc9f6f0c1c18983049f5748047d58fa31f2208f47ca4fab9f56090c11a8fb69f573eac7f45201a402091c11d824122a548069009147047e463a900c245046e4802c17c60128ad3eae11c8faab05b480c13791e4b05719fc34f58299f9608e47d458278cfa1a7ac12d8251ff23e5c11c8facb04b60948cd823f2291609611b824524115f6e30997daa3fb3f948c5823723f9608e2698bc2afff0e5cbff5821add62f7abc0d781303f135c26e8a20af03286c26c8a56ad6759d4bc096b2b03b406c8e18237242d5e0621e842f08463ffa759ceb32f016066c0a9818b0372f64a538bacb02b606cc0a8f9cb03708ec120914cb03347ec8c482371fc5605e1b482eb2e55566eb96959ab02b08d47d85813a59e3f8c21c92e8b023604429c853b15216046546853f17b5603e30b861519856036c06823f048a450ac06d169046e47bab96d72d047e09148a6572da38e08dc90d5253a4a63f047e584311f89494eb96843f24a54c269848ff91fde10c47f95309a61210fc21c9304a6134c242199322b0173d9c1378f62b01309bc831580784da49d26c6cf7d1b1a3e9283bc26f20ed60169d5938f087e40aa2e9c5df0ba64742c01d0e1026e462ac00d3d902bd5f9e135932e8bbb177c10741618bba0582633cc6716795e467de826f1f2948de91b826f2305015602a8053242133866709790ade70d4c56553b78f2e4edab78d7e709b213746404f198f323c64a7f56b3ade25bcc13796b298cf0e8463357ff82ca1f4a971d09308fe4b8abfed30d263e109499657fba79a10c421292ccaf235e84bc857f9a13a4934136919cafb71e54bed83e4afef1dac2cf4c638742318a598c3ad072a2cc2bfac013004202b2bf9d7150c224edabf8c1e703c6243ab84c1670aca58eab6ad6d509ba5c22bf7d3e10fbe223abf6c79907c95fae19d8353155119be3cc866e8283078c0a04c5d98ba0ce457457e9aae65102929c43324a5490e9218fbf08664912a7dc79729f55f9e64184d719315f960f394458f361674a22958c965f0eb41ca8b2e8cd71e6433557e38d621c0abf0c6b10e095f7e22c84c2afbb1e6433594f52a155d2605080a727b552de0df81cf01a54d26308866a99c35e840f181df14ed31ee63d839907622cba63dcc7b072e2dc2076c0ed0a0d33766708d0509a633729a3c6f12e9142863c9852f296e584a466d0a1268e233424f849b2691429e29f90a6afb7378437657d980ae088a1cfc113034d0e761ce839f16855f5eb9b8adcafab100c1b757d385be44babe8d2e90dbe4bb2be7d2e527221b849c65767868e5d9a59dc56316755f360f3859caf97042418357c98d8a0cecb6657c7881a01aabe2c1df07525b32be1cf9f084e46cabe0c0e30a015e3ebc784d109ae284a820d0e1006e4102b65d2db25e6107c96852b189ba134c56a48458f021dfc3bc832b03b25b2c3c0877f01ca211289cd13923ae0b349584107820e1112891c03f0076448abdfc79507c15ef659e8c67074a3272bddc56518fd5ee695282c723955ede8ca9287059e4c9abdac5ff08315ece87282d122f95ec634482b6af5f02e426157ad8f261e5464c57ab8aca3252bd4c4cf16a95b363ca96ccad9f1e54b6757a789de149abd2ccc50ae22d329b0d3612f475e8c21f842520155e8e814842726d94d8680d9361085a4e32bd0c1e703c2079453756efadde4742bcfce5f0a095e7658c8b1b0ac62c82bcdd79b086a11047f7579ba61210dc7fc5675acea406c9a5842126c15e6680d934b08724e32bcbd4ab15b933fe2b28cfeaf2b17fc20855b7952e29bc1db8ac2992f2d0c2b28c96ab0356045654addab6e2b72b9bd73d2e6d4ef6bca93bd01460d4c47957959336282c1a688feaf270e4c1d483ab16695e4655e81dd16795dd63449774991b3234bc88a5c991b14e46464b618a5a2d82bc8c52d148d32362998a4099173234bc88c8b099e3202bc8c4d509b631f2bc7ca1f099628c2bc6c5730ad632d2ac7c1df07525d9cac7818caf1718c42385789810a020c0ec578781d20ddc159578580c61052bc1c63304c95e065ed852d179d5aeeb4b96baaeff023c0ec4cf38a7214b4679577da75e0b6c8e9577b832602b2bbcc3f507de1402bbbc00d002e02b2bbac6930a0d4f0e35d93c2aee7280c4f984cd13ed53361a9853d0ade5332bb8c01708295dbe07981dd0f121a5cb9855d78ada158c60d54078aca059ca03545d8ae25174aeb576d8c66098a438c87110695016a0286eea6fb133c225937caed7084caed485989a2101442c859caa1317dc310485990b25422bb4c01b0829) (ReplayFast.packedGroup 6 0x3bf431584511096217642e84de90bf161c2c0885f09bd35366a68dc11e96217c79e85870b0210ec2118f571dd217a4c5f4f4b8b06160443f8f4b030e15dac62c5830b0a036427258b3909221e26a6d8b51da263147ab8f3d0bd2012cc5984231a9a3ba427d98c2b18b10ec79e40e381c600a2c61c5fb2c3e017c311807931831b34a4458bf89be62f63339898b17710ec7ab58b9b1663532c5bc48f1eb962d62178f3cb16710f479e42a38d020a8abf4c075292d115e3158456aedb1e5c1e95627aeda589c3f757b387b21b3c3c257078a7e5c1a3f0c0930fc15d5e28e9660aa7701a4a9d571783e21682b84c3c10e9955ae30d86190b9d54ee3038414a9d31b5429454c786fa55aaa48c5bb0b66188a5adc40519b11a3e2028b5a8d171a3c3458784a78f17f411852b98d0a1a0c3c252338e425d5a8b6c71f071d45061d793d0a20702c4a634e7b87625c2273bce7b1cee076287ad45b105e0f72876c79903ce1374bf450d58d961b242e7508186be1892830c35d2a7541363668700a08f20c4a20503b823614dcb8b47538ea60f9270bc79d0e8919c63af8670934b0d4ca2045478ca60f542c18831106a20b4437962d112e151c28a49958f3e18340f5865927ae02e43f78e1700be62cc14c93c7292253a422d8c352c4e19e425683c10bf601142f4961f0c4601e4a9086cd0d5e042c9a3885b056640e44d4897513322654a8a89a4a07340ec82397b320c209d481c82d12099418686a9158a08f41848f0827522d940ee81d9081059a411c8a0827521e94206840923304ea4ae281dc2cf05ca440c81d827521d94f1e32c879f0cf202e4c5993d71c2e017c1f886590fde163c3cf85fb2c3e62d49e398b70bce188c366940b119251cc38e802108e54f1e021807902a205ac2e393c6b16f07ac0d087450e364f1ac5ac7770e8a179c3578622b167033470bc0b90cb21fbc9eb858f03d6034cb258e170b1e1964c5a879f0cf21e7cb3e98b29c2f1df430198b7278e512c0ec98af1c2d62de3b8879f0b6619e431186f30e8962d63cf88c90f0a1c74a2558b3812e1ddc03f819d0e9549f693e92f7059e462ac58c205050562be28e8067082d62b63668528af2b1044bca98ab8c061e12c54d4850341629e70b871d09fa1d12c52c6111711628e0ff8296b14355a41954e078a16381c281589f87e60fbc25157698b825da2c4ec3f50a055fce36185332d555f6e139919aadc3099c14b55ab86a25f6a75cc3ab0f1e3ae4ad555a38d5e1d32ab9c7670cf1542e3c884dd2fe5216e09794ab282a5b5cb7048058d761d32143c6af2c9906d63ca81e7288214e4ab941af82460daa0d5c39504a61e6432881ab050e06bc0da95a2835720043ff8823105a0dcc0d5950a8973540425c885b100952bea57958cb137385400240fd83e2577207bc0fd000603dac4cc5fb0c415ef69d6842d26e12bde1cc8af6955b0d3c19b8aac97372be45d883a5173531ee63d97bc99431e5c3c68ca0b12f33e4683856b16d962565e8989397ba15ac58158918c2a19b2c47d3d91841622e967843525d15d7e368975eaf5b1e44bd6571b86825c6a31ec0310c795d163909744aff71c74a9746f18da21bc2b7ec6d92df95b5e30396d68c4f0efc31353ed87e24fb23eec1fd0fb9366e2c78d9a987b4ee461e558387b6560aaabd3b92aad4f36c4597fb2799623633186590535622e97292f308624b42c2ad855311a622c642588d866e0d44629588b867e310a9dbd3b72e295feebfd842f25a96226087850ab10f621c121823d229d621e8e882352445422624b847d211160c6907823523495c46c1898872e223212c43c35106aa2ada8fdd2e923f608e48c45885b10a621c24784972109621e845849d259d621697592d70922424a9c0c27b22b512169aa90c7090a4e02af4c1712bd1620e8ff92f904724632b88c34f159d0046008801900f1595e83b984f0876108cb8891b704de496a48ad8832cae2452c41d883121e14dc51f58838a7a14bc4835881a0965fe2c3fc5f730e317a4310585f8996613ea8f985f218209b48e446918e2e1a428afc4db099e28ba838d07104f609d48af5071a0e209bc8295051849a1fcc418504ba0964142c03c27b22d14efe8ee9807219d412e13e827304f2412a828d36520a209bc837536584f6613a653cca7267a10a49a64ca7886a10749b244cbb0e24efc26584d1194d61f6009801b00f161ee9968431260d61e602f966eb0ef107421a842f26c961d65ed8bcb0a6e2a32c39d1c3217609b492f5871a77e132c65e586f89b22f62b03d6070d41132e9df84d70996336aa7bc14729ee0f72c36c05d305d61ae0e3855ab0d30244c26c55302f92a6e1369244813b061c07d8009013906b60d6984d09b62a6ac33cc67302610bc21e8fdeb09760446335077a0ee612ac2dd85b30a561960f78158b0c7185cbe4586186a22baac05d80b2401617ea8f9264b083610462fc33706a2317ac1dcc910a66326ac19d83b3066091411b92288c0318041165847b08e5fb2623cc47067a2af2b92d725152214bc54457258a7a5c92c2ed18f04de48fac2dd15b04ea413aa8fd85904de547ac2cd05704ea458ac05d80928aa602cc06585784ee41f25c8ca85174a0ce45c85855977a2e9419d8b90a407480c8c898551f49480e9019855046a3ee2901cfeb046e480ac2ac2410476))))) (q (q (q (ReplayFast.packedGroup 6 0x14846d8885d8da25cfa28dc46910ba032c36a85fb1e62146c21e8d452c420114ac381c7187936c62c0858700c628c45178585199611a406584150e42173cb4b800d0a4234ac2008d6d88be155a290c4eb08d1018e234852109d6018a425c84b1d7a106c76e484b884610bc755440f8cb25422031c46910961164bd780630a3617ecb0f8d2a80c711a442584592f5e2174065840f1e6217ec031440f88d2212c22c843d135e11a442584590b0a160451f852110ba032c2078063882e018c6b6440f87ea197c2fd840f0fde351405e80452aa9212e2c28581147e14841fa885d01963d0c6568db109b216ec2de865f0bf63704676452188d2217406585850b0214845208a3f109611642328f43195a12f426c8ced1b6216f42fd8dc19eba3cc428d8add281258849af4db18196105cb0f800d080234ae6958ebd086634fa695c43d085e34aa6b6d4b30fdd212e4da84688a4311a46fb85210ef21dcc25e95ed0a4d14866fb840b07e211a40658db1039e1fbc22c85210e42004c20085008a4311a46d881cf0fde116442e80cb0a423cc428d9621087a3512290cdf71b6214842bf81d10f0a11a40e787ef08ce11640928129081a102c1f894151d8a00a406581250afe07443c2884b28125884a5b484b9d8a032c2bf8581109651cc3d186ff2de235b46278acb28d20ce4742484b90ba032c42581b30b0218743cf8d6d19823204ac08c4f1e6e1cccbe48cbe9adb37046b64ec58196160400997811436243c20087a314b6370429f8ebc9b6337dc20583f108d2032c29387710da2157c3f7846508b2173c00984010a3637dc20580cb0a4e1b34311455f839212fc2af44698b0e160c2c08ec519a611a405c8db088d31604762858308d21614672858719a637dc205885d01961de43b586592cb218843804db18b023b142c184690b0a33942c38cd31bee102c6d88a4d149e217406587ef2e96149c3b486d10d9a173c22d8cb509b23d5c67c574b8b0616045278a4d0b0a33942c38cd308161c642bf81d1024a1484a398ae30f0a33ec29f879f0c3a3cc26fbc5250a46073c3bc84c69b63212c2348ec50b06160467e858519ca505462c885d1b6233ec34b8c331bee1412b2cc5830b0233ec2c38cd30b0a33943bc865929125d2c571853f1e613c7e0f591aa9bef160c2c080f1021e2b8c1a08df69b6311a46d88ef381e214126d8c4690b0616042c28ec519ca1b342938a4d0b0e334c52780cb1b623bcc78f85052852012c22e93dc9e3f160c2c085851d8a33942c38cd308d21b34291840b0a4e073c06587ef0ed61964310904c9de716047628583085e10f4234858519ca1b34a448527025a141cb2c8d2a9b633b142c1858108d2161467286cd2912149c0968a4d0b0e334c52780cb10963c7c6d884e310ca21347798ebd086634fcb2cc04300f13bce2c3858328520ff423b93dd00f611742298ef29d8b160c2c296591d8a369c6744ec58b0a160cb2c8c8f08d22174b8b850515b603c4762565988d25964bc2c527037e1682aadd55b07c159663b4859e9eaf188c33c4ec586a637de29f8f5688d35684234451b90ba3cc42178ec488d3161c2c1858119a602e4bc285830b02161467296590a36161c669840b081a29341fa885d019615fc3f798b5196a1f8426c8cf9053262cc2e7863508d213bc0148dc11ada5024b1081d529022f44b6b8f511a8a51546fb4dc1885e37026b6cebd1d9610f424b8d2b008235b2c5ac5870b06160466997850fde16146729659081629341fa80cb08b613b42e758b38b0616042c284ed19c95e162c185810b0a3394526858719a60fd40659784acb316042c18a4d0b0e334c2c28ce507ea032cb2c84c72f0b13b4b2a56598b02160c2c380b919a5574622d85ce935f13042618773135d26d62ab85590ee626d2a78c17b29e152ce2c28581147e161c665858319ca29043b9965509e2155a390c7210e4a173aa02c6590fdd3b06760848f1e8d3d763d1956b0cf13d5e3b081b303721d5ca024ee39dc6106c7624f4b8172131a7a1c5870b0a16046568ccb09b24f5c6764d138afe17ec3018d130f093cb63bc84bd0a553c8e14596d690bb10ec791885d09263cb243dc4a1080121764258f230cd2161c2c08f2d0ba2217443d485f85ba35d2065c84b019617a442f8f511e4710ec79b485f8bd216c442f8f31087a108c6a28ee32c3e0fec2c185811e963c8c2758f4309261cc465a954b19753d2e7a58f4288a31144c5985d090bf19a421d8f2d0926174443f885e9e97124c6884f3d8f4619e277ec7a320993ba602f80789da312fcbc240cb8196212a6ecc4931d95032e0658dd91be310c42178f309bb3032c6c0cec508763af2271c67d0b0616142714d118b06161433e85d12cb2138a2e8c5830b023ba2065c0cb1bb23b2c75e843d1a5609ec0668d6c81971744219842f0836370479b8d3f1dba37c4b4f803f1da23c7ca1c805f107621242288ef3097e34442dc85b70afe09ec6c080410112032cae84ed18b06161433e8ed107f13ba639885749da352cc2714dc1891e3cda425c84b1b823b442f498bb1e793b464258477316a3b44b1098b89b8362dc7684083810602243f744518b0e160c31584509b1f090c6ad484b909662d4768484bb172212c79e4d4da7ce6312425cd4d1b1e3d742c385830b0210ec2118f571dd217a4b3f98bd0942) (ReplayFast.packedGroup 6 0x1a942e7447987b619843c2440b85fa0be40ad41b985e6509a0d9c5fb0821018e23e806308f206cc2d081bd09f213d20d9c5870372160c23e8c8900c61a543ae81b30eae5c5c387859f15a62d4c3d287a70f42335c66a840b19b113d62ad87670b3d12fe0bc851a88fb11e42c081b90b0e14845188a2f0b0a332c2c18cd309d611f4b109409296e36ecab8447d89d60ff427a8c3d0daa071cac34479837234ac42e969f10950f3609281e902b10c3e6e0873883730f343b4830f03721d9c275986b2b0d0c3e0dc83cd185216142c095a10a4228fc52081b908f20f3460984650b9e37c4676879f079a56842c28581195a06e43b3806308fa0c3cb3c447d80c656842c28581195a06e423e830f2bc911f62c095a118f616145af8e0319e1102e1a983b1097e5464bdf430f89f235120dcc3cd0ed2018c23e86dd03720c3c3d3840b0abe189442e440bae2e3782187c5810b060f3423e81b90a4229342c28ce50dba1da4031830f15c650c4a44840b09f24d1ca48885c861f16042c1835517a106e6341847d079a160c2c08687037233f43cf8c93097e33e20dcc47d0dd2231441b88b9102e1a0c1e687670b0606cc0dc858119260c3cbdf468788fa1ba446088a70d060f3403186950ec61d742c181b303721d5c2c08687269233e2343c79f19fa1a1c64946e980c61a543b087570dd610ec37446878ece22e445d88c5102e22c441b8739061f57d41c883b1073230cc5b28c75278a5d4c14e830f18b11a0e23e83cd0ec6160c0d985850f4e1a0c6478ce7097e1844c234683879a1e9c23e86dd0ed2018c290855f10962174205861c8abf13e4bc244bf80c61a543b081b30eae19a46b6447d879a12fc2af847c897f0f3425f84790ed6160c2c08a4f149a33ec3d18cf90a42136465a80b91a7e57443f7455f8b061e9464a971715ca0d3c5ea44bf8b0616142c08ce50f4a33a223ed5a1079a1dbc3b5876700c6160c2bf858119f6502c37d8e7f087639e223cc3cd08fa1e9c3d28479097e5c5c2c285830b6a16f456d85850b06339c674861d0a7e184479844bf879a11f403186870ed25e1223ec47900c61a1c2e585c9079a1dac3b485830b0a1604672847d0a4e5054a4481c7037e073c62c8ae30fde11749ee86ab0d521a940558c3319fa33ec5b2834d0a7e5dba23ec58108f2160c1e6876b0b6a170c65a84d919f202e43f78473001e100433b885c88f3018c34383cd0ed61d9c23c84592bca156cb3c81bd038e168403186a90d5616142c0975f19e232b45af8c2d0ae60edc1e38ea088f313042af87ee879b11e42cf80630b0615fc2c084bf149e29341e6847d081612f434185210b9e18d422d8cb509b2351467c94092c4250fc0ea940b29211486290806288fb11e4031847d0d0e37da23ec59f097e160c2c0847d149a293cb2a8f4a88fb018c2f585e71a5d0f362cf84bf0b06160423c80630ec21d5c23e86ab0d521a943788c3319fa33ec571853f079a324a23ec59f097e11f42c08583149a293cb2a868488fb018c2c185810bd611f42518cb48d0b02e43f744bf88f212fc27589b4897f02e422c846508f2167c03185811a7e12fc3428d0d002616e450d84011a8934361f980630b9e14862f58520897f15fc03184791a1a34fc23283f31a26173c2f584be9a27116400985b9080212fa686c6870ab6071c0e58f2d257112fe23c806309d6156c0e38f2d097e14862f3885c897f11e46a2852088f3167c03185830afe16142c08ce5148228fc23c8cf10d521c7435c9655180611942e784bf098e180c6898785086258a468644bf8b0216142cf8a41147e018c23c8cf10d721aa42c18ce50e3a59546018459097e3d0a23cc59f0b0216142c18ce500c611e422c89b509f2128a23cc59f0b0a16042c18ce500c632b468a89b509f211e268ac59f0b0216146c08e8519da32b43208df1147e29042c18ce500c615fc23284bd1a8a34542f592b90b9d3a162c0858519da32b405c86410b06339403184c70ee635147a384f90ae659e45af4df18b0616042c28ce51be2116426c8cac9be3160c2c0858519ca018c4da89af09f217ec42e4d818b3e16042c28a3f0b0633940318df116be05c4745811303d6068474280630cb236042cf85850b0232b4a048d449d17290451f86591b025d140b88e8b0e5a1afc30c943e9d171c842e784650ab93a1605595569be3167c1dc8df11c07380c2c285810b0633940318ea10ae632b422c89b509f23a6c2178e8a9be316042c280630b3e160c67295e50eaa13e46a28cac9bc3160c2c28c8f06a62b6a6ecc17b0e520e2a6e0c8d1106e4f426d8c5fb2c3d36062f386789adb0f946f086e89a8b3b042468dd89a7f197c20584c69a5f3b8c21884251d5521766f88d808d074ae434386828a43131c20587ef08ca11641f980630afe1604697885d0b9e1484341c68303a2149a42ec58110b934be1f9868710ba173a23ec0630bd611e623e8ef908f23b2a252c0cd094921762cf8a1a8a431c843c287ef0da211942e7447d88fa123c7574063ab42018a28dc175005111a63ce80cb86be1c12031c4690196161c2c2858100c6332c5178a310a36212c290885d2c4213ac36a84f58e4213d46b685ce90bb2174211843d1a5d217676e84271a7d14862c0858700c6146c2c28ccb2b5e11a227ac4f510b9146e2c0858700c628bc2c28ccb0a36)) (q (ReplayFast.packedGroup 6 0xfbc1f896748fa3078c3ca8bfe8907158c24147a58ee21d9c38247898f3a5f822d1c5f52fb112e62b0954687a7008c2e28265291d076e013801d00460fbc00a83f303da076c2518c8e83db0fc41f997ae83b7076c507910503da11dcbb989f71406076c507928f12fa158422595772a8e215442989d910ea22141e9892d291e094425c43d391521d441e941ed83b6552c50741db9ad607b40ed892d015219244f941ed83da076c9d9892c83db07b450189f30b46281c0ed892d215227fc1f98a5526f627da2d1c1ed1406076c49690a913fe158c9ca83f107e613544a241edb13e076c49690a913fe27cc2b381ed07e20fcc9ff95930ed6281c260864126e627dc9ca84b12709076e44d928f12fa0f5485585a314164cec3c4899b0f4a280c0ed87d111a6208caec47d18b06161c4ff8beb13ed076e3e881db0f4a168450147d191360fd41f989d929e227fc0b385a314161e2499d928f12fa0f544cd85830eca1e9450187d10fb226fc4fd811b2e2e23fa4dfc11726b9226e1f983f50e2a435a3d2c99b0b46282c3c4933b251e25f41ea83f307ea16040f085710f4a1664442888d11360f4486b499ba51e25f41f883f30c9a194c26089f68f4b14bc29e89fb22fe23fa2d1c7d10b46280c3c687a513fe49c488e89fb251e25f41ea94070236047447f89bf0d9e534483047d1a51e25f41f883f3016225123d2c5a314060fbc1f883f307ea53c42ab93b90ee6072426489f70f4a1adc28047a593b20e942b8817f0e5a0fc41f9899b078e1f4498784b12635168e0bf87a50b464d1a855c9f302fe0fbc1f99747119929561f883f321552516bd789f6926f24dc52a8944a51f4a3c01183ef002a0fccc4f89f3015a2332947c29926fa283c5038643219e27dc1f983f5251e53c49c189fea51f283c503864f13b20e8c9d989f3099e51e4947537d87e65fec4ff90cf13ee0a6450393b313e619149be53b387de0fcc05484aaa7070fcc6b580a92d4627ca6b5c3ef07e612ac46689f29a8b35ac6a2535d87e20fd42925349b06a0914c1c52b5939a0dbc52051dba3b60b3495a4a65a69229743cb8a64a6931e443c98a58a4ab17242db83ef07ea140c92a850094ab29545315347804e0fbc00a83f50a06140435b811494ab159452a5179a3b645e4162918c926f24dc2b58571149d24de49d8563126d4cee1f883f50d8a1b0c4df836f13f54ace0898508a51f42a44ff527187ea14e429d852d141623fcc6089faa4ab044c35f522b8a02140c35d8114a35314e4a85517f87e20fd489dc1250a494476366973ca20b43e44ff47a18f42168a87fc6af2ef143e61f983f51105433e33190cea1af276438994f113fd433e1f883f3018613223a7d0cf0e9e4762867c26b04f249c2855c659098142a60b893b890bb0a9c42e507d85c245da4abc94d074e255a838d13b25660b449d9505f86ba54320a4c149060d3d760f495a89eaf0ec41ce4f47873a5e4cb0c4f4386b65cba79bc1252c793cd688e919d05ca4cea798cf3105c23512798cf3121ce0b2c86b4f3185920b8c8bf4f2f970e14ec53e4f2d8a7e14e454f454b82ca152a786c2a706d53be630186d92c3d3b8e0a881a0820f1e5c3088539020d2e162b08b849dbb01dcc474ecb812211d2764c6030d9a587a762c4d1186d2e3e32c987886670d141998b8e9d830d345c04ebda26e438416790fe9d5f16ccb0d4eab825237c2750c6cd2f4d3a6e3bc876b0e113a2e8e886e123a91ec608d8531028e1ec42894e8996062c1c29e8a6c9d0b5c94c3a43678d9a1b641b34e7f833a5d5224ec49d219e127485f849d091e42a273cc0b9016611c271ad18f0dbe464a701c6592f6937de05c94049be31b3429343d383c215941e9454b8e2e152a6f7c33f17f1378609196e69baf1b64b954dc1812618e41324d8186da0f226bfc04300ba3b84a608079299e188a6b6c7c301ed35ae16782e105ca43e26a2cd45059a0b7c9474d45a23e0b1c8824d438d9e41824d8c56b1361152e0f085652eda56542a54d2f84c202f4b134d159e6a34546f74d2b8d5e1d121ced6152f260e745944d1584f609bc6bf961d1c69344e2de85b50c453436857841b214933e604b84a899d31634abc4ce78d1a0aea0bac17509e6156266cc29128ad2b561bb82ba958b07ac0d140e38086038a338c791106220cc45e88a70ce21bba551caa315d22b2c2678ad495472b145514cd7838607440ac4cd38f1e059c2b587d285571b4c194832b05560daa665c22d045616ecb474c9584c2022cbbf4c938a761672647c9f313e200a2481c903120200a2644cc892eb22b3a644c34706a62a6263ac14503c6549a151c0db054531ce06d8d3a893b31cc248849d273131ce9ae84972699316682f826b20f930f61d7839518e5304e3218e1e96a7124424e91c895df518c24b848f21492b8e1a896e895b72bbc1a78c9e95a70a5c14d447f88fe48ac9bc848b217511fe9c790cb08fe4e0a4dac5c10b72187a460c5b1082d22ee2dd85b30c3922e610098a290bb1b3c193484b85520c8a3b1d07124aa46a413690aa8ec308e4a06475d9bae35ac6eb827b1d911d5e1eb83d905da0aca234c6b108d11ba62c6858f03651a1e2fe86208d073a2428045a79e1a3cbc21e84231a85157e2f185a7304d148633e84e881df05d4077451b951e2c140798b8889eb1b34291447d8d66) (q (ReplayFast.packedGroup 6 0x23fe1a483550145233e05787d890b321642e485b70d7e5de2463c571294d21d6085850890b30fbc1fa83a5021e140a414c4d114aa28ea412c65310b1205630b89668b9b078c0ed45c587e20fd436186c52569120e1dd8c40874b02bc3ec8371803a005403c42f5874a5322173c0af057f01b43ec422386a6076a057c3f107ea02bcb9e85250ed206fc9ff85cc815f0fbc1fa822305ea02bc2e280fd12761404281848321fe1a5407889ab14c60edc1738937149e0afc3ea88cf0466076a15fc2bf03b50b9e05782230b8a03f487f8a6305ea24ec24189ab076e0fd41f7850301e2140434a85c9004e0fcca7889e7057242e44e6829f06e2209440a82e70662259a0f8c3312ed502be29682f504460fbc1f983f512661404281869501e2043c4d181f1148207842e286af149615c43c683b7015e28f4a7889e115e220a485c829f138d17161118c8d03e30fd41f78503021e14042e485b703e25774ab686be85eb088c112c3ef07ea042c28142238446089452082f52aa253ac92a42f5844608940ed85c50b7e16dc2e48907004e0fbc00a83f307ea24cc2808503268e045452386bb05f60bf417a835314960ec495d92bd24f24b148c082a12581089611293470a6a14cc48b4225844a23fc242d55124a908960ed90a907de0fcc1fa850129d6121434a86af1222293c4d58a630e263ae443a84a3143d088e1f783f50b22140434a82230a62231c9a386af0d6e42a448d88f3044a076c767834311d9088e1fa83ef0a021a542e485b70b8a16fc483853d148e4d1c35786b72152292c4d18a3d0ac6088a486c3ef07e2033480748ff922214dc52e48c78a5e14c448b489b8762334a435c1c702b52046a46838e89070fbc1fa8482900f10ec9a043d5879e0f5494789888fdb293ca7889e68f6f193c3288a31219e26222e6d11d0b9a14ec29f8a5c8b9b45fc88e89110a72245a255d45b105e5632111c22303b5121608986b718d5120e35b89f689030eb4bdf446f8f1e0f7a15fc1df02ce063a119c7130f1e1cea112c90d0a62293a111c5c90b6e17142df8907147a292c3898eb8841b458482a82752371082e13d919680af015c3ec802707de00541fa8223041608341128502841b1b741069254844b0bec7a4420d8fb20fbc1fa95510a060cb434a83f107ea03c417d8155135623cc3c981e52e6258e44c9836f1345082e11180570dba0a743ec85c9004e16dc01185c507de00541fa82bd0d7e1cb42818155022a05fc3138267044a082c163820d0fda067483b422587de0fcc1fa91a5237e11bc8e6422380ae008c2e283ef002a0fcc1128223068e0afc16182c1251e465c8708265113641da111c22509020fbc1f9934526aa0fd49a988ff07e24cfc02b801d0b7e351c43585030f6e204411182a3241e0c2419d928f0465120601185c507e60fd424191bf239a473c24080db0d02150c274886b10ca204442682a50c5e0db4133916489071f641f783f50b9a140c4038485090609dc06683f307ea431415090b4890b008c1f7801507e6226c24284ab1339226e0ce84a30159201e3ec93a704f6201a404c277100d17363ec880905fa120c13b85cd100f033486345cd8b9a1f641fa82a1019a43122e6c7d907e6033485a42a1807e17941504483807e17941f983f50b9908961f7880680af0fbc02b82252ef2120c403d18b25a2179401f889a89071f641f783f509060bec281448387de0fd4051911d0a061abc4d180f102aa26dc9a388f3215253ac4d3848313550896112820d0416015c1f783f51012226c403850091370fbc1f983f525a24bbc97082a125e120261f7989c900f0af4112820b058e08343f687d902aa34c449683608fdb0fbc1f983f5260e1736994931926560a8624082a11a8d11beb2d91ce844b0fd48e683f3237e0fbc11291a480af0fbc1f983f500ae0b048d291bf239a08968e7889b1a8e11bc8e9405780ae008c2e282650fd9015e2e68807053a0fc41fa8285219e4a3c19b88c7138625bc11a91cd23660a8c02b85f510124f94112496f87e20fcc90a92130962485a463c32d297627ec4634807a9a20a2c3f6c96f0fb117364cd87d90b9a201c3f694d1051625be066907691571794455480793fe25ba2e6c80706120c2c2e6922712de1adc4a647ed87ea453c91085e505461fb4455499b87de266c184830b0b9a483a4cdc8ff053a1f6400e801512de254485c807891ff0fbc8d2801d0486281cc184807803a0fbc162899b11fe17341848a03100e4694503d3571b3249441379358940700741fa91cd273e3664934826f2741201e2f0867f100d23fe47f82c50cfe0fbc1fa98310bc2280c1858235239a201e40382a294070fbcc1883f12426106c90b48ff858a19fc34a832d053a25bc4a68707060627fc47f85e11406453cb0488aa94071f642db85bf1afd23fe1f783f107e64cfc9a2920f29a2433c47f49ff865a0a74108830b12a227ee367832493371a54196860b0e0e0fbc1f8896f0486266c8d249f7821e141a4f9c16f070d2766b99841b08624db24dfca17080a284a4cdd1b3083e4742111c0570bea088c184830b08aa4a4a4bec29929a1251696d841b25c921d65318567149d12267ab8f46890b121443a934509124292496c01d002a0d7403c48ff92ba12c49a5489b87e60fd48df8543239921d6240849b216921563c6945c8fb3) (ReplayFast.packedGroup 6 0x45e22e4c2030b8b043c18145bf8ae21e3446882030762513c41a87d505ea03c4181869504661cec4c2871512f205160bd814485eb0ec42b881e105ea39ecb1d8979130a058c0a2444baa96261c3cf898b0896251a2dbc20304020ef4a61444b8e3a1dac3ce898d0896260422c8c028a57197414b444b8c26112a288c6af2e110abe157838e897700546dd80a52b0912de331978a86e705a438b837305021ff441344a58eea56a2225c1e709aa193c01143f5847e09148a743f38a62241a1f8c28b05350fbe55086431549076e3658608836f59d40ed81b7085e107480443d387562d42174c0150e461c9cab542e787960e1a0f6c1ed085610f49b141eda03a108c80641db836e3ffc2119000836f10ac21e84372679051e84b9321030e44520a2c20304021ca41c740af8ae21cf2011c79928a1005601180af0fb200541f783f3028a433c94780d1019a577423f84a7143e284c26a844a828b58fc00a401da3161fac97a4015803a005417381b703b60fc49eb82990c1a05144e68147138505160f68213028907b64c48983028f13442254145828e05144c4414787de0fcc225978f094a233a0a2c145004602bc1f883f51462440c40187cb1032576c52098c10d9a14ac488811703c6051a00ec01d03b6008c0f680fd14b107b61f883f307a6112a00ec1b7139e0b9c0a28023015e244c08c81db03c6051c88e81ed0f8e290c51a886d2d5900560db896b12a20a644a480af003a005417483f127ae25743298023015e0fd4c60860d12c212ec4b344818ca612ea225c145015e088a1ead82d228d06de00a81b7015e007417442238f36088a1d2d7911fd506de0118d4312fa008c1ae83f1028a02bc2db83ef0b7e1884b654145874a05140db81db004618344b38337139a25f46a142e980f21f620a2c1b7028a076c0f380af07de0fcca2284d109ae29542518a12828b0f540ed82e9065a008c1c883ad074e0e540a2833711da255c48f86b12f9505161ea82e908961c7c0a288eb11e65d4c47b414587aa0cb401184811326248c6a18145291d120635896a08897008c47d8997137624a43588d4302123eda1eac1db03ce0ba41968023015e0f544b9891b10520d0c19b9445136e27541ca812310ba27ba1eac1db03ce02bc1f883f3075e5114a5384d10ae2158cbd78931215228b20dbc48108960f540db8a6287ab12042db85bf0c4212dc0dbc3d50b6e16fc3108023003a0fbc00a83f107e60fd4bd7900f036e01e4486966b31822334253827704f226fc85944b783b60cb4011896706860cdc4d589cd0d9e0afa240c5b70b7e1884240444b8b6e16fc31081db075e0f542258481804600741f7801507e203f4499444b83b61e3c2db85bf0c420f3c174802307e20fd44b3891114b2630430a87b70c8629049d1866b1ea24dd445185110fd90f560ed80af07e20fcc0f3944507a75ebc0db437183ce0dc21c9c79d0b3d0ba617488ce86e31374a2242e982660dc215fc79d2fc50a7e3678328844b1e342cc41458516534202bc1e32fd9009e13793a68047008c0138a5d044a008c0a2891703ca02bc0ed879b2f9a015ca5242258046225a0a2c1db015e008c42c87a114ba225c3cd97cd112220dc0f393d100af008c42c83a7075a028c02b89408047008c0138145044a45fc4b081db053e0d440da429f87e6134426e8a291bee290a112c5b70b7e188c00e83ef002a0fc44994223aaba5f32013c8590f42009c1f7801507ea554491541458046216405783f107ea1714520836f22fe273448883410446299452c87b7044a24ec0a287cd11861bbc3098966828b45fc48881dd07e20fd41b789cd023202bc0a24225939a43e4527858307aa17142e4802700ae26ac15b862713ce1c5c14f876510365c6a111c5cd07e637dc5188341023243e4527858307aa088c14c898901621ecc0b3816912760f4c4f342238b8a20b411189e7044a24ec02b89ab03b60e4c4cd422583b60e5cbdf4223844624ec24081da84470efc4d14145857e051a011c85900461e841f883f3028a5ebcc4f978e836f134426e8a34828b051442c80230f4206dc1f783f503b6089411189aa844b0d1c36180af12762054be241b7844a008a0a2c02310b202bc3c982e903b65f3444488bd028a112c49181b70d2a1b9c30b894c889702bc3c997cd112220dc0f3834707c906de1f783f510e9051605787932f9a224441b90f9028a5d9c4d34145815e1e4cbe685652dfe12dc4bb90cf134206dc2258144896f079c3c980af07e224b441289a127ae46a44d6448583ce0d1c85041b7910a214c444886f036d0ba61f783f504471aec4fb41b7afe610140db84b68047088c01188f310b21aecbbc422385ce088c0ed811b015e1f420a2d89f1339015e1f783f50d764aca011d89f057a4ef402b8145122202bc013801d0046005448182e92e32076a174c4cd03da24120a2c485057a009c1f7801507ea04542814057815e1f64036834d057a216401383ef002a0fd428085030d2a015c0788115028a55443e487cd1026230c1749613040a259a4d1c79f2af5266e0f18795069a02bc1f783f507c2564441880f1117a1bac34a850892df60246c64937a45e0b3c939482990521374534489787e20fcc26897af146d1fb61f983f5112e0f4438987ec926701e4807492d87e2194432989ad27ae2682483c11b2cbd)))) (q (q (ReplayFast.packedGroup 6 0x243c1018201028a0e1c479816f11de02bc4e4892503be15ac66993651c3d02be101820107121d9c1c3816f028a243c057859f037b24542b88912815f080c100838702de02bc04b823311de243c3c7816307121c343e681ff0fa606f448e821311f506f63c7955f0e7a079c0f188d1127223a441b80fd07be0cec49f40af91de243c3c7820304020e1c0de83890ece1c340b781450f9a412c057955f0e7a077c468891d106e0cdc23740af8f1e4ffc461882f116202bc48ac9350ac624e2057c73d015e244e2b58a4c91df080447989bd0f9a07fc4778233042625523e6c90f040608041d783b90f9a27cc495490f84060804506890f072a0eb44f689f31285243e119820112e2243c10989d311e627b4129891191da3efc0669880921f07fc10088ee921b018c7494907afe228040f288fc9187080c0ff93d107be56340f1832d12ca230c487490584660a1414d48fba3ce09bc8a448f7846607fc10098812416467492680cd04a63fec11b895291e7080c0ff820107120e1c3b8971c91df479c8a4826f241523b60ff820123ce08dc8ae48eb846608041d182531f7d233e100988091870cdca5d89ca914708ec8a748978b96080c2dc85c703fe17046eb888506b20d6c48a4885840607fc6eb85cb0b72171c2e094bb13f624523e4c125315916de11e824322a9112e35d9708846708cc2db844b0f920bd414c895b09aa25a23e4c44b0b6e08cc1008299016e22e44aa89690c9a1dac3b981e70f92254c1ca866f0c8a547c3218959015225c4ba897648f9305143e4881512c60e4448e85652a9921d6100827104ee458a225c5b70896259242ec201272a471413792608b6f08cc14c85b6905345b41e148038f3e19e22dbc2331006217443a81ff0b8202dc45c88290f420334acd885328a6593c2db48759006217422582331436288417a8a110c9e07fc4f888290f42079c19680cd0046182cacd485d889608cc17a885d1436284426a8a2090bb112c11982f510ba28cc2668a5690bb112c11982f522bd214e0ff921c905307fcc0c80cd0f41206e50088fd0a6227e2409d17523120b0c86f4803889608cc10080b711721dcc40981451052200c40d8a570e2e02a40f581713102068408996868e2f28143cd8a6713d208041e4893d310215c438b481b8466200c0a2885310360f2411980b71172193422582f503fe08048258643019a283451c8a5f1286609426a860b1e31206e11980b711721dfc1ed881a90070e444014853816e22e43b9885d10a6200eaf4880290bb05141e49687015207ac0b8885982260682429c1ff0402467490582371ff60334bfc466b8cd653d479d4829902608cc05b88b92ea205143b9877f0ed60f6c3a583c3103702a40f581711036034a413c5cb004a14a427b85049037006c0098ee300f1205610182012d05204e11988130152200c06680b711721de410185b903fe170410086211f56609440a9751050e0f0c1b187d122d920563b987790b96080c01281ff04020f2c1e48ee505f20e3c28296e3290a605c27b4813846600842e382f508ea12a2225c44b0465200e1c887c90fda24ac1d089d68fdb0e541d689268fb308044b747d1840607fc10081c7039262823dbc203040206f40e087b7071d1f3650683a313ad1f261018201070e0e240e487b78ee622e23d9c1ff269260dc7b1478da0ca413c11b8f688c7f08d4c2945b78c8a1924533444b816e5fdc45c42f58186198c45c4233853608cc17a87a084670bd42db897b0c1a261caa682332fea18344c3897f0042171c2b68561131e26144ca84712ff50bd617a860d130d0bd611984d712fd08ce2db897b04661e3431f844b2a96261cac685390b2620d44c688470d5e0bd231fc98b089608cc26e863e8897112c3d0c201309d1e36225873b840241da31fd54b130d0bd6119879f089612a42d38b970e8a593c224870b0e1a1c744bc953f130908ce17a8985028a1cec1e2823302e2112c08985bf83d6068217ac233131e0bd42b1870f130d0bd64c7897b0f1e16dc3d993d1106a211c119844b1c3e190c4c59593130e529c17a897902de54ac29d88ee85eb263c389844b2a7e11242544233931e1ecc39d85b712f624841e48145130a15ac11989870b3e1e9c609898a846724844c7873b079205144c2836d079625ec2db81670ad60af43d9820303ea07fc100944f0f1a387ca538831106a20bc41b827504f6026431f86470fe61f5442388b10b7e45648a182f5295a08cc1968f531b7e251c2f98139049d112e39d80a908961e84255c1450791112e2db897b2a96261c25580a92a96261c49080970f661cec2db897b040606444c2871d028a25e41e18165031a03c435d874506060cb422547b392f6079c0ef89870e1e24823d0c98f130a25ec04b85b70152334c49047659536425a39dc73b0b6e1d948ce8201310202a48ca897f0926466239dc29b0b6e0804c40809712421e344c7954b130e1d940668f9712f6077c0ff9149128e609411d867707ba20d43ea81910e751e362db897b0f1e334c4c2814512f25ffcad08571130d1d960ff85b70f1a09bc9058201310203343b28ffa8f1b08042db98810b6e08040ff91e7019a3efc3b2c237128d16de4bd8395075e0e9c4bc898f0b6e25d239dc74b0e3a261238bc0972ffd08ce2b582328dcf01e47d546098f16190c39c45cd85b6) (ReplayFast.packedGroup 6 0xf36832823921210a262dc8191097208041449621019a1d8c2179076851302bc0588191029e0a241dd860d0b72170431184b9040202a483b83cd13ca14e44f543cd84660804129843b24ea601c83d4289840607fc1b187a1125d06463fe80b103fe06443d182890cf23eac3b9835f125d0646058893501521c5c057819d0ffa12e41c881ff12763eacc199201065a165c2498595032228941f08731106222f41e687ec927716e42e08622926b1f343fe42898ffa02c414484b88ffb12e4101801b0b7207fc2e087fd0c463eac1b48dd7082e183456e97a28ffb07fc10087a30ffa602c00d85b9002602a42008679287e59bc80747fd89721ff412648758b6a21d242ac1e110a911be1d7846e92670e44798493183ca324a240c52d0901214e3648852925f5a1c05742af82e60aba496c79b2f9924a60748ad4924f17646c7492382425fa2425c127109524863cd8ca0923f021ca63475781c21d5a031c0631b51246e0318eb4922f018c69b491580c63c42489c0631e1524460318e30921f018c6f3490380c635da47dc0631e2923de0318eec91df018c78048ed80c63c6a475c0631dad230e0318f048177005414282330175027601a809c90eb16f4bba485d86a65b3a412c52d1049214e2de97408e7f0ee439f48018f26570a3fec201100202a43fe4801804a006c2dc80210402004c20084d72db6240c29d807120561f4e1378fc6851302bc2dc80130fa61004400819d02ba0a24285480184021ff683b843d0fb11f4e05487cd9b7654aa013d1cf204e009c3e947a18ee20caa126d5930e2e182c0f580b1015e08cc10181ff14be28043a88831105a1fcc3ff824d145e54048818253042627944e5881507761dc44d4832b06860814a5b806d049d09363058233003616e40ff85c1002646ac03680790c46350c4e58213066e093238bc0b1012e02a43068a1b14be192438b87fd106628043a8c0af07221e3c4614717815e0e4411982813162094c4d483bb13c912e605884b90f4202a43068a1b14be19240668852897302c405787a1033a02a4057839103fe080442e80cd2b366054c0c885303225ae414484b90c4f09bc8f482371f8912e61198203040245d486f91631f3a472c09c825308e300bc6df4289815e172c2dc82f90dfa1afa0c8ca0d0ada27c2058c2330322094c4ca860d0406189c0578391046607fc4eb89e513ba079c32980b10512084c4dc8dd713be11c4a2285310a5e23e46a189ea88e3080c313899513ba183426889e4832302bc10186270c1a26541e08191097208cc0ff8201040a450c1098470897302bc1c8823313ca280451783432a0220043ff8823105a230c1ee87512a6511c64ca81eb0f3e080c00d81ff0b82080423889bd13ea375c20c89f9080a4582238c2030c4e02bc1c882332b1a20b441787ff0ff6540413f89dd012e54545158171314e06820c8c0af072208cc4d48999295e267a057c233097211c412987cd032202bcaa88965046611c41298201097249149248593248d11c60c888750406080405794c308e227a44ed84b90c8a23da238c203040202bca6189db0972064401085c70c1a26544f2847111f6275cbfd89e30ac2553225cc1910406080405794c30972554438b80a911d60e54476899511f523ae0c88717015202bc25c955111d628044f88995099a27d238bc23311de064405784b92aa2080c10094c3120a265447d82530e2d23ee4f289dd099a276a479c2012a4a459a477c19110eb30d405744b98466080447784b88e2f080482587168973064425c80a910e912e625c8203040202bca6189db0c8a08048e4826b24c912e61018201015e530c25c8233040227a4477c2532b3912e60c880af2aa21e8405482030402530c01085c7132a11c4bfd84b913ca27744ed937b13c512e6119839513e228044fa84b913f921d61008875171641d2476c9e913b6136c4f248eb940a27c426d8a0091a3080c0ff832d066e27ec4dc41918322183448248cf80c63942144d58d28be0a22454c6af06d51fb650a961314451cf62b288a883231cf41018201015e530c119825313ca1fb40c8826f0406080405794c311ed06463f68203040202bca61823304a6249c46780972fea0644ac689d6832346541018201015e530c41a87d50322278c38e874b0f3e30a44f484d513b91fb61018201015e530c1198253124e0eb44eb47d383fe08048f6823722cd1cf61018201015e530c39e89d70fda080410180af29861f344a9473d8e7a0e84119828504020a6c3e6895512ca5634a8a882d12c61ffca80895b2a0e5fd44ac809b20dd1f3610089108e7b24e41018201015e530c11985b903fe170449587ed2b1a545471191e722ba20b449a87ff0e3a2474a808235047224bc91a8d9b24951c5e100985722d502bead087d30e7a02bc487823311a223ac12987cd0e2d23ae493857113c92346495857114011f3648787d30e7a06f447580af0f9a2342475c7d30f9a0804bfa98808e2f1f4c05787cd121e080492686430e2e295a468c2330f1e230c41687ff10425404a8389dd2bb224ba3e9c23311a2094c3e682010fa5234639e80af121e23444ed856d0e1e2792468c7cd040202a4c4047d3a49a08043e6823304a6243c324904b019a02a447588ed12b11cf63e6873d0fa609bc8cc47d3815e1f3447b473d8f9a080492440af8f9a)) (q (ReplayFast.packedGroup 6 0x2bc4dc83bd13a500861198285019a025c12a80af05f20bdc14d82bd0e5a0f240a2802103ea092c306889704af26f4492889b139107d610181f522fa478487280d729b620347d2802f0f5d092e119825304ae02bc17b82bd0c8e0f8412590e087c302bc17c91d48497080c8bb80d70cfe1f72010c8df11ca226c4734013815e07c417c82f7065a08cc1428135053602c43338025057a182c101802103fe0804009824b228645148aa914d21a6455c3fb87f104ae094c13a80d70cfe176c44687ff20920a9488180cd015a203c405946b1f2211dc3e18861113a22bc55784df0c962374bd0822483e3009411981ff040207c48a3914304a615240de83d5069e23d20f8c233050a0a6c0588025015e084c0f883bd028a08240de88f5124a274c4e4834f1136025c252420984660a1410181ff0b8208041f041f18466084c09a8285053602c4012860b015e0e4410181ff0b820f241048dd713f65d8c36081f12a96225c127825311f2275c42e89ea849f08048ad823b280107c611982850536033430681f0841308cc10081bd137223d4129834f22b5009610482bd04660a14057820303fe080412780cd07ba0bdc17c829b0162168431f8fd9206e3ee47e68f8d004a19fc10b821304ae094c06b8dd711c21f7231fc233040607fc100826f1f523eec7c18fcf0426035c33f94db28d622bc46e8fc8804b08cc2e58203004a07fc1008fd9206e3ee47e68f8d0cfe085c12b825301ae1f74bad88e3204a051427b45a1815e0bdc11981ff046e1684129826f0ea243ac09c92248b4307fc10091e9087a47aa1eec1ff0402480c13783cd046e0904c1643cd83fe08047de82351f51093e00d8013049e01e43ec4311840218fc124c1ff04020922127c1ff040208dca2a8249a3e209b483541f1815e0e44119801b0b8208044839077112e206c40b8213066e0f74418882d10321ffc20b95db22064f5c51341358026006c2d0813504da09bc0f880790f6507c60ff80cd240104d61198285015e07c414d860d01620f3417c85a1049e07fc09a80cd04920da444b91d107ea3e7a124c233050a0a6cb7187a30fe904d648380af05f20cb41198253072207fc39d889710360da440b83dd0f461c0410988310d8241243f9881904ea092418881350ea10f360ff87ed1f56205406683cc902b08cc2d08253102a1524468c8d111ea0d244c848d1867a0cc4478481791ea271429889ca902b07fc7d580cd094916861008811019a16843f683cd0972456a3f6c233050a1fb4058829a8b43204406880cd04660a1405781ff0402168440a8817079a0bdc14d80b111a247ac8f4906321d2164c0c3893891a308cc1008213047249ac878907b112e061c4924817846607fc1009163228645944798213112e272a40ac1ff040249bc8f6823922cd20460ff82010ffb6034c148f928feb08cc14296008fdb00541198285015e0a6c2e582030b7207fc1b0836b07860f2c36794130656074c38547a1aea2200a3a8c0af072223e447488fd077a05140ef8919121615ac70f471783be15ac44d82751c3d1b9e0f194f68a9308cc142820303fe170410089fb06465d8c0e38771071e27ac1aa88f8897307fc10084b8849f080c0ff8dd7049e0d840f8424f83fe006c009824f0dcd12e68a1823d22d11296100985a849f07fc1018dd704660a1405782f9049e0a6a1f0c3232ec6071c3b8838e87ab08cc0ff820104260cdc1ea41bd846607fc10089bd11fa084c19e83d4804f009c06780d10379093e77e8368837b08043ec984f032310f483b4027840602c405783c9028a172c01284f70b1a0f5c30683910036004c0c884f909f60c0c196824f0d9a3cdc77e948100f20dfc14493d7004e06f453a8a5f141a5a9c51c402783da009a144d7571ac9093e05881ff040602bc1e481450b96009427b8dd7065a16341eb85b90b820da431181252bd6033406494df03fe080c05880af079205142e5802509ee375c270860d04660a240de824f137a282410986172451093e3068201049e1d446fb88350892211c2a49077149a14e45284289815e0e444a18a6b14be28344e981df0a72618a0c8c0b1015e0f240a285cb004a064427b424f815e0e443a88835108e52b45268a512e1e28aa126c42f0ec506460578191049a1e8c35b86cd0a163b94382424d83fe080c6eb85b90b820da431181f1803607fc00986e683236224092840a8213375c1b440b1832261f40c880cd051218340c880b1097207c4102810903d602bc0a7835f078a5a2c1eb816f2cc107c6144860d040642e40c8806d03d602c425c80af072208cc2e083e10c160934084832d029e0d7c37b824f078a1fc43fa83d702de205c41996612b1a5a2cb5d89bd03e227e2084c191019207ac05880af0e2e04241e284a5125d0426084815a8e2f06440f581c7029606821f0c203217208cc10087ed07c203248c791690f42094c0e388110e2d1fb6057814f06be0f14497877501923d721f0c7ed047a0f823f6c23303fe08048a3914304a61c5ca4688148e2f23444eb4289832212e42dc85c10c460a2438b47a1846607fc100800522d2454c7ae8253042626e21e6c1ff04020f3412187a08e2f07fc066820107c2621c21d87170f4308d4834826d23dd1c5e1008595a0ba45a413a91dc87c30f348c7843b23150f360ff8201079a09b48f28239247d) (q (ReplayFast.packedGroup 6 0x58dc3ba876d0b1e1d143a58e0f07221aec3578da1077e12144118691180e24d4bf248238b1a14b429c8cb08d2339641668df2890b16242c6857f0b16163c6568ca5196a32f465f8c1d190231bc3c8864f0d860f3c1a3869107bd00962c5858f28c211ec3ba876d0b1216342bf8025090a343c77d893f0e8a1d2c35d86af0722378c4a18cad194a32d465e8cbf183a09bc2a287910c9e1b0c1668e2d11a6393c4118375286e31ba4a1c4850b16163ca3089430b263bd24a1c58b0b1e5184777493f8b16163ca30847b0b1251a4a458643195213547774485804a11ec2c4858b0b1e150c65b8cb5194613542428cbb0c863c5a242c5890b1611ec65a858d19561dd43b687450d2a1aec3578c1b1972121463f402588f61dd43b685890b1a163c793893f0e8a1abc3a583911bda1aec4a18c19183a301c49a80250145250e2c4858f040a06b4781494188f616242c58e38927f11ec2c4858b0b1e51a4a45864319521354781493d9e520b946f6493b9272370c6ca82cf1b3924e6a3f8e65059a380249acc1f09aa305a495c4d5169a159465b492588f616242c5858f194632942b28b449233062474b46838d06142a485c58d0b16150cb20490791ca30ea482c5d50bb2380247ed6371c9511ee47e847b0926121c777447b9df611ec78b48fd8b16163ca3088fd1b16125478b48fd8926127c6bc48f9a8e22d7247ac6af172d06e617c81b88d8f1b1cb9448558d62215235acbd50ac22ef2353c6b50d4e04d2479d6d7295523c62f084990e623b1c1fc48e98bce1bf46dc48e7abae30742b38c3291cb2c6c2b58c32835f06bc19548e385ca43da470c6cd0e09237e82687672cf5234629b954290d707a4a95810b10d51f662b587d8912f004c4b248858026252a43dc1f102b1203e0b8880e90c3019cb36485d8d5e21563ce941c903709240d048178e3a13cc61c8028902b07ac05488118b4a0682407c1eb290d203632786450cdd202e448883713491ffe108949b0bfa626a3fbd19f05a245c23fac0c100511fce11398a08fe30d64a8647ed875a55320cfc1e9038e067c04f80a503e11f76275975d2b0d1f660b394ad288e52523d9d6d7098a54ea3d7c5e90f2b012443d4751a0564d64219938e8e43186c174863f02f90dfe1bf83c68e330214bbd47178ef21dac38146478bfe62aa00ac0151db9038e00a80e288fb005423e463f802a1c8225fc015097d173e00a944c8b4b0054ac245a1802a43522a4c0152a1d137e00a956a89730054c0044a5802a5d22238c0152ca911a600a8c2087c30054af743dd802a577a0b5c01502d50f5600a95e0879b0054ae740ff802a03fa188c0152b11095e00a95a684ab0054a1d424f802a42da125c0152b15092600a8b1e842f0054a5e4213802a51ca104c0150e3107d600a93da83e300549ec4145802a4f72014c015005104d600a85ce81630054a05863708f9009e22c8684804b14bcbf24021804214e42968a448043296c2998a3e802702bc1c882330026008415e8027065a0d7c17b82f906b2009404b80cd0162084c0fa89d1137a1e541ef882f0ff609fc14082370c7d02c609982330b72170405882530c462042058c20303fe080409a8207028a09bc0584145840607fc87591f51b7e48b209ac20303fe4514869915708e23e42012c233050a009c14d8021002607fc1008145042600940ff8201026a09220a2c35906be07bc10089d10b4a41dc29c89ca8163478c8748dbf23e5009e1198027042607c40138233042607fc10b9147066e08241298905016205144eb40b1842e07fc1198027042603347c89819012e451c19b833f0412094c0108013015e0e4405889fd1412275c495816701fa0ef45008a0d087a215210bc217019a0f7210bc233004e084c0f842098466009c10981ff040208248a140278026080c0ff94bb004216e42e08201042e07d48a1824f22b612e48b186230c4203f44e584d113824f5cb0f8ec9318211a401341f5815e0e441198253137207d41dd8145124a272438b89bc842f004c10181ff2976008405782330412094c13689b903ea0eec0a28256841307fc100820923ca09041e680cd03e108261008237046a3ef4066831104f641b20f8c1ff040200940ff8201062204d6137827b20c50086009820303fe0084a5d80af04660a141008135040a07c41048253042e26e414d80b10796520c8b64217846607fc1098331228d07c609a82050026080c0ff8021297603342528343066226f209ac013040607fc01094bb13220f544cc4025a09204d48aa40218402080c0578233050a0a6c05883c3079645b40e6871f07ae16e42e080210cea35c2010c015015e08cc142829b01620f0c1e5879f0b9616e433c877928260a1c1b14013804a004c3f68233050a080c2e08021019a03440f89763110a08563b493fe83e308cc0ff820111a21294102982d04262642010c0130fda00840f8420983fe0804127914283e307fc90183dd04021f64252823b037b412409ac2752285009639d8021812e004c3f68233050a02bc1018201053602c41e183cb028a08248b6954b037a058c1ea89c9124a272c2b29540802708cc1428201004a0a6c0098213026a1cec0109164826b092c30688f50a76272a010c23304a6004c10a8213042e07c409a8285053602c401285b90b8200840fa835b0c45092e306889683eb) (ReplayFast.packedGroup 6 0x38f4a728dfc8963340413d816685070a0c2c4858b08f6009465a858f28c234040b382790962150c74b8e55033a0b346d644b19d1e393c0ce82cd1b490d366c58d571afa09bc2a18d5e85070dcc3ba876d0e960af40e6834d0506582c1c783c2869b009423d8589169613f47078da109620d346ab44b1830e33221a6ce671aa50a0e2c4858b08f6009465a8181890a059e6f185431bd9050e2c4847b004a050c49d80cb02162b2a0a1cdf310463cfa065c58d0b1201be29a8cac804b162c23d806f124a23e40658283004a25041a68531068a1344b8c402580de23e42c5847b01960a0c08d853106e6249401287750eda162435d8ce10e920e441a68167107220c441a87cb028612c45a481812c5a0a645f744b180de1dd41b9876d0d761d242c5847b069a00941de85651656545414c8b0c869b5eec59b4283ab2e29c20b3c47b0b160d3c5db856515f501be065847b0b1601bc0b381b111320d3c2a2416780de032c23d892102ce32246428ab7069a301a0b3c7750eda34aa037c1c5039a01bc0b38aab08f607140e6858b11a6044c35b81a10eda1dec285967d0e01059e065802508f616242c6858b0506164cad98167196614c40d841678b1a1dec2c5858f050e1abc30d861908223b646f48f1d02ce0b3c1728e531b56397ca148500850701bc23d87750b1e0a0c4738c17014621dc1c8970d180d0a0e141847b0b1612c42a244839dea150c79042838eea1db4695806f0196162c1b5893f0d6901be037858d08f6032c2c4965d0f2600942c5858f176e2ecc5da8a850a8a1b0c08d81e512422e0c5d283a71072151c14c8b7880df11ec01280cb0dba250c49582bd03ce16342c4965d0f2605fc0e281cd0b16044c2418921034230f465981b1012e2344a7986c300de20c441796cd0f9621bc45e87fb0c1e09141f995d52c260a0c3988e8092571b741b58dd103ce16342c4965d0f26162c2c782052882306460d8c1715321b0c08d85471255250e065847b0b1622644908c0706d624fe1028dd092431dd43b693c28197032c0e6810b124254aa495c29917cd24860e981c5019a0562469d5d3198d226663f8563190d15165df8563176d059e2c6858f1832101460b40cb82ce11ec492837316ba15145a780cb166e1a461a88afa8197059c23d8025166e0dcc3ba876d01960e441d387490d762502065c1e716ba11ec49283730a8a2d3c361852f0efe1db406596cc8a8b1dd43bd88772bc60e441968545166d059e23d877b0b1605fc49a856528e2249463f83ad02ce32e4af1832d0a8b14b4b8641678b160eb4297970d06a22eda065c60b0cf1009623d858b004a032c0bf892506e61514087894102ce24ac47c8565196e193c1d98c7f0ef6162cbf28f190a5e182c1438cb882cf03c42c48cbd0766193c2c4858b196a059c65e858f1902559c0ef88350faa063403e860b09963c622a2c0cb02fe0dcc01280f108f61dd43b685890a8a32f464086911eaa30722a2c0cb02fe249423d858b125623e42b281e1196e2b242989715112220dcab38c7e81970094078847b0b12162c06585452916042c44c89210362234c08988e691a711ec659811b0a62162c2c788d31952321c26a83452e31234e0f28563076a564463f489981e216242c78ca5190251a46608acb0c9e0ebc0f18ea72fba0674305807d1b151516065802502161cb4012847b0a8a2264add84fd1be63afc790803f0bca50e441e887f0afa150c77a960b1e7209bc71b48998eea1db427f874490470b3c72c454588f61dd43b685890b1a1512400cdf31d7e396479082a11de91a462c48acb03c61634656811b0f321dd43b683a72b22151669595b28363503c56440cb804a11ec2c4858b124a0dcc5ae8b4b1256032c538810f128206c459b44b1840a37ca0d8c58916961dd43b683a72fca14bc3a286af169d032e23d858916962d741b987750eda14c459b97432fc9009623d87750eda07140e6858b004a06844928373096224ac0658b4d0c9e1e5c3a2858b08f62d2447c83730afe1a5435d86af12822d3c29786c30d22200485095b50a8a06c444c469186962bea065c1cd038a00940d084b10b1611ec492892b0196061c6bc44b1819607340e28025034211ec2c48b4b030e0dcc3ba876d0e8a11ec0e681c503420dcc35d89410b12355c242c20517710dce23d85890b1606ac6608cb50ad62d2a0d5c93516a2158c5a440cb804a33246a9402588f61dd40e9876d0b1216340e2802501961d140d58cad019a36cc0ac86af279106ae01287750eda032c3a2847b1b661abc41140cb804a36f423d85890b16163ca4594690c86346c65440258b16163ca30809708f61dfc0eb85890b1a07140e680252c6e1214a4580cb28d233046528cb51df615ac3898b4b03460e443488c1d0906320463781ab06e62fc41288f17052e12c45ac46919cc20b346fe40cb8b12162c23d8025090a522cb1b80cb11a61a4249cd6371271234e23d8025090a14b465940cb88f632cc3b6877b11ce234c49f852f0a62250c2b18cc701962b424a1c76d0ef6162c65c80cb159124fe2c5847b126a163c49f85630c86328c7af84d50e6a5f9463f493f838a07342c78ca916a213540d183912fca321a49ac5650ae232ea469c4f91c1e1adc06a8da1104605fc46948e788f616242c588e71845234e79c8ebf1be6448c6c383f8890b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc0a18df282cf162c2c6893b1cbe24f46d641619a8202762118d3880f702740b0807b0dd23baa03dc16102ce01ec3b687750e8a027401284770bc612c425a86e91b463b9c27d87311db63b7c33e82a50d3222bc42488630a323b542a1800988ae00242904519ac1635cc71582751add12d63748eac8963058404e84b10e621ba477344b1804a11dc0b385e32e1620f445083f702c2027410c8501069b58dc3748e4c8433178c167982a82c3059c03d821b069a05841f485010d061384b1b867b043217d470d8e0b1c0a00fc242c2cf11e108662f181f7004a11dc10c970b1d9a392c167869f115e224c315862d1d62582c71342198bc607dc41d883d1126228434f82cf0a2618ac31682192c1638820b0c07b02ce086c1f481f7004a11dc70e8f5f1da617d40b0970b10761a0c33d8484869b01ec0b3821b07d207dc01284770d0619ec1a681610e62387476985f52e1620ec242c8930c5618b4720434d80f6086c766841d1e71086e10d84851e71086e3b687750e8a086c2c5858f0e6211b46d984fb09622d6c2418d73069912c62c4858d0b1e33c474c8cd088db16242c6858b08da33ac67885650b2614ec5b18ae1021636aa236c5890b1e14b42028cde889b0a942c4858d19ee14b468442a58a7216242c6853319e1059e03d876d0eea1d1404e858d0b1638046fe8d950e620a943748ddf089a376c27d8ded02ce37cc2878cea889b10746f942a59bfa1db43ba87452c16372c1398dd504ea398c6ab407b813a009423b807b1c02371c6fe85db03f20a9423d844d1bc6582c6e595bd1bbe0fa42fa87db107e09d4a0c8d570942376a226ce0108f607e46fe846d089911ee33e867f08f637b2236c5f50dd2377a226c3eb054a38042ed87db112621a44578d7b11ba24e46f642a58c5618b46f1960b1b9501ee03d85df0bc63d7a03dc09d00f61ba4775821b9e7e108c78e407b81e201ec270850480f70b9401d876d0eea1d1403d8e111c3658dc70280d70cfe237445788b328d61f0c15280fb04f20db40bf83c91c1101ee172876d0eea1d1404e846d046e12c4398807b11ba1a8433f86dd04f6524413c826f043635f4b1b8d628437086c74b8e552d8238ca10dd637043501ee11b80f1065a09ec03d85052c6e358c10dc0cd1a4508662c6858b1c9e397c778407b85ca00ec13788b30f8622bca358731046e07dc06b867f2d2203ec3e0821b0432060c25a87ab00f6113225ac5890b1a0fa452487b114c111362c5858f11261134314862b08ea38b2258c4b11e7111b6172803b041e1f943f188a1113a11b4398851301ae19fc79c960f19de1a72258c6e91dce12162118f1688db009423b869f0d4216b433f86dd0a26192c3338624813b001456f8905096208e404e8485004a00ec11c847705ca083c3f287e31142227425a846d0b5a19f428987310d42184432545138b1a162c7308e5f1e4d11b66d7846c896b00ec11c82e5041e1f94450867f2c5611b646e8f38813b001456f84b10472027448287750eda213c23684b51d521d1473144b5800a241456f809d096208e4236884f0efe1dd43b685890ef6163c3a28e630cf23a543808e9d0dbe3372236c84f072211b43ba876d07221d24012877f0b12162c25a84a109f619e413c8d011d463c5a25ac4b504f23d7a25ac02508ee0b8425982791d9912ceb859549115512c656f809d0303380400280250efe1dd43b685890b1637a43a286791bfa1cc433480a916e902760028905038a073404e8d5700fa061c07881a1096206047998005084a37a2258c4b11a3a10fc6f444b18b1a163c2598f32813b00142c681c5039a163c11c809d1b2201f40c380f1034212c46a7942b1dd612ce57e840515fd12c621f8f1c890b1db42c4858d0ef61c047598f3e813b001411c876d0b1216343bd809d090a213c3808d8315ba05542208d16890b03c4172803b041e1f9445085052c6e358cb158d82813b001411c802508ee01f401b82e5041e1f9c3e187bd013911eeb1b8dce88df184430a8b0688db1cd47a6444fa8563b7a1e8ce771a8204dc6d9437391561794aa4970a83030844b22823f1a39050e2f094d92e15047679f8df31cb2178c01d80d70cfe3462065c7310e6a3a9a012c47b0eea1db42c48025028630747aa80250b1211ec0a18c1d089e0e440c0963709c2162c65a858f194a163465681d3038a15fc1b98cc102260eec3898c8118de1e3c0b480cb159657ec65f86c308da12141ac8c4f08de04744188835105a21bc42383d10a3212cc2a7448583a607140ad446d83a616243bd832d06761212065c3cf0b12162c65a87130b1e32942c68cad03a615fc3bd811b0196078c23688b7065a0ce4242c327189d11b6418883510de211c0dd8513096a153a227c1c5039a1024558837288131dd43b6950483030604012858908f6050ca778c1c85070ce46274181804a162423d8143183a162c65a81d3038a07343bd858f06e6044c0d181a11902518428282f30d6e0be465f8327189e0cecae48e748287162c2c681431cbe162423d8025196a163c1a694610301050e3b6877505061d140a183728507162423d80250b1632d450e8a190b1e32942c68cad050613f42368e0f09f2035400c84850b1a163c6fe8ddb1b2a378c01e83f9089e20ec3d584090826377a141c5890b1611ec0128cb505060d361a684b12c16) (ReplayFast.packedGroup 6 0x2742128004830308fc04e800500f637446ed82a51c02060423d8d5700fa061c42f82dd1ada22ca152c09d00f6074c3b685890b1a07143bd84ff0e12056c56e8df2847f027400281571a3a50ac20f8dde82af02740ab8005109e08fc482821b00da01ec0eb81d30b1216340e281cd0b16057c6968add15ca2bac73b8df31e7e158c16d96070c7908fe10d806d013a001403d81d30b1216340e2877b3136084411f815f06522b741a6421b813a01ec3b6877b0e11055e04e807b0eda1dec38480f104360a94b1b81c503a601b403d8157005e027400281d70b1216340e68add1cb239dc06b82c301f210e43e18ebf116613e479f867f1ae90a960e281d300da01ec0ab809d0eda16242c6877b0e122b74790421b838a074c036807b01e2055c04e80050eda1dec270989b047e086c1528709038a074c036807b02ae027400285890b1a56f456e842d1dbd0a9604e807b0eda16242c6877b0e122b74241421b80f6074c0e280f102ae162c545417f91ca15c42b18b1882c31f0406a8e5705e60ada07bc7c101ee036448c411d86160a8a065c5fb0831027603d81d703a607140e686e9013a39dc73684231ce5027603d877b03a60274194876d0196058408e821b0e0a1adc0bf421b819604740b080f100f61dec0e9809d065216242c68add021e05fc689821b0d0504760b080cb013a1ba47068ddf046a04742c4858d1d65047603d877b03a60ca43b687050d6e13f427f811c82c3032c37482a5027605842118daa854b032c0e681c50b121dec03d858d03a6056c56e95e30b1629d40d080a90049032e04e86e91dbe384c1528df31e7236cc16c803b046a01ec2c6858b0bbe17743ef87e727c21f0c2d1830b1cb2397c79080d91b3e03e40c380cb019a360a152c0f1013a384c3748edf00f61dec0e98329004a11dc6f98235054a3cfc16d85e30966086c75f417f883a13f427f845502fe376a1a6c07b03ae074c0e281cd1cee37cc152c4ff08aa059a08ec455023a151c6ef411d80f61dec0e98329004a11dc0bf8ead023a39320bfc58d083a382c7258ebb06160b042878bfa82cf009423b8ebf023a39620b0cedf0276368a08ec5e5058212ca065c1d703a607140e683d0813b17f4065862104221ba408e81610139047614c95348197179c065409d9dee3b6421e8d1e80f712c404e858d0b1e01ec05f854f1dd6178c10885d7000a047436e858b1dce1cc40b3889f11421a6410c867d1c9a397c76d416782ce02742c6858f00f602fc2a78eeb1dce1cc410885d7000a17f406586210cce12c42f1802508ee192c28c862b1da9059e04e858d0b1e01ec05f8ee70a9e3bac10885d7000a12c475685010d0600fc1a6867b0909027603d809d1dc205860b0842b084e3c1a065c5b50195047603d854f297e344c065c5e90d05027604e807b03a607140658159054a0014204807b004a16242c683fb297e1b7437e850509c2059c08e95bb2ac614d429d8c2c823b141427081672c6e1dd43b68db3023a05fc0c4874507963a72152c07b04223852065c1c5004a01ec15280cb0813142c2f386fd297d032ea6083fd07f63b0c82f94be813b01ec01284090e5a027406583fb297e0a96002842508523c1a065c07b01960af42c6858f017e16242c5850b0d0662240898ee10b6a2b7453a94bf214e0a92065c2110f061dd43b687ff31361af4311409d8d6e102404e82f70195027635b809d0bc110263ba876d08120be43a2802508120bdc17c850b07f60ff417582bd096201ec2d68457297e11340028f3f1cb2086406b88b3116a1f0c3f487c10c7a04cc7618d4088af102404ec2f705f2142c01283fd00f6074c0e295fb1d86115c215809c88af009417b82f90a160fec1fe857d00f510260e281cd081211b422b80f10312068c2d54457881216b423684090eea073408982ed0716115c2d5457d8afa3c1a236c4091d3a183c078846c8c1f01ec10885e131361af435b94be8bc316342c5979f060916b62368db28b5716342c7868f16c515f62118427084a35040028ec30bfa0d7c31140cb81963d32258c07b0422294c2588df28a9f08443c187750eda1ffcc4d85e70dfa188a07dd69127de086203dc0fb00f637ca2a3c41d1bb501ee07d807b2856377c258c4231bd101ee07d807b03a616242c681c51a3a37cc2588ddb09fe056456e86fd08820012258c0fb1be610dc68e40fb8a8e0014374854f01f612c420e842f1db112c63748ead08463ada07dc54f0b5a112403d8547000a009423b8e131d7e1794b85883b107a212443f80fb0a06200424182fb11d22bc42d5862f0e5a12cc71b857d06ea0ecc74e40fb804a11dc2f2970b10821f1401f963709fa383c72c8db301aa0b3407d80f9031204cc2588e9c8b5b153c75f8ef52b7a3b7c20d8f068a9f01ec2a3800509f2153c7098f210b5a3bd4b058d7320ed16b63748edf0892150c2d5858d0b16163c5e08405179116ae01282371a8215fe06684a88a9f151c00286e900f613e427f86fd03a616242c681c50b162b740ac854f0afe3b6c2a18d331e2515fe2118f030b1216342c5850f0a86242c29c8ce48a9f1ba42a784231dde582c6b9984e8a9f01b462d960b0b55151e227843b0852110469c942b1db1113e783843f084a113c6a044b58ac62c02258c6fd1a61115e2c4858b07420ee463c42a58d0619ec01284771e7e)) (q (ReplayFast.packedGroup 6 0x7c4230855c88c7102c22f85fd0b82011403c81ef2cfe17a427f881508c6189437e815b03a2047c2bf81f09017202c16c82c121f9202e88482cd24f51566230855890032bcc5898b0f163a2c5c5859443163515fe05085c10b7a12a434c857e8e9744a48e182cd253d11ae8b3905b04ea4762231c5f92d3e50c42fb85bd0b7607bc30c82990c1a1afc3cf8457019a032425483c304c61d2c38e847501221db41b188008817011423186b708be59fc03c810f0d76170440a80cd0c4a183414c85f900f25a7c2de840b1016053c3fb84a91a2a3704c4087f707ae11aa405c6250c1a07bc3f8943102b60bfc0e8811f057611b41c188008817189430681ef0fe250c417c840b03a20f24236837d100341dc759984f0846200440585390a5a1344667480b98be60ea400d853247209bc8c24463808a59fc22f85c100f2043c40a85f90bfa16f40f785e908c6189484095fb2bc6047c35a830307920dd42bfc6810535118e022807908c6117c2fc969f2862053cb3f86190b82043c40a85f703de15fc3ba87f78bf217040f780c908da075c234947d0fd305dc3e2c17300511dd63cf941d0a0a1a2e06481cc8aff18343b787771a2a03343a283d707921dd4235cc7b0a722cca231c04508be01e408785f90bfa16f40f793f302b6074408f846d06060c1c1bc82ba88bf17a43108675008a01e434585e90c4259fc3d1969f0f9207bc06480cd053254e46a1857f1b8211ac22f84ff0dfa1abc379815b03a60f2c0e880af08da18d423e445f83de1f243d1846b1b4e1f8c23186f702aa053c28287c509e2507422f8551125e137a3e2c505039a209c1eb87771a2a20541e187450f8a6202231c7a50e0a1d14497877d0b42117c23181cd062214123f1c1a90a0a055408087050d920ada235c6b7021e0d7cafd83030b9214143828e5f0b4211ac0f8457f8afe59fa3edd0fb08465c9a3e2c93318f612242968c0a8f7b17a42078f4a8f63024423947ab86720d4c6294785994e5cca07fc1e900ea05ac0eb80b3018a03fc0d0478389ba24b23bfc3d501a51dee1eb8c0507b62fb460a83c5072a094c711961d0eeb35a4752827b1ba51db61ec812303ad1d2640596c28e5f07ac20f470b83de02dc0eb46e99a8a1fdc86d46b5821e1adc183469981a203240499559002a01e41f3817b18951a3e34784dd09a63d2c5e1468f97b213447a58bc48d1b13acaf2468b8bd2188a05dc4f7017612fc0eb4683add60d4462445e58bca5c2a340c24f0cf702ec14b411d858a0472323c06500c2075a307d46b1039178606881d68bb30e040eb45d7811e075a2d6c1d70b4a16222d5c7790c061a1420a45a78b4e16ac09e813921b116ae7ca813b1f01169ec018f9e8b1f0cd45be80a306762e02002c00510c1163600286468b17001440d40b1800a02c22c4c0052d5115f60028f5c8a9f001464a4547800a339a23cc00508f1146600296628a270014bc4450f800a4ae2259c0052f2912c600297b282a300140a84485800a5372241c0052cc911ee002968088db0014a404457800a1c2a227c0050d19113600293ec883f0014ad44255800a0952204c0052b6109260028248880f0014ac143e7800a51b21e8c00511910d36002946e8427001410942c3800a502a152c00528650a8600293fa847f00149fc40dd800a037210dc00527e10766002878483af00140ec41d383d259cc0ad41cd800a1a2cb5241c5898a51da0d5c00510c210520c0cb6b0355059e0028dc1016e58d4049820101a60764022946d03e201e20b0c0051896370431c809304020124250944b29fa4fdc73c95e502f607ac9f695a482af0be41e540f78d121cba04ec5bd0b6a1882002c0050b4d01f600f8266804b00346174005843602740128133000a16242c6834c80f7303460785631829009604e807b03ae074c3b685890b1a07140e6877b01ee0094078870902b62b7473b402581ee01ec3bd81d3013a055cc4d8211065200140c085d903ee101c0128477109e01f427f84fd08aa359c7358e751c8a0f9cb8582a10d0220ec69e8e6e81ef01ec3bd81d3013a055cc4d8211065200140c0823901ee213c10d84ff08aa059c372816101460b0421a8e4a82c3055c2c4858b0d76043caba40f780f61dec0e9809d02ae626c1088329000a060411c85d91ab60b64b0787e701aa1f0c7078e5701ee1a240b04157813a00140c085d9004a11dc0ab82a5048608fc07882d9281a142425988fc847f0a940ab8181013a16342c5884f05860b6c160823f1cc90b0e04e800503020a9412181570ef601ec3b687030bb2009423b85890b1612cc76986e10146043c0898a7915ca159457542a582ae027400281810bb201ec01284771cd63a1cb85883d114237e472282cf0cfe34b434e423f9cbe14020abc07b02ae50ac152823f1cd90a9604e82c3109e055ca1580050302176412182d9124e5034b0787e501b2228415286e10d421cc428942c382ae50ac04e877b00f61db43818181000a16242c68d2d0586028c087834d95ba113a161c09d0ef601ec3b6870309f603c403e80051a5a0b0c16d82a4858701ec01281d703a607140e68e6d1ace39d473b84a1121639ba0abc09d0ef601ec3b687030302055c0028d271a9e0b6c37080a30586043ca5042c3813a01ec3b685890b1a1dec3848add1a810a9604e80051dd6109478e423f9ce6) (q (ReplayFast.packedGroup 6 0x4cc2482c9051ff224647f94905920a4c442139322920b241448cc425087e3fc2485d2c71fba10fc95f4905885a4c2a47ed2cb258e1b7c96148f9a7ee2332478c71f11c923a609e81372269239e7fa8137222d02fe04180be91cb1ac43a3c79d0e8d234e0b981d691a308c42d281f503ad23267d291c9087e477245ac7710ece1c0a455d71311563e6421f91a6915710c42198fa2913f205c86f489dad260eb41d78b08913304c40eb4895a5960b9488347218e424c9a434d30b1fe610849824867884a46e2430c14f03ad0b7616e919e90bf033c06381d690b301648bd484fa30a10a48c5484d8152209a424c1eb02de0682104c79d04121d12420c64f1e3120e63bb863a904f1adcb2848258a2600a2411cf2d0145206e25f855a90031374400463f8c7e155a40bc2d905ba472a400c4d118ad1cd639b873527391fde3bb855c8fc7178c01d8e468a434e3c9c3938b0e6214823edc1450a491f2605080288f731df43b787048f0f1b34b9f418f831e028a290c5e30abe609c0018037115e42ec43184a10a42150c9bc477ba3864e44167929e8e9f1d3c5e5853b15111d3e296840517851c8617291148d3342ec325d38f04f6470a244c44f056d059e1ba82ba802b005400d80172d3e011403a80d10c960f9c3be876f0b3e059cbeb8d1482cf034400a864b07ce1dbc3bb83d7019a59fc24484a90e8a059c39098810d3235746c4826f1aa91c861e2885907911a661c8904b04e238ea244c01501a2192c1f380cd00ea59fc27f86b70d5e34540d083d7078e1dbc2cf84a902ce62042448c7b0a7656da345c0190036005c30c87208d03134c2688d068ccf134c5aa46538ca6134c7624653984e1374612464b8bd2192c00a81cb019a118c02e8059003659fc02284a90d322b4a22fc55508bd192e14c967f019a12a46e0969f0b5f613c83b8423041b08342d790b304da49722d7c26f04f641ca23ac53519e1118e33a950888bf18d423a440ba5ce4afc39b92ea842723d410943e986162e62174c67f0afd008e1eb82e903b1005622f85f9008a01e4b4f80152862008cb3f85c10b7a033425483e91aaa37ecb1a82751b910fa6064807903de102434c8094802b0fa4011846308be17042dd804500f259fc6f5801487d3008c1f48df509c2118c22f85c10b76011403c967f002b033406484a9002a3b2c2d743e988160fa401180452cfe117c2e084630bde16ec06684e100f211dc25480c9002a11d4aac80910b5e35646e481f91bf618b46ff867d0afd16be0a88504802b12fc2ad84610eee0052205c023008a59fc03c845f0b821dd4231840b0bf217f42f7969f08ee37748dd91b5229607e42d791ad09424154b8b91b90c9646c41f6867d0afe18b434c91608b5f452c0fc91bb008a59fc03c84770b5e46e2325d1af09f64374a1891b3030e164c58d8b5f0fb614cc0d48d4316dd16be1f58449236a18ac00491b1286215fc33f9173284219cc72f457f8bb61cc444a8893113a22bc32594670cce5bb2004c5db0c560fac2a1867d112a16bc4268867001109a6997827b2131039e13c80bb84ee432a011d67f0046011403c845f0b821dd4231840b0bf217dc411967f0046117c30c857f008a01e42e08775081607bc05d83d903a20d8c07384fb02b5039e3bd85bb07ae0a6413183c70eee072c306855b02fe1d3c74f40bb808a59fc03c845f004602ec14c85c108c617e42fb85bd0b765a7ca1880e7029e1fda0c7c5390a6630b2073c50503de056c073811f0ece13dc04a942d04c502ee0a587f6804715fc022807908be17e423186252d3e1f24b3f85c10eea102c2de85bb03de17a401195e302aa053c282881709ee007c07584750176585c0eb80c5095102ee231804500f2189422f85f92bc6055428285bd2d3e1f242e0967f102e13dc075814f10ee1ddc385829a804701e42fc86250bfa350cb4f87c90bee17042de81ef0d16063c0aa814f0dfe14143f1802307b602dc20480ba804718946d380790bfa350cb4f87c90b821dd440080231822303c3cb8838804701e42e087750bfa18946a18da710020cb430581df04d230945f48c370ca6134c011426980f217043ba8625029e5a7c3e485bd0b7607bc34087b904d20f5401484f703ae1ddc61c4269803e209c13446818bee17042de809501d613cc1c3947d09120d3468a8e9f0b263a4204ac3d5005213dc05084bf08c202520c7c0791b4e350c3ba81ef10361e9438280f1062204043c3876f016630e40a8816302ee023c3408801107212240ef93d1106a1f540c7817f185630ec5f68825186120e66078c0b18122f940f088248d1701e43ba83c707ae1a2c18880b302ee0542345c625078e0f5cb4f87c903de141440d86ff0d15209e1eb80c903ad15fe022967f00f2117c2e087750afd206e3d280e68eeb042c40a457f8afe118c205845f0bf217f402280792d3e0554a1885050eea350c0d487db10391a2ea16868a8eeb011403c814f02aa17dc0f7862506c60f643ba881a903b3af417282cd255d206e02283d90fed15fe231840b08be17e42fe85f70b8216f402280792d3e59fc9f9857f0c4a207440d81f110460f2c6a282b507ae1fda411c45707861d3240dc01f10352076080881b856e4a141e18457079515fe0f787c90f4a1c143b780e70622052c05080b303ae024425440e78a0a056c07384f7038e) (ReplayFast.packedGroup 6 0x6dc024967d0cea18643d182012c8658440588637004619cc1a686cd097260640e6850504360af42ee87e70f7601cc290842b027a4b62290c52127210ba62358ff3202a40247d8901d04025844058837507d618ac2fa902305d23f4a4acc01312b1273ebf3926c9387499413593249383458c1399194931f0f2c1e482eb131d265e1f381d7029e591a3e9d24104d64b22152d6c703ea25f2106c20d04c60a94a5a87d3133a27bc4a5c26f1296109c21e925892973f0c2118fc68fa71f4c49bd02126ce10ac9c747d388d61f4c8d7842b23851f4e137875da4ae10ac92f4705a31209bc91d42a5841a098c38282a50e0a08341318751085e10cc3e996da8e0b0834382820d04c6106c3a842a58ea20a9421e96db04de49423a7c47706e51c169278693a34609bc9a7446b9f8a09bc7ce441badb609bc7e2843724bd0a967e0826f1f31098e0668190841b52440c882992c8506461068263032109360f8802901ba056a106c263049a186cc2786190cee0834b4f961f00be37dc6d382a50dfa41dc2178763008a5884c6180790de2116c27d869306be137c009894b12ca164c235907104de24da152c61b1d9241dc382842f0ec6011427c98c2841b098cc2793d7041a005420d876284c70a6433a8677049a37046fb89e70402186c30c874f0dee0a94131863703b2075400a8d150eba265c21789c28e9f0a6433a8677049a37046fb89e7138252dc3069497315a273c3a7899d933a4dbc21e9010933b108c4ce474fa5d647249b39021271e09043a749cf93da27bc13d89cf215e10f47b749cf8846109c4e749efaf8610f42118f9a93db1a644f5842b1f3a09ec7b949eba35e09ec85649e9895250a24f3c2010c32098420886cd0045270600a89c10c325a5c4e189e72686108c9ac49e7885e106c9b749c3a69e4d9c20e869893831864b4b89979382265c13d8d0d084610bc84f4997932e108c21791a093831a644e0827b2146107485649c1ad7a468a1d1c9c113862ca41d18b4288ff52dcc32424d88fe09340c8d84f032225ba0dec9cb12de090411d81bd2405093623f984f20ee09344efc015296a1ef24bfc8bf06d2272a23fc9df08fe07bc06980b5296e022c100897e8db719fc8e5447f853237046fb86db13be11fa4f2c23720cd278e815824123a502ee99780bb23a52786c308abc88ff52dc6e082012922098c1329735002e034c6cc8d6503e65e5ca48847f06d60a9c19586d30bd206da23fc47f13920ca4b8886d30bd2129a4efc6db0532034406489df0eda5244b4649df85325244b6449dda1124b8a4c5c98b209e276e13e918093af3da47ca827b1fd5269e13b9092931709e413d908292cf09ec96b4919a312422c13d92ea8db70a646e08df729220994b9a80171aca1b6ca5b80d303e607bc45f8369123217a4311896715ba272248cc92b123209ecb5846db85325244131826502ee0f5cb9a8d131b8237dc33b867501a20054b6381d7094e23349f58151029e615430689c90db6076422b898b07060bfc4d39285031d165612382410b29275682e827522d1274e5ee97e5176125ce44e897293a3375ca9d94aa8bb30f642ec434794fa2a0c1a38a90939f3e7c13d8f768bb304bc2ec94268b1f163c05183511bdd27365cc8bb106762f8a4e5d853139609d49c049cba09e09bc83649c9a5ea50f48c549c784c20dec0d54845aec221121cec9c107391b6e2fc86da938b089c01449c3872a0ebc59a49c1875a0ee41d08c6c84c3098c13085bb2ee126fe1d383b3076a2d0a4decabd0a7e326a3d5d6330f565fac55b47ab8f5658c244fc5391581205e44f881705b644ba4ddc08f2d5d26e6546852d151126de369832a932b0f2c4ca83c8935b11ec31049ab950614c45d349a9808e0572393c5fd0c8e2342377c7910ddd1c8e1c787230e4d269e2f3850f0d7d1c66023871893470a9c1e442578166095a4d0cb750ae2158c5b3499f8ef21dac382492b92563faa4b3c5fb29d10a961eb81d9054a259a4cec42720551d463a8899d200e10bc810499d886e10f49a7499b8e460e3a4ccc437087a4b3a4cbd1a5083646ca469c1f111a524e649c854e932b0bac1c74993884a42ba4c8c5711675173e04f85ce931718dc4c5498f8e525b624c6c5130159262e1be826293130e3c1e4445d88ba1fba4c3c80f0e552616002841693071dc41bc832a93030f24ba883c285a3464c8b782d121b125fe188815892fb0ca419582eb06d525ee1428233032e029449746a7adc63a6c353836092f31914b4c4947a322251c88842bf8d9e0d6c15f49778f3a12c24bac339173125ce5848bb115262f8c5ee94cd177d25ae3ff823092cf1c8c09a496199d21b5409a481d9d7a2074b9c91d492bb14740eb47278e4e04d24a1c2670b76250a474c8e91f1a04ec81547ab8f560d0462146d786f6065c1e446d38dae1b4c09a4957850a08cc1ed825b06f607c40eb4951850a08cc330865d129b11f4b7149498c6a07624a3c2cd2505250e2e186da92831bd437d81d8927f0a1411983db04ce051449c493d889e4f3a49dc37b078524e61bd81d690d321a449c8ff108363fba49cc42708664c0a497c3db03e21c2a496c3b9158524ae96b843325d5249e398830b18c1249609d8f86924310cc98f49199ed24214210908691fb2cfc1d08c688dc323f437093390dc64cb2370c6e10dca)))) (q (q (ReplayFast.packedGroup 6 0x262414c96d7042e0da44be82ab097723244e183e9087e49d4135933687d30fa47e642ab80aa0074011820d042e0da414c96d71312019c4be8261019a098e4298263138210fc3f4426384de09e4b809244842f007400d8017001a0984011820d019a262414c80552dae152445f83a5042e4bac21f92fe842f008c10680cd04c2007400d829900aa5b5c0068989002e152445f83a530ba10fc382401d8046083406780cd13120a6402a96d7003a0da41b583d90a9e144c42f897d124e0cac15580af05520bbc25d8029009217b410b86790f3e098a2a7c023003a0da4130820d00aa071c18a812f024e380c20984170cf2020c2e087670f3e1e9c014838f0f762b7405283a3248e465c137932e803b0984011820d019a262414c80552dae153ca1f8df70ede007442f8329117e0e942db857f125516de25094fd297250222bfd2370866604a00ec023041a033414c80552dae3eac2a7943f0f4e60446fb80890f3e09844c4801d082e1704c02857f117e15243ae84a5014a19244b9401d84c20a6402a96d72dfa22fc00e457f8fd6462a2a7c023041a033414c80552dae3eacb3784130cf25bf43d388bf3095098610680230532590c4c496112c3a0f442dd80c7010e51dc06780cd00aa5b5c20a81ab138e019c0b7854f06d222fc7d5889d1215083602a8023041a1e8c33c8b8f004608343d18679287e18ec14c805513260982131c3a326110986c2793bf087e25ba106c0230c7615fc10693bf04c6613a106c1ef00aa0a646e08df7041a0754482420d853237046fb8055041a0f5c130457f8c76008c2db836906d60c2443493bf0afe41da434c5b706d225fca5b886892ff16dc4bf836890d3008c14c80552dae26244938d2f04c116de31d802313120a6402a96d710d25bf419480671c0619e43d389a9277e272c83b85b71d0926a6011898905320154b6b8869065252dc4bfc3d9041921a631d802312fe22fc48c92ff135210fc43449a99d0608324c4c76917f9252e06e84090a0d18ee0118989129618ec32c80550532264ebc180172cdd262631d8b8f00a924de2dd84188a9f249c2a7463b804619e431d893712976024c27843f10cd24dea5b80230cf21e9c3d1876f0ed20a6402a96d71b8237dc130890503de249c45f83691f5660444e4492786523c3419549059b76034c0d585bb29a921a645f836913ad18ee3b78023041a613c4338263887641da106c05500be032406882991b8237dcb4b84130b76099404793eb2d8d01560118055019a0834011863b0cf20a6402a974d019a098a433c9d504de09ec83d463b80460154066820d0046015406687a70f461dbc3b482990c75214e4298f9304e63e5a429c26f04f23efa41cd26304de471a3f4d7db22d11eee0e38995013e02943454777832e0ddc1e4475d82461294b88468b83ea07c41b4463b819e031c807804904c60804043863b1272241420dc27900e5098e131841b04de46dc7cd843f235d106e7e1925b087e495a131c68b04de106c131846a8d171a2c213842d24c51a2e7e5846a8c7707c4beb936080ab008c02a462b85ee0daa30dc2f31b71186617889888aff15fc2fad88118b209c413b916a8aff34c417b82eb0afe17d413690d1208a2a7483f45f5a46249dc54e90f28aff43948f08a9d22f9148686091c904ee4c92073d05901ce4262152cec30549137e03a816b08db1fa41e44191a0ae09e484b4055832201548ee88672391106e21284271f45098e21691c680ab0154b6f968880ab27ac02a91c6841b5bdc1069375087e4042106c425084e40ca0c8c191041a098c9ba843b26dd098e2128423275508369b380552731064613d8191041a42c421190c8841b10ec4c94191a17e27ac02ac4290d31008e33a8191019a015401187af2db5008e0c8820d0f46033c23682990c3237dc6b284112ed2098c00b801900ce1b34011841b0322033402a96da897326a425c446d8322033402a807393de46bc8e1842b1f3901560c880cd00e61ebc02a875087d309ac7fd4073841a0a640398df704c601540c886750c3237dc20886cd1aca019c00c80172ed21e8c01180cf07d2106eb3e80a92b0e214c0be84df107206aa1f4d69f0ea1098e6b280170f465e0c4f3407380e601540c880cd133901ce02a8191019a24da02ac29903220154039826f1b8203343d780b1816210cc21e925081633f042178fc680e70a6402a8dc103221ebc137924f019a106a02ac055041a0a6430c87a3032237dc20897690cea279c03987770c76214c26f40738f4619d44f380cf0c3210443668d65001a5a7c13c826f0c360014236868b0152065c200924280ab064402a87af04c60a646e096b280ab09bc1318279041a186c3d18191053219d4067807300aa524ca9884b1001a191c34580a9032e10044344073ac3a38a471784271a4101563068191019e19d414c80c704de098c13c820d0c3618643d181b72cfa02a4050805500e6109c21e930d26d64964909884d0402584448f8375046e4dc410984b1069a4a5c39883e925b501ce0db967d04f207dc03982e9109a252c0db967d08ee0804b219611123e0dd4109862909620d3405890171faa402c816902707d619fc2fa857e85d33fc42118ff48163108c0f68fd120263f842c9892680e73ecc2118fae80ab06dcb3e84770cea09e413781f70c320ba43ae80550062) (ReplayFast.packedGroup 6 0x27c4bd49358ade24d20cfc0af033d21d62e1887494230784a1747bd8f7a00522acc6891d1905e60bc85588e170f6c3854a0f82523a823ffc2110ffd041e26e810690b71b6442d41e983d262a21e6d74f079927f616f82e1222523e623b88f889232bbc9ac90cb09224e3a246c48d13f92836045808f02a1205e40b95f2940b0c0c494830692bf506c4af4a03940628141d583b11635282e1a183491585281e503834506862a32503ca9f069e2e1a500ce691a520a8a4f0c9e1140d1236500848d09264b5a504c35315f127864f0834f06aa326a503cbab17b60d4c5464a05981e0edc59e4a0396e232741d48c3a8a935d3c2a44a01a5d64b3c24c92e685070a0c56549ff97725ae45d249fda5f64b4c24792e693f303a40eb448189725164240823292eb14ec0388fe4928b2514968495f956e0cdc55448ab91564b3c20e92d8867f2d0419f8b2292b727f44fc46798cf22b0a4a7c975152512064b2894f12b612044af49fd97360ec41cb8ba293f32c2457b8af893ef1e3caad4921a60e24847fa49f5acce445c8cb82cd251122de3c79519116d27ce55e8535192127c653b853516bd27be1c1830493db0514293489f8a76227a4f5c1e5156d279e28184091c0d2766296853b158d2756a9c96fd1b6125864b081d8938f0f549f549ab9bc207bc323870b28ad26a69029195046e3fca4c9c09f014a00a2397c3cb0e5e0f124c4c17727d51ad61af86b487eb61441fa9223046e47424c3c425202525fe7fa932d087e4c7a4b9c973048208ec8a449739f2e08d47d6495992b225cc8cd82411ff125ce12182471f2d25669639181048a3f723f4c7e92302452411e919a8fd31fa41218235241124e67fc84291fe124ae21d84232621242e0b983dc920b104447fc8ff05d30ba421e8427261923fe7f9931f08564c2a414c829079523ce3b6809107b916968c592f3048a3f92236c5a508d9234e84a849f25f923267218298915710bc21192cc9133090411a8fb28fff35643ff4861816602d418844df83de032403b84df10c121a60cb885e909316344c2484590920f12403c2f90a15200e4798dd68fef024401440418082591c469802885630ab415883608fd707cc06947e9a3ee08e496347bb8da6249a0e5c1cb0fed1ed68cc8ff7048a4cca3d8d05b04e2459a3d3c27704d641e23d1c9bf16260ebc59047a18ac215bc580478587422c4a3b7c395075a2caa20cc08308310d2e2b6834a8e0b52dc0ac46e7872a0eb4588426da492426c13691988d4f0f640fa802903ae03a419544bf897e1ec233ccbb1067a313212bd2f9048a46320eac0a903d60754a5b8dbb01a6120c12b4657815236ec2df411982321b9a32aca8d17560ce45c9463b93562eaa2dbc3e71131163e5e88569160515f6a2c8eb28977261c1e443d1894a52da1a5c57316050cd6211843b25b90a663c2829913b24cfc2129356853361dc2118806841b23fc106834306962b02106c20d0145098e0228ee884c310bca124217a3f2460c11c92d4841b0d541a88a9680ab0f5c0eb4023866a163a00ec20d00460a6400e87a30cf25d34066805504c608340118299019a00743d186792e9a12ec02ac023003a1e8c33c8657287e16dc106898900aa085c130885f032e209c3804217841a008c14c801d0f4619e4ba686570caa50fc2db898900aa0f4410b81970af9085e10b854f078915f60118989003a1e8c33c83d10796153e38082f91d350f463b982ab8d5e385a10bc773019e217c002838f0832080c09786a6803b0074011820d019e031c06689890532015410b83d10556012405784bb010e590ca3b81f10b761044a4484fb02b10aae10b8023041a0334155826287a3085c057801d0046083406780c7019a0a641e8809f014a07c420f96110c750f460118217041a033414c80552dae0f442a792010af9153e011820d019a0aac2a743d18046085c2db820d019a262414c83d12c8618ee2a784ba8aff0fa47d2457d913a4c2210bc01d004616dc10680cf018e015410b80490afa027c0cb885f27d607c42e089848afb15f410680230e0a398c14c8055018e033c2db801d0afe033431d475d80621ed2382c01d00460a6402a857d041a031c06785b70afe0334a2c875d1246057470195730c3115f610680230532015406380cf0b6e00742bf80cd0f3e50fc33c865704c2217c0cb857d292d085e10680cd042e1d4231dc63b290a16dc00289951c0655ca19dcb0715ea0cec57c457f810e590c49c94770b76098210bc01d004616dc10680cf019a0aac10b885f0e0a15fc3aec01d041a0334a414705841a008c2db885f032e0074066857d2905085e38282ab003a008c10680cd00aa071c0338e030cf21d9c3cf8619042e057230cc19d0c320f2a382c2ab003a008c2db820d019e031c066812527d6065ca41857d0c7704942bf45b78ede1e0433c457f9cc605622bec023041a033c063829900aa5b5c40187a1130221141b1454f915609bc92942ab803a008c10680cf018e03344c4829900aa5b5cb0e80872c865844a3b85bb07a2098449c857d0556153c21f84412b36227498f454f8556153c13c91c7087a47422a7d323087a4cb2155c2ab0a9e09e47ce843b1f3d153e7f9843b1fe90aae7d182791ff1098603381250831085e3dd8995002625c4054864912b1007602a801d00ce0984011820d019a)) (q (ReplayFast.packedGroup 6 0x17641f88f2f240625cc13e83ef04f204f47b145d98e0e4a143d28747003a276404e87b9091a17642f486210bfa17ec2fa8a4b29aa1ecc0f589bf11fd1ece05780e50a1e0adc12d83fd142d1766256848d891a17643e288230f651f1617098110f8a08141d3918085c3462c96182e125ed23a6312882314924bca44fc89f30211766246820c8a1f039415c448d8a1e23a4383967d091a17643d9d18b286a4b0a2ecc5d9153214ec60e45d98e0e00744ec809d2cfa1ee494280cf018e039424682b7057201bcb7e94ab0bb21ecc712944a91d30074383850f2cfa23a4b6d875104f22482474c74d0ea251a44ed853b11d203a454248e98e9a5b6c3a8820512f1143e2878707003a1d342fa83f111d224ac2f49429034e26f41d4889d0f46026c3c649bda106460413d92c8925723a431a850f0e0e00742fa83f1013a24acc428a9900e22e0a495c0bb250a621403796fd056e06a475548e98a1e1c1c00e874d0bea0fc405d892b0bd250a40d389bd11d2276ea34853b07dd23a690188e914f926f64df89731e6a2576b6996989257143c00e85f507e224aca5b829e9257257c46687e1189657940d48dd88a1f08342878a4a913f25641d387c5913e26f231acf951fba09dc7b4450f817617d4c0888230516480c10289db0f190e261c4838b04b61f1206cc0d701b24a9a008c011073f0f6c52542a5a55244c416691ce81c71bec2878a5e802361f4b638011003a0324068829b073e18941b4836b054a1b6409794ab0a4e075cbaf805f04c62a7455480e3098a34fcb8294a3026a0a5c31a863128ca24ac698850a92573edc1c486bb309a1c3c3d442a5873e0dac1b4892b1a620bdc175850b003a0a6c06880c9019a0044b63987d008a00a476181f507ce62844ae82a492570e7cad080cd15ba02ea2dbcc4b09890e7e00e80112d8e61f41cf86cf0b6e1abc3ce964d013a5074495812f295637c402f826301c6142a495cdb109ee1ef428045b7873e0d6c06880c9019a0044b63987d0b6e0f2c39781c70b1516de1cf835b003a0a6c06880c9019a16dc54e892b025e37c40eb8a9f07e2375c1c09420925716dc02f807900862a74131801d05360e7c36780c9019a5b1cb0f8de5068e16ec14b8c4b0a161beca1694ec8b6f007414d839f06b61b3c6d380d10192033400896c730fa2abc3de804512a200a476183e72d8a0a5c1c08d60873f0d8435b839f05ee16dc131850a8b6f0d841cf82f72d8e61f42db86cd2e6e011452945b7803a0a6c1cf80d10192033400885b712561ef402289511d860a5c4dd895d8b6618e4254962092570e7c1b082f714a50e7e1b086b7003a0a6c06880c900220e7c02f826327aa2a7403c829700860c142839623070225742db439f86c2369c00e829b019a569455887bd01760644b6a839f0cce0eb44954ab1803a0a6c6d380cd155f56940c88aab895a132a152cec3003a0a6c064987d054a26ecab44aa9953a3be400e829b01925b1cb4b953b0b76249cb704a9f86c20a5c18c872f0be92a76c46987895374a8c16691c694bb297420b4a79975613745d6420b947a03cc33340e7b0f610bc9e040bb8176082c0734a6ba65e29ac99646a7a3a644d416692ac87a70f4c3534a77a50e0b3488a4a6b8cd24c7a3fbc2e12fa51c863909194855f0e3c15787f68a43471c85f827b2731082e13e820a832314840c8827b04fa465236dc6db22e929a62f193b48beb412c2fa4a678b7652742954a6586fa0f12531d351059e4a42530c23926650ea61d48c07162a0ec46114a5f8e562502525c01d053524ce18a837703ad1ba6176887487a7007c52581d6876f24cc37443a98752321c1db8b3687530ea41e94a15942a466a520d69d14812976a3e858c94b71f84262428181360a0252cc4d730dd295e26b8c3694ab0cf46224a23afbe288a33cd6e50c8619e2529c6b70a1529460cd819703ad27e62d894e081cb03944fc48fd966223f2527ca7f065e2a0a526c1710b7d2526887918f059a4a02199c349066503a64a480e894970cac0bb9510856b2e041118b8681d32a641a78c0680ab5ec434480e901ca015415a4a498146185cc524a47b01e2eec3088bbc948b18c42394a4386920d0c1988aa69483468c5a990568e071e743814a07940e303a4a4c34906862ada318c63112912536318865f129928fe5dd84dd177128f69588ad709a22ba251dc4711e951c5ea3d813488fb11f438b4a3985960b848ba4a3784c61ef21a3ce432c3e197c342420d841a0d1c51b83532eb128de7608bae946b25dc1b04a318e821c02517c4b112d528b61dc83ad182903b607080ec945718dc3198940944b28946e0454f8ef21dac2a74a298eb6557a513c5a10f11061699090bd030a44aa47cd5a511f1253e8638185226119e64a78678879b1b3c1e64a1b944e2a3c50d8bac944f2b8c56d49d98b7616cc310406f93b201bc56541ad9546322c1a781ac944b56949fb49a3860e268c18149ef8c6e531c4f782668ecf1dccba889948e031dc43b387008ccf572c3338b6c92bf257c5c8446f88de2dcc30b8b04944713dc2804a1f88e2131a50ecb4d168a13545a54a1b86a62f7a50ccb4d0c262d3a50bc6d30a9112ee1be84ba942b285416f82c72201285694682cd2235284e820803520b12686450962a901b16444d04161ac6a0582267c4cf10191b9e1d386e692f7) (q (ReplayFast.packedGroup 6 0x1adc01e834f193a04ec09e86dd0d3611dc3218f8d0d420af481b92031f4a401c0a1867f083a3f6480882f11e460fa201ec6b7007a341c03887c4807b1b7435b869b08ee0af410383e32b9a190c0388fed1fbe3e1414e803d07f10f8e4ec85e90b4e18842fe920304f609bc3c690ef0292594a103c6dd0d6e1a6c23b82bd0d420f8c3218071080e3fb47ef8207053a0fe6a6b83f88d4317a427d86210bfa17ec90184f50c8611d234dd4690b53480c2fe86210bd21d421f7c6b70f4a1e243ce86cb2a3618821f1c0711fd50a7635085a90d3505a6c08824b2c92092c39f879f02d2182c296829d1512137436687891526169445683ef15050a7629d879e82d32a3c2988bcd0d9a1e245f096e5175a5a547a187d7284e0f8c5cf8c7717a60a74416816928451e7e39f8a8d027604f45ec824b0a6a2f2c366878917ba190c7c686551756044c7a183af2df11cfe12596490496182c39f852d0a762a3c54484dd0d9a1e2454985a5115a3bfc541473f8c16092c5468bd90a6a2f2c366878917ba2eac3218feb03c65fb421e87099066229c2d246f9a5d23f8c12291888437031c10d46f3a91a3a6c38484b10d961684b73825d0a550cce1998a4e85830b0416d92ae8c77021c311c28f2f05182691d92eb04de462219eca43067a2a5c19b8a94867b0d3c19e8bf88c0b459413991968b2b22643d9447b8b2a25ba23cc27923ed0dc605b8a4a86931374aa642c38c862e32125c2c3041a092c1618c673022227c4114343a82a4f5429185250c0a5b9a125c2c30496189468985e729ce188c3cf85f90bf60d0c56e98111046148c10284f92d690d0e68a847b041a0d248c543319fce08dc8ff432f850a292a161c24b065e0b0c633824b065e0b0c1988441087a4ba2198cfe908763f8a161c2c30662007431d83428587179c68a918b08c60b0c1a4d2f504f609bc13c908d247a247c9614331803a3cbc2f386210662182c38683490d2a0dc21a4c6950a762eac5ec86af074e078c5ee8643116d0cc637986f908f2292a197c24b06620cba1a1c34306910cc600e83310e7e226412082430c1240a239fcf9f048e08ec8e8914f0c13179c3434331803a0cc41a18a070a762a8454b86af09ba624455288ad07df20dc1f143498bce18842fe920286870d0c61b86430d5e30ea1a1c53b0d5e0fba198c33106920d0c3048e9b291a2a9c55e89770a5a0d0c1a4833114162a9c5258ab9076a02dc097872f12b11826102801d0bce18842fd80728b4b190c336432f803a0cbc12585a5170e29f45c481e509ba5c5444888370c121abc5c6460987c62e022d2c01d065e092c3048a8d151e13742d283b52fca2a0a304c695068a2eac3578609076a2ec2304c345003a079453c8bad17625c54321888729f622c43ad860886e32a3454784dd06e216963578a9286e30ed43218609114a19b2197c24b003a3cbc34a85a5291a0cbc1c88371151a2a3c29684dd15121abc549873f14da2a0cb3d8a8b0ac65532197c371151a2a0c296832f074e2a2453f979b09f250522d2c01d1e5e179c31085fb06e22a34541852d065e2a24a558a7e86e30d1429d8baa8497092c1b887b911461eb42d294bf23f9228e12583710f7218ec411489f840a3e54220918e912b5c8c03886151fd11ee6c08801d0c4a319a1b8c20d04970dc412592f725e21c1c3d28e1725ea1cc400e87ad0c4217f48fe8be117ba43b45d8463b840a101e7ca843d2311092e3d28e1706e2092c2038f2f003a1ee438387a5112a0fbc31d48958a7601c461b94e318751f167f68fe70e623faa203c24b06e2101c00e8707040a3e5421b842b230646142c4c5e93131101e383801d013a00743d28e17080e2a4c5468a8f0c8614b497d8a890ac615c4545967b14d9101e00e899f0a6a14ec5ec8bcb17ba283c321919126020b3c1e583c514964a0c0f5816f016e0adc1ba8406891b14ec61d43718f4a092c2468e17003a0e442c4837113c60fbc1a78c150c8630421b8cb8717120dc45c045898e0e182c2c4977c8f67228c7cf4589803a0f2c1e2858906920d0c5058643157d162600e839112ba02a4b2590770b120dd41f889fb066512363d2824b0e0e1ee470b848d003a3cbc31d83ef0a760d3c607463b878a0f2c0b781eb003a480c2fe8647046254c405b872f063e0fc4b42463592ba1d42246c7a51c2e1c1c12583cb003a182c1c88a4b016e1cbc246964b0c6a0d241a18331157a2a9c296812f157118d62c48333068a04bc31d458995262a3c5468a871506190c0f3864f2fb9123652580b70e5e0f2ca5b819d2cfa142a20dcf951fba09e47f542e1883623fa125c01d0496189410688e9113e0b82205c8952301092e24686350152029c125801d0f4a1d1c3dc80cf018e292c2c487b30f8a102c5528c3b12ea2e32205c40b02fe548c32947c5a31a4b1413c92fa8f670b844df8817087a3f7231ac24b017618d42ecc43d0321092e00e870713b21e943a3809d0f72267c24680af0bb2029c05480a104961ecc06780c7149616243e285e90c4216842fe85fb08f65cdc2828297142e102427b88d92ca51f163a896db07de09e447347b39e5e02a4053801d019e031c52585890f6617a42508621098a17f432998188f670074b6e8751048209e449283ee84974a1406780c71496143c07282b70d9e092c2a445d9803a1e943a380bb0bea) (ReplayFast.packedGroup 6 0x1492065c03d003a032ca4b812503de0c040af81b92906092c12a84c6819700f40dc81ef01a600f44919497024a032c0f783012e7605a424080a12cfa06da0afc1c303a2057a0dec227149506e60e094a882d300f4aa78a4b037200f40ae81690e0e3eac145948d1d360e7ca41973b12461154517838f0f3a0f241d18958837300f41cf9483037217f44d541b9807a0574085803d073e05740b481b9047606f40f78a4b051a0dd608783c3021a255a0dcca4b003a248c0f780b7049606e211dc23b0b4d09562fd89848497267c2f3950882d30c04525824b0516004c1cf803d02ba520c12a804b02d226ac49780a10b62100212ac03d04aa048ca4b425584960c049ea803d02ba043c01193cc84970c047d541b984aa1a82032c0a70f9100f61dc824b2c920ee400e803d1a2a092c0dc81430552019483b41b9837217a41dc801d007a092c1ba83a50d6e267c31085fb0d1e1a621d2c03d03720dd42f483b9003a01241d287a5133e2764b3e86211c2e17042fd80a10d1e285c9728679271d0e961d283b886eb16548fe41b9807a0b840dc8143007a41dc01e824b0372050c1dc801d1a2a0aa4032c6b703fe1e944cf847900c906e601e82e1049600f400e8407037202ec2ca8751057a5b6c18685df0bba09ec3f390a5107e0f8ca1c41b9849600f400e83b9080e0af42ca81b92db60dd4815841120050dd6125801d077200f40dc84072db627642ca82bd00621d4413785dd083649443ef920f2c86594c9f08053050a0dd410e830b2525106e15e859508230dcc1f1c3910c8a1264c0d41b9880e16541f196db0c6a06e415e874e837306e48d244079fca4b443d684210c4217ec96d43ef8bd252c2194d6fd082259dc30183288773007401e83b91392286c4f084dd0d310ee6180803d0772050c1f443b9849600f400e830118ce0b8402480c71a2a0af450d8a4b117e0a14b7e884b04660ee43229711014212842528549005213143b48771096601aa1f4c3e907de09bcc0243ef9f8e49ac21f925e87d35b448e143b9a75640ac91291d30c7a087c7954301803a18920dcc1b926b1030e33180c285c35e6417090290862400a170c43f08664d5a154c2a9139e09e41379246855318148e942579f3e10b48d940c381860a5a0dcc279260d05a623d89ca82870a2c52540bf898a292a01ec01d007902b64dc853b0a6a2f2a01ec3e9049602fc35d86b704ae0b840b48013015a00f47d581430372256417f82a705520ee418094ab00d2264c0d343018602092a1dccab50dca14bc1dc87d714ea40bc12091d6877329cc1dc8ae083730fa412580bf0d6e06e456e43e9815a092c05f86b7117d0c0635b8adc84af0b840b480bf1f56092c35b84fd07dd02fe18080bf04ad0f36429857e86030b8438380bf02d225641e6824b06020a9c05683e902262cca1f4c6e30dca0fa21e6c2e10e0e22fc056431f8516332a05fc0bf015a0b8438388bf2dfa2b7205fc0ad05c207fc383839f049622fc52582930522089c1e680cf2f2e02fc18182a9063e0fe6024850a817f07fc178804701ba509c05f8028879b02b4170816907e211ea170c2e10c490c7e45f8a4b044e0c7c067882486633664145968e85c3092c35b80ad007a05a42cd8331149617f4125841b06020c1c023839f019e0f349ea86210bd20b843a843cd844e0c7c28983cc8663106c056803d02d2092c35b8013073e13d42cd80658606267c3d285fd07f20cc420380650eee217a27ac99f0f4a004c2cd8479820a17f41f89871008e11e4050802900d206da23cc19d0e325ddc30c89770461106e20d8169015a17d41f8823ba40625cc309827d1ec608ec824441b82d200f405685a90d360fc490186132dba092c35b85e90402092c20d82f106ea27645138267001e005c40a83c888371e942f4824b07e2080418189fb13b218844dd8a270bf613ec08984f50ab6106c53a84791f411a6e34d81690bd21a1c0de46a1949602dc14b45a9849605a42d4869b07e205a405692030c265b7234dc763086e25ba309c235048209ec7b245a98bd2276431094290d6e10042fe8303001e236c0de459bb02a164c23c8fa1046a3ed223cc2410476454220dc531069e29521d2c6b70495095e183824a815b02b40b48fab07e200f41d282570b261be2056c62504961adc05643318536066c0cb829127be027c39340ad866202b4285440793464f1a1fcc78912ee1b24b73892910bd081e2f48686815b02b40b48fab080e0fc410383a507f216a2203c0ad2c92092a056c169015a169c20d861313b2166c9018407046e11e2309c613080e09bc13c92348c271f4c8c845a7931626f44d3919087c723943b88788815b0f8c0b485a70662184c04e89d9033a011cb2180b71376021c056824b05fa0e7c1f880cf3032037412a893f147a00145114613866226641d245a9886e48da198c03d02d217a434383308b4f05a44e583f124061e3413d8406883b039415d43e38a7600f2198d8190b260cc48c6403d807a27841f1803d02d23eac103841d15d22bac309918f04de0fc491f441d82d20f8c01e889487f313ec1f7c34315b9050e09e813b0286169a1f4d1df048240d21f1c625007b092c01e9648840f4bfc7f582452321050e1218f8a807b050c01e8aed15d2190c2d481688287092c3c487710d62385a01ec16904960fbc01e834f1932))))) (q (q (q (ReplayFast.packedGroup 6 0x74357848501b207bcab686bb09f213fc2f5836308f6048c0ac962100ea01dc0c180211d66199430a83d306c6063c00e862505ba28543a082af0785060e1b18695003a060c37686a68e0b061c33346a7803a1894b7786a717b2185c68246a78d4e5bbc334874a855f01dc03a812307b207bc06680c91496075c25489570fa20aba0c1c6251492028c61b8b871636303c89981832b55199667685331a09116e36a969700be116c2d5448583de55b435784f909fe17ac00e96290e3a500c2ab81c703925214234962104021704119845909420a14b4b86652276004c010868f30e503660f7956d0d761abc27c84ff090a0ff406c45598192032a151c5390ff903660f78133003a1fd40a7807513be0d8c23d83090e0a1564524818f22664e7c8e892ab01b21f04a3a82a28ab3156415291391d66208e30a8cf28e0b0d8c376c20307a70c4c18b80c907b20f4a223c4dd0c22111c3764559902a0cb42ac87050ffa43b240ac8150a725bbc30b846f0aca2f4a40accff16e51ff6784856516c11c16bd58b408ab314e431286112ddd12162f581ef2812588438242e7aa7a07bca42876d02b2047c2ac812119ae004cc19887b1bc21214115947d04b60b9a3fbc7730d411fd6a9e81ef290a1db41b147d397b22ee43208bdc8f9315ac2b88bd08f8b50b418b8dd88f73264464b448f891e3df2139d2010ffa09ccc1247a3945a1e8a34dd05721860b9481f4501875e557a244c69b09110bee28182fb0a0104560ca81148f6755843dc8cc68ad344ac9c991c524321d8495042c7a58a4634163927e86970d2c3d98b08830315a40c08b4b16e2159c5b247b9aac22ddc2b78d088f6715bc5ee47b1941a0c423d3d20714c246623cfc23d238d15763b9855c8df32ab462342478df2091c80f82431f39091e1238241238d1e368cc82cd2515002624380088ad324d42b4478582e2579a3bbc78f22810a56319829488bf024422f476f803a28ca3b2c01d14411d8e00e896880830f5c020474f83fe23423a4c93f04c90a26144960c8e7f07bc47942e3b08260fa08cc33902310b5e5ea856517b506160c28b6f16ee158c5b4426d85ae1ec4136418985c6062c0c4903c8e573dcc12290be8dcf3cac01897ee87670ecc373839b1651102e007941686eb188c0ec41118222040c014418586ea15c42b28d02828f051c0c242e3a20e4b140c3908285bb0ecc1d38b3c80fb01f40ec427194b6030a135c27104d61d9216dc6e70f0a300214ac2952e690b5e3d3826c84d709dc135907484e3415c8b1827123290b562b08ae685670b6c15982d505ba436a16ac2d705aa439a16dc40b13fa464c17190d885a75f3cbe886e30dca4e6a159c2d905a60b6c88f40e581ca0aca2b4d78d0ad11c86390897e8c27184c64f4727828e5e72390c43b087a3fe238cc17f1861197e3f784c30cbe105a379d1db22791b4e21d8fd681831314b6b80c0817b02f423887ee8cf319e401a803b20ad19e686f8037207d051e33c81468d9733d42968d068d935ef481646b986ca505456e41af835e0d8a358c3d92c090f9e0cc819507cd0de618b837903b11aa626e880c8d3f298c8d1469b87ae0aca345d5810a7214ec567445d805202f422e437f878e0f5c0eb837f03b11926280864909ed15a6660856919f919e60c4818b207d1926be0850a8c7b29dc16f82c721f90dd61ba8d088c6b2f8c5ed8571160d14665ee8bb117c61d2454944c18d1626dc1b441af8da606ba060c4c309820304c1742e185c2146431a84350882400231ac519269a10dc80f461987ae0e72309c3b11a150b2616490de8c0b27c429d852d14e5175e5c3857115e516a60d48502817b02f43fa459ba04608dc90f4595a96e07bc069886102b1163e36f829c8aff2b741fa457d8f42163a0d7c1af06c5104620885268a8f05340eb441988325eda28cc43d085e10ec80244f5a346483411b9000897307d419544b590e240ea259c2451fe51206ae08be088f76304a0a836288631da4218447985da39c222ad003241e08dc8d244318ee21de44b04421a79e0adc08f8158883703acc34441994725ee2165c41908360b2c83e441ba55e0b1c8ea4419a6624a24167919688231dc43bc877d12c10e5ead293d501850e0e39087f723960b8c86f433b96fe2bcc1cb8b8080fb18dc1c1807d0a8d0cde19b833a867f1dbc6318b36866f0cfc1a88337164d101e324869e835700140eb81ab017a00a2045c08b0bad0fa6070851887c70fa41f18a6e87d30eb4496428385063202187c78f061d0f8e1d78a7a82d30e0c0b443b9825a0304be343a387462ec41d38b8c876b3204b798cbe874b13ccb3c43a3876a0ebc5c043758ad633ea19ec57109690cce4f9853b0a5a2ae2194c6a90d7204d211dc33d066657fa0e1d3d5045204bc20c81f48373122c96f41698c6e1caa0afd53b065100f6ad0803c8197039415b403d807a553c065823b1d361c1c01e81b902ba525c52588b902be0bf41e183cb0f3a1ab4379415f819608ec74d803d02ba1c1cb9d8455124652340af816929060e2c0e186a1145e4f543ce895b11fd070e01e81b903de032c11d8e9b149622e40e180d2847700f40f780cb02d208ec2be83e88477292c01e81ef02ba08ec0dc83748497255c1e1423b847605a401e81ef0afa0aa211dc0af007a06e4c2181c3810e07bc25c41c189f6) (ReplayFast.packedGroup 6 0x1041c8801d21020d7c06c850500ee01d407e83db1a2a3acc01082390ca2072c27884f32c6a02541ee87b308ce14e426582dd0306199207ec04105d60d7c06c8505029e0cb407e814709be004c3b1896521da25520bfc4810f9211ba0a3c02102f2194207ec133028e008407e4147a262473c95493a9007636046df40fd80ee01d4236870b149503ee157817f035501060a380af0082277c06c8505029e0cb41b186b10612074407d80fc83a301dc0f784ef07aa0f749f5873f02ee508442d84c513a103f606c8505015e05e406283b72e2e007403d80fc8357207452493ad22664744a6992aa828f0f2c02089df01b2141403b814f06c61ac418480fb09da13bc0a388031bae1c2c0ff83dd02ee0f0a0a3c1ef04060ae41bb89c681f707bcab6872d13be0364282801d018a03f40a38a49031e4eb489991d101f64aaa0a3c0c5003a20747eb802105ba05e415140fd93be0074157818f0dda3aca062c20302f2397a020c0d90a0a01dc03a814f03de0d7407e8147015e01042d885b50bd20fec118874d2bfa5b8c38081790302031427798ad07ba06ac0c4c08f0d4103160f7818909ee0314204404181b214141ae81a9065a053c0a383b7015e03f403b807503de0074b1080ef2bfa5b8c380887702f201040e884ef07ba0f5422e93eb0ca6023c13541d183520edc00e807b0311010606280a1132e0104204817c831306a403b8075026606241ce919922324ccc945826d281a0c7c3d34189815e0e24525417983de13cc46b83dc828f03640bc85e9028d01060628513008105e606c801d01de051e3808e17079503fe40e86d32e4d03662f584ff01b20574b1080ff0152074a07fc01d0bd613fc06c815d01de5884ad084f901fe074413486bb0bd60574b10801d01de057403b81ef02b602bc0f881790142048c092801d028e0a940c2818905c60cdc2b887b906a227320c4c18908de4bca0a3c01d058e0b8c19b82c909ba051a164ccf30d06184c99542c7a58a463413b908e84d3057403b81ef02b602bc0f881792b42048c092811f003a5ec4011826912920b1c4fa81e985460b720e8c0ff003a17ac27f80d902ba03bcad084f903a21aec06681ef02b6057403b85eb2c42007407781d105e607a4152812313920b8c19b8571139a004cc4381f12bee05e414586a9309d0a9609280210ca205e40f841e983de056c091812502ba01dc099801d03d207fc6f295f703e2028414585ae83d306bc2b482e309ba33ccc43982083a307bc0ad8123024a047c0e881c7124604cc00e97b100460f2ca0187430e8225ac42481af03d209a6524818f25e507a600e8949128e213c4058669102a199435341afa31a49fc97c910d3106503207fc01d0bd613fc06c815d01de5884ad081ef02b6048c08f81cf038e01dc49184f90d6e1abc352948d1d365ec42ad83cb015e0e2c0f8839d014202bc22e80ff035e194c39341afa77627d421d8a1481ff4c84164865281df62643de40d989fe03bc0f480ef01b20cb427f85eb0d2a07bcb10807500ee02a4ad0880f034e204417c8897002622144b889631d9e2552077c0d909fe07bc07f86fd0d6e1a941ae80fd035e053c1738269015e03bc15242c99d3e4464065878c854b0074152844713ea0f4c31e9175059246521e9c6a90876280c50a42a587a6111c152843b22710f4e990912b05be4712173c1af029e03fc07e84f931820d7435b86fd01b20cb400e888505ce03bc03d83d281df13e4af2954501dd0f4e442814f07a5111e2a6855887a707bc06483d30c320e740eb841382ee242a1e9d333265610ec99042e78d6e0f2a0d7c4ff0bd607bca9e81af2812034a0d7c4ff03de056409080ff0d4a1adc1ae842101fa13e4c6086fb0dfa03641fe81af04d202bc1e9935f082627d44df85cb142909a607f86b701b20f2a0d7c1ef065a04cc00e888510f605e41e5807b035e0b9c1d1407b920e1c6403d880d0a5a43b207fd71701fd06be3da919925164464a06933281ff06bc17c80af003a42041ac86ab05de036419684f909fe17ac34a87a901fe58840a7841104d203bc0668eb30ca2111c11ccd591bea08e47a044478192588400e87a903de075c0648075015e12a404883dd02e6297450f845f2ce255644b586a081df13e427f962901dd09a60578d1501de09a48e7880926551046a44913b08b61042077c1ef11ae03bc1ee426980da00743d483f7030a111c0668d1503de03240eb8d1500ea02bc254809107ba05cc52e8c7b04d25a2207fc1af05f202bc27f80fe8b97110449c41af81b217ac35f86f109fe56840d74485824605620d7c01d0bd627e430e86bf0b963abc6dc832d0d2a0fdc0f78363035e0f6409189ab02b207240368469090a063c75986510ddb44e441182dc8ca30614adf853319e22aec6724485855e061422389072dde185cae34447888e203207fc1ef2a7a121206cc4f909fe07bc35786bb2ada03fc06c41e983d202a4af840ff8bd607bc1b1847b02460564b1080a90ca20f6401080fe8ca3345439d80fe890b034c1e9c1ef2be20124050887a83070f4c2998c9b16de060c5fb43d399222d7c5fa81838ca23c6206cc48501b207bcab686bb0d5e13e427f801d0c4a060c1b1847b0246056403a80770dda00840c782dd07a644e2376c363003a1bb415742dd9d66185433242af8c4a0a9452493a48307)) (q (ReplayFast.packedGroup 6 0x7407740e3812200f2062c091018a071c0f795f8818b36ec1e18a4b08260256142823281230e7c0bf8095012202bc0a781550042007431286fd0a0e05e437b835d013a07bc06480ff129617dcc4696bb09ed025604880af012a0d641ec817f029e0554064846907b200840f7850303a2279a04ac39f012a05fc04880c5015e1af4355817f1496093c0a780c908d207bc0eb815500420bec4f3840901f503160578077029e055401081ef060a141c37480ed05760314b1283d508264faa04ac39f026605fc048809506c602bc0a781ef0192292c0eb846912a2104c0718a2b14cd04ce0bf809106c602bc0a781550d625b8c07fc0210a0e05e40f780c9028e252c0eb80fba7ea06241ee409586c602bc0a7815500420a1c35787790efa1b340e58506812305fc0aa8021003a024404a8624812305fc03b814f03de03ec1ac83d90192292c0eb87d1012103ee0bf81550042201c1e5836311ea0a1a077d1ab099503660ac812310ea108204ac6fd0a1501ae035846c81230f0c1bd817302ee0ddc4e298a080830ecc16d40218042042c0208091019a0572048c04110d600860ef80cd03be0084048804101b2043c18196210b6a16c400e81ef0fe2056ca4e811f0576052452586a1072e1dac2cf985e8123077c064839f2e2e01040f781df00ea01dc01096210b7209342da85b30b62007407780d90122052c27d815108d2104c25f8e5d012a52242d5913a812b587c32f80fa8123007c383815b038e04940918985056e024432f8a2501fe09ca048c70701223acc0c78205102e3f5c66e86e51c69008602080d9003a077c07787072e2e0fec0368095029613ec010948922761da42018411002625943b1891d12da0784083402183be02540a5804101b2007407787072e2e0fec03a81ef01920e7c01081d681f71c1c0488eb3031e08148bc82a305ba0a9421191c681231c1c0488a490ca64e32048c7070ef6337493e82c11d1500864f48091062208040109076812b5c5c00e81df01de01dc03a804101b207bc0ad8505023e049409180fb0b920c0cb1182ad0292025207dc123024a1c1c09981a90306004c0f880fb08c212a207dc1230352049408f8707026613dc2de8de10356063c07d41ab8e0e20740d781e91fad060e7598183103a175c0d542739492074a125ce432d2e1b54a4441df808200f2080c1df020106be37985cd035d08e6525824b1051010611c80cd047201dc0f78041021601d413996210b722042150c39f03ad09ce3ba832f046508e602082390216067e0f78159033e25ec525426d873e294211cc7cd0081077e13982af08560a92080c6c9020209b48e8410184720b3c7ea842d252d01ee1cf898c8083036402082a102aa02bc2ca8097021a04041ea95a1021e13ec07881ef003a53f403d82c90eae08fc0b181df0e9a26fc23d8a4b058e13148ca931d26424c5c993932503ee00242f7890483bf1d34ad0832d003a26fc525931f098a199cb6a81df21ea063203dc04102aa0a84057859529fa036408695a1021e13ec0a681ef003a0e7c4c683fb0e9a02bc196847b1496131432987a3232a4c749909317264e4c940fb807b001217bc31f42c98082055415080af0b2a53f406c874d012e043408083d52b42043c27d80f103de007420c82cb073e08fc0b182c7865a11ec52584c505925b543cc878f0d950a8602081550202043408780d903de3b941e182c707ae080c1bb83d505410b1e16380c704d10b26b6a958f0ccd0b1e2ca8dbb040245b215cd5e51896099c3928556855f215c81a42a5a36e4ddc167929884e710a422082391fa20b3c809426d859e4aaa134c39f14963b941e1823f0e3e05dc1348e1706c509ae2698c5484d31f441e583c32c9e255c0b989c5052d095e308867082ff07bc065c37101a501060bf80af03de0104134804910f60284b3e817f01b20104134825703de02bc024887b010e02840ac81212a7a52143b695eb19ae10042d885b51bc2105c06583b7070e09cc19d88fe84af07bc057804910f6021c05081592a7a521418281ef0eda502408f85b10b6a378415d87f70719074e43393be82ff05fc0f7804102b2521412b826900921d9c13580a103a607c2135d4090b6237843504269808211fa12bc1ef040211fc024808710f508e612b844108523e6a118c20f0bba29a20c2d1c7273209bc931417f83de01040ac81212a7a52143b68cd701b200741b183cb07861e7438f896b02fe17a44d6417f94960a1411996e32c9a1a844ab825d07fe168207ec3cb07861c7c70b40ef8bd203ba020c077029e03640f7850500820d6407e80af02fe13bc1ea83dd060a58944c4962282ff03642828305018b589406240fd803a0104840835906be036428284e1065a07bc17580fd09d613bc9fa971702fe5d441de818500261d8c48e896312a6259426e854a830b0e7c03b83d507ba07bc0c493ea82ff09a41ee807707aa07bc03a801d04620604050846d27d61e0422e817f1e1e36143828db682ff061430b817e846304cc11c823084d3004c48e895512c61f644b842399ab237d472d8db50ec23d02118c07707aa01d40f7846d27d503f6020835901b214140a7971701fa5d441cf81cb0402074e0ff86a0839705e40a341839d6644c48e793a5281a4aa20a3c07700ea07bc0648a4b0812075c1ee84f7011e16f4118867a81fb) (q (ReplayFast.packedGroup 6 0x1b040108a3d0d2a14fc3754269803a050436a96970d9a337436c86c101a201b432982b70546008400e8a3d2daa078cbd6826905ca373215bc01d004228f429f8cdc8567149c29286030829050615d8183003a008451e96d506a6337406883450ca60afc19682b70582199c159811b00da0abca2788310f96050407880d1057e1adc4d142c18042007451e96d503c600741598021147a14d426582bb02360344036834f068a0d4c0c1865319ba0afc1578777075e20c43e5814101e2203c16084dd09a2529c2b18cd485830074c118bd8857700741598021147a01b4b6a81e30a6a54b43e58831288201b400e8021147a0accb6a81e30a6a54b43e5883100ae01b400e8021147a0accb6a81e30a6a54b43e588310f8e21b408d8cdb0ea65aaa092c1250ca50adeb248adc85673d3c7ad42af8d02338c26e8cde811f023c9ce42ad806200ec7c442a3a31e10948c2427da26e09f48928437086a0ab213ec27d01a23e3c89b843d225d09f613e8f8f008a44fc0ef912f00be0a8a13ec27d227d0ab67c780d1227d0a961a6803c85471094893427d887e44ba139c80d312d09ae0958322836306c42b682d484d3007451e96d5030631d2132c28d1495045608a8bdd0ace2ee208ac5610a89037e06f811484b700841b5420b85e2082a126c30b18e508fe8c78669231108e615980a28373277497581b9211505de3b887690ffe05da116c769062e12220e6c07103c61e6430a90510399086e21885228417038410180210efe06647a241f1803e003c12d867a83df01140ef41e980ba077a0ebc1d7256e4a9421d92ae82ab055400841d781a23f6c0eb92a483cf1b3c38141df804201e20ebc43d255d069606485e082db0dac6e2836882cf06940b681668343068417b81a483a71d34a638e1683a314ec3c141cd869e0f920e5c1e30a6e1b0c1a98dcc835b19348d4419f80da00f20aec15d0f2e59a20aecbd90f222f6a0a4c15d03b103460108011035a00840cf969f1b62103403c8043003a1894c4c85e70bf628dc06880c9019a23843ce8a4b27aa00840618093029208ec3d681cb315e141a0d7c1af2305072e20f872f00f6064421792ba835b00840cf969f1b62007431289d92d8e28dc06880cd07b2275409784c52cc212b423985531be1067e0d68021146e067c0c788aa835f259c84241ad833e008451b80111289067e0cf8021035a5c4401080d1033e06b40e581af2bba01ba0e5d4ab12bd06be19681af035a067c0108a37019a00744af80e90d9e41dc05d83f1064a0bc428541af833e06b40109711033e06b401086b701d106b60668021146e067c0688a4b2b4a23e418095dd309e008400e81ac8357531c1ba40e981d22e9454283451705067e0108a37019a12b20c7c021002106260c48c8103c62b2a0c4c1e713d5060e010801d147a5b5419c88010042007451e833904d631720bfc4ab015d05e63f288a10d3a580c33e929c82ef0c6c116416b82860fd20b4c021043503fe47e80ff165d059e057811082bb18dc132415b82b657144a7415ba22e42640c3932a82b30af41b941518ebe2b620a7c5e90801052e5a684dd1695051e896939b05ca471a099c13309b2295a099cc1d09ba307a092c021003a082a091c8c1080104861d68c8a823f047c21f8986823f4ddc2139034821f408c9cd842d26d104360e9844112dd008e18a802303ad03fe26a80ff165a0e5459c40ff87420eb463240b5816a02e449b8e7881f7113c0b481d881c706542a340d98b1a105a062c2d7160d02ce52c8a3e812b17042dc8620812716dc1cb409183fe01a4014408fa4ce09bc8e5408584fa3e5a011c08f07023544287402180460334010886b0046053c01081ef01920e7c0eb8a4b012a05aa011c0210216067c0bf402180460334010407faf522db203ad32309664652010c0752e76007401089b50046008403a812303de0f64289801d1496121418882271a861892010c02105c101d601180cd00ea00f203dc9bf0f4501d603f8075015e05340f78023073e144c18880c7021a043c11f807b00420074525810f06c6053417081b7013a276437b86fd27aa02141dc95871d96128a042c1b32a46192203fc02103de57ac0ac812100ef0b84b0681b680eb008c066803d0046031c01180cd004607bc03a800f010a01dc0879617047d01de010807705f2622203bc02300ea021401081ef010e0364414407583de01d4086810f06c6209c1344075804201d41af801d0c4a0b8203ac1ef290a008401180972bd601fc06c8363079620a4413879d0a06188c07d4023812201d40578023039e02cc05a831101925312011c075012207bc49180e300ee02bc01183d9049a1db404785f48047038c048892300ea02bc0f7811f004604949ad815b09fa52243bc877d0f621a82011c0e300ee02444918075015e00840f7801d073e292c12680ff0046043c35a80c502b5008e048892301c6292c0f7807700ea02bc1cf824d01fe008400e81910bea169c0498023094e369c265411f8122248c0718075015e0e7c08f87b10be9047e010850a81f750740e640ef9016204a062c6252cee0a6203ac0e300ee01d40628091004207bc00e80c9073e292c0a8876d27d6075c142811f04660f7407780ff01f61adc4cf8707013a4f1c2e281670d4103fe32f8093072d03ee31288c881df1db42d4823881db) (ReplayFast.packedGroup 6 0x37606b87df0fce218c3e18d4701f203749c441e7a73a472c13c9326839f4f84a358d252add037627d827d02724e4205ad191230e122c827403fa21202d401f910e816b067c0688f84807f10ec88540398dea03d435186ad049d00ce01c8033007e3d8a048c04701ba0242034c4a100920224034860703fe53f40c580cf016a0c8a0a2c5c3038e073c0a2837704be0e320e6d3950e664e5a0dec6f90ca906d619681bd03760f040da86af065a079c11d41bdab4606d6225820c824f0d34093899282cf003400b81bd0a91052e0f5957f015e264c0b381a680af00740a58b47072a015c29b852f14e25c5c5a54057872a1b7457d8a19169a06d40a58b470d861bbc4628837166e06d402b8396836b2cdc348839482970e5459b8691072a07345a58b37036a00740a541cd803a5c5c1ca8b4d0c222cdc538835306822c9436c812f0dba2bec3128071039a0844b7e897d124e004419f8ff886830e5c1ca86c50a7e0d0400e8b4d0c221bbc462883700ae2cda1cbc02114e10e5600e83950b22052c59b8397004229c41ca8223069e2bea1cbc395004214ec5384395969e369c5a5438b8c8614021c4d3b72fca320a1c3cb830c8a2e221c0c56d17a10d961b28f7308463dba1b2c43d085642b2190c26d0a3a140a18bcf7d1ec609e47b5410985d6042202cc05909910bce2548dc1309d0bbe35686a3049e25da03fc07f14390aee01082ef115108a63a082ab0d120bcc114969b2aca00841b282ba845308a434482f301ea0c8418b95650577069401e42299496080c1f041bb81a200f20d9c10b15b9062e0638288830f033401e40f786c208a4350406380c606ea07ac7430e820762031c063118503562fd87870365018e06a8917086e018a06ac0d100c610d448a40639236018c15d80d5122617ac2c3879501ee23ec47b8d4d01e9018e0318389086a10dc48a80d1122d03de1c582ba81ab23ec1ca83f712260e040c3806312060aec465883d10fe062c48680d509fa23ba06ac3951206232c41d88630576160c2c284e51cd2035446780f704ea24420c3c903072a0fdc2c185810702244c0c383870aed0e5648d8903057613fc031891311f6061c24f85830b0215dc15d887910c663141c5c4f911dd0e2615d84ff1235062e2c1858103161cdc2bd42bb91da23ec48982bb123612642e8838790fe20f42f2890e8577244c47d88ed070e240c1c580630712160ca0485b10b6617a448a890f05ca0e5424382bb11ee23bca2584eb118610a422088eb2c3e245a1cac7310ba22204459858f11850e2623b84a107110e2e1c389030092244c47d88ed0e62160c2c084fb11de34442718477090e219447b887d0112352c2bc438988a223da1c3c8fb04f6243a1c0c9031226126c48d437d84ca52421bdc94303550b4632784d31cf90b3e1bd874c8463223c11842cd85a20b3c13e82cd03ad0b3e16788e286f70f0c38f874486f32ebc1118bda846b47ec1bc82350486486a1bcc79f2299064e1cf819286ef0e7c20e4375873e5c821b8c39f07cd06961cf81a484370e7c10d41ab873e06aa06cc39f01b1008e1cf802286c70e7c49940e5873e03921afc39f06f10d661cf850e84ab0e7c12a4355873e2912144c39f05110d461cf8630869b0e7c434433b873e261219bc39f12d50cbe1cf894084270e7c1094325873e191a191c39f0e9d0c7e1cf885e86370e7c2d64005873e0012188c39f0b1509a61cf826885db0e7c28942b7873e120a152c39f089d0a561cf844c851b0e7c2044249873e0922132c39f069903761cf80dc83b30e7c0ec422d852661b207dc2e1313206da071c39f0549022e00e84ca803f0e7c17b8265003e0c441b1836b01c624ec3b6401f873e0bdc0aa82010dee1bfc1a681ab06fa247c007801f078606643bf407d873e0384176822d01161bfc146814900fa0d341f480fb062a260a146c28f149503ee1cf86ff05da0d341f4871f073e0bb4070822d056e0fa43e280fa81170bb4070822d0622022c176836281170e7c18a80230116535414682950cee22ea188c15306d505468d4861109ba0542182c64f18f90bee33184ca85cf1b34ac3411b82361e6c2988f5885830114160417782ee446c17380d11f0d0b9e173911482ef445421d911682930e7c6cc828b002e05dc0a442e7887a445a171c04b1e890b76025804709590b6e01384591a690a561cf82950291085e06891fb04c2085a16bd031276211049d342d5803a008454742cb8e62124c66242c98a522b72163c7e11bb2312a160c05f03bd0ab64e191c8805f0ab486f802f1f3902167b180851f49064e04f819303ea217a15fc2f32a21001eb0780070eb90aee17285db0cfa504443188af080d0ade3ab893c845b1de411642a380c233620b4c39f02d1070e0ff81c2851307ac2e74269800a0a22131c1d5019204fc9e987732a5107061cd9512823f02a4b258f4b04c612b203fc07f09b613345ab410f823e043a0a0c02106c104fe0668079003a2aaa096c15f295501e60a08045004201e40a0812d0042098c294412d8282008436c86cd06d2050436a9697003a1b3466e8779004228f409f83550d1d01e60968078827f00740a086d90da21b54b4b8269004228f4b6a81e30d9a3374bd6877d00da0f9441887cb054604fc0d281c1140904fe08b851f1de604fa151c831117a00740a086cd19ba)))) (q (q (ReplayFast.packedGroup 6 0x20e5ef8be3175e2c1c1d8808317b618d41a44083975e2f8c5ef83b103c6020c52384d90ae619045148e7c81072ebc5f18bdf0762020c5e3864305a1020e5d78bdf03c62fac5ea856b0e260e2a037c01d159a020c56895a115962adc03780572b5a0ec41a4406f81062b4455b83af00de2adcad08acb029a5532037c08315a200745668643029a2adcad08acb01062b4407b958d1066229c41788b10362062400e8acd0f1619bcbf2866d0eb6182c39c86950dbe2b3c46f806e829b5684565801d09ba2b320a2c709289d03de04183af15a1020eaa58ab7003a2b3456584dd0106015c1d687ed2fca1594345806f1592026636687dc81070624565801d159a06d40a88acf0a22020a042c2b11335020e0428a99150a081455b8a4b01d20e9c8c0836b1b4e0dac1b086cf0f3a004454c8ab7074e2a14102801d0132015c8ca81eb0d5e2a8c06594cb0cc61314041835481332b2c54c8ab7074e0074566879901d20f7c41a8847150a08148ca8aa30cc6131407184490e1a1c7439e8ac8810b0e4400e8acd156e1e6407483df105e1fec54c8a85040a2404042809704fe09440c38a4b06d61e7401c964f0d4203dcb5f834d0275021654c8a85040a03a404280991202292c1b580392c9e0dac1b0879d149602dc35080f72d7e0c4c09d8199207102661b583610d9e1e741c8801d159a2adc3cc80e907be20b44108a4b153209441f8828f0356038c0f8871d156607045644085803a2b348c881bb047d00ee0ef94b6806b3d2c0454033862e021413d82771ff500b615689c104f2567a015c6330c6e0992000c035007600cc27f8000800705340a982a08003369c01d8033095e00d4001802b0dba13ec0168031006e3dfc7bb8f751ee63de433e8099029e17a423b83650bf600047b884bd2df61cc4a3388af10c6139c137850d0a6a3d9c100821300420832000c0030002150c27493e708a5026601b80311eee10ec7bd402d807600cc01a8da7005a3e7c27d8f63004252dc78f8df101321812016c02d20ae10f482c403380660c347cc802d20a500ee06880b90076006c02f81b2807700ac0ef4035828a065c01d815b0069065e0688f6080773d84068803b006e410c0adc43b0cf10516820803b142504ee16783ca81133d2c09f4035a1c600d482e40798112058403c40898336065c0ce80891da20c8419d4089944a01e60448a4b018e0d3425b96e7052d01765dc8acb069e320202dd6d70c02131a00ac18f00b601746d3807900ba016c00a87071b4e13fc0bb86af09f2523402280af263e4afc990813b028a017c125881b029629d20a2c05b002a06fa02ec14509fe1d3402d80150dc213ec02280af03de005c02f805d0fb61fa45e38be3179e101498a93130e624c3a0a2c2c1019a011402d8015047217ac27c814503be01743f4815b2b423aca0adc177265e465c0cf932902b6174c0d34145815e1f6c00b8144837f4c2c9918429263d0516057836f0566148c10d81bf0ee255f4757814505fd06ce261894d098d069e16c8e1880b7033402d85eb0bd20fec00e874d034e0984ad081b284c34cac21d9332836706cc2498495213906ce13081b3266e10ec9974261a67210ec99841b385961cc453585931981069e3a6932526464c8484b9327093e1cc46628615177d016e022840104c2116405780d10582077c7a5805b00ba1dac32c949f08e22534baf859f04e609ac0d381b32ff909ce99587a71d6509ae139865114d50986022885903bd08e618386e10e0e08e20edce9b03b5016602f805884bf008445f424f833e622c130843b25a9067e0cf8fe5049e4bcc972825f084a4b4416092da84bf4b94130824f833e03447f2423ba7fa06ea0ccc19503320a8211bc1e50a661e4c2ce888910de40ec3e586c32a5a10b456c420d95c214b457641f5908a069a046c4730aa20ae404641a986260bac0d441e7813e07d4136418386c60d6208ac115176e0e045eb41058a82512a071ca3506d5001e003808f8f5e17a42078684800f0c040478015000e1e940714007800e023c132891f003a081c3504007811e0414003801d0305001e3a68015020a001c15e81e726424c948ca8ff30e6200c42ee87e5114203e498f829d0a722f720f3c74d020a17a4a0480a91139060e2c486251b4e1a3a09bd3250e624c82082c10501a217a4a048049003a008405080a9040e0254c3f89d90b121894c0c85a11b4e09943509737303a531c3028333075a26a2082c0d10f5e041408980f9003a61fc2c4803d0d0a0bdc33396d5075a0ba2082c5e928120c040dd801d0142081cc3f826513de1a8207cc60d1b4e1892047c5e908c5001e0478007084e10f49b880dd803a1622047c0d1011e40dc7d3826f04f23f3c7fe80870c46050c48f82010bd2012407c802101b903e6175803c81bb0c0c132837d0981023e00387af00920414068808f206e3e9c13782791f9e3ff4100808702860bc417b8623005256843428fed04d6060a047c0d1000e023c21e91d4811f023c06e843d275d037613c843d2661023e17b803c800f1ebc15e937f273a4e5c8e5800709f64e242a1808f04f24c9c0a182f105ee487c0eb92ed06162802003c1e70f5e4dfc9cb827d01ba4bb48e5939d0bbe0af404780d10286408cc0c8137000d03768e5803b273a177c15e80d105d6408c0eb80dd041e023c11b8143243d) (q (ReplayFast.packedGroup 6 0xb54010832d068a5b945c486cf0f1203965f0878f03c602643bb803d106a0344064888d1b4e3a6c5ec89310a7602cc09f822527a6158c5e940999b4e0b545ec853b01ca2f340108011065a2f643cd9441044620d405984d1111a2f14b258b05142224245f0809917a5039607e832d01de20c43e5802100220b546d380e517b214c41f98d9701e2146c0118657177503f619680ef10621f2c16a81e30a6a54b421382231b4e2f62077c2d503c60f94a20878f17b20e4c5f040e5865a0b5407280831b4e0d6c5ec8b95288214c4aa940e583c612d46c9400d801a005c113854880b33704bc1805881a708f404140b58e0e020a04fc17d063d01fe090807e81373db42479448807f623408f403bb0b24722001d7870005008e04d80fd022a292c1428233004206d40f580b700460efc1e08123025200ec072803f013e02d41668103032a092401e40b5850a08cc1f080f4813f07ac0078017013e077c065403f807e003c00b81df007900fe3bc87710ed200ec1df8021036a292c142823308ee045401f83370d421f84155837b031606e201fc3bf0782292c05b81eb0076039400e955108ee00f4059837101dd00ee01081b52aa200ec36786d9022d00ee1e08a4b016e07ac0108285046604540b38127007e003c408803b063500fe0f581272a420f041df8021036a11dc08885bf2ce600fc19382bf2aca170c069847305ca02d2094c3c1077e292c0f58021050a08cc1b0836b0d9e1e743578133029e04c409481272a4104ce010801103d6027c065413180420dac357879d0d9e004452581eb050a08cc0a781291326032a094ca4b044e593c3504023813603f452580b703d6008414282332afa052ca4f800d002e04a409882270d4212e4402802282630d8428883688253061c04d80fd004206d42d34123813603f4aa88b85170d045601097fb022a0efc62583c114960a14119812307c2593a091c1eb02e2292c05b82a1036a1c741d2951d2aa2038c3508325026225dc08bce85033d04560b88785158a033406c803c81fb026c23b801d2b4204540b880fd17ba2f8426d8bdd00422a4c29d80f313a503f623b95a1022a026c2b680fd02e203ca07ec477003a02cc0108a8d17b21f4c0b880fd01062eac0f1866f0eee133c3af875b106220cc5e1830f0f9621bc45383750d2a19b408b860b11be2f2c05685170a2a10b4270952d0ab60cb445a40fd88ee00740598bd90fa61b743088625273103ce0f583910346044c1d1409b813656841a5409b824603f4aa5857d00422a340ee801d17b22eacc2294ff013619142678831106a20bc5e1886f10321f543fd828104a204cc0b1817b031a2e7407880f304a62e1c5bd86bb2ea2030c1088137010604a428241378e3a1e7404c84b1179606f4aed8b92826700745ec94ff106221bc0108a8d280604a4095c85d010504a627084eb2baa2f2a091c0fd0237552c58140fd8b2215bc3d0871d004229b40f282ab01063a243c9801d160a136cb8a8889108622f4504846f01fa08dcb83849915fe2bd422184eb2fa903f644588a708de19b458240bd878602f41e540f7826e4c9a06cc11302160d84023819d015e064a069c8d3260103169ea8298817b2e5c22b408d85ee0be428440798452186a033c82701f9015e03381c2803711640ba9233017a0ff4251400580ae001403c8459185248cc01382db135e05d43b984eb01b2003400d80bd07f6128a03cc01d000a164409f82af0ae2199c089865680af00142cb85910e3a1aeca0f80212ea2009cb6a813f147a1374268876f03aa21543338cdd075a38fc4d28ccd106a13ac3ea855b1106058c6dd809709425c7c0c640058b220074b78800509ae015c010801d09ba2b34062807901a6314419c9047003a135c26e8079018a001402b80d318a2008456685910f960232069c4d709ba1c7400e80d30fae32ba069c4d70042007426e8acd0b22046c71f813319865d444bb40c5800a007426e84d72f49001600e981f0b22022c05c802100f2164c0b8837501ee119c0028f4b0ee659e4b3d83a509c2031409584dd09ae2b346578c510d8e21cc3e7808dab7202ca002c591011601e405c80f7097a07ac0b8800502961194233801d09ba135cbc0811101a6031452693df1bca095409183a5123e1ca40468c7117e6094c066925281ef1fbc3b9952e818b264c06240d386ea02e40948289018b07ac1888f1e80f301e400e80c480f3007426b84dd196e159402b85910b261d9404580b900f21fbc261876b0ee617fc32d83290e89031626b859109ba522a03cc7e103d600840da819f0022034ca2580a50b76171c15481e700f1020e07b80c517b60514aa58082828b03143878bda81ef03dc062c14d0b2200740ae8bdf028a2c1c0f081970ade03145de868d0eaa2f1c26a80211d0a16740ad8890832f164400e815d17be051458381e10042056c44898110b31056e41b9567175d05360a28b0717420e8400e8bdf175e563441a888d004207445484145975e1644010814d028a2f8c1d798112fc905160a680210b2205120a7c28f04ce1c6c0ec414d803a13745ef4145836a60441bc40f78c1a2f6a041cbe3175e2c1c5ef80f700422a4404183b1029e2f1c0a284d9177a2fac0a68bd4829f134c420414da89e20d442389b31136112467c40f7960e2ebc5f18bdb004218d41d89811294d) (ReplayFast.packedGroup 6 0x7d41e5402b8c22185404140098e6a0732000c01f0006000427f8009005606ec05a402b8dba00da004c0090286048cc3940098056002436e84fb06865c5c759403782660b4a015c4ff005600240dd82d28057002436e862a8013002404184fb1b4e0d0c0564009810613fc0048ee1001703443834009807a13fc08582f707962e5c03a82868003000c00f80090002002c2148441235e0b047ce400d823e3dca000c00b001a1b7c22084ff0002048c0aa81151ee5000600080b4801b13fc005800d0882408a006c4ff001610a41609368801700042908123030d002600f800909fe4e42004c01f0006002c00680ef09f61a54000938d242e4a7c8e1938f0ef617542f9938707da19fc9c58731001208642af9379115e00dc4318893217639a431484a10209003617b84fb000203849c69217270e4e3c0fc85f3004239fc9c590bb00124de413a8d4924bd002e00f80030d2a034c000c00b057a0bdc17e82f1000e03440009217033e406c9c8929f23864f8c1858d3b01b613ec9c3400181a2003401d94b50dba13ec06a8001009601cc8c4914d22ea470409e802a80e7178c0bc820e80973f8c7d88fd31f3a093480c403b80763f8c7d88fd320123e747b9830b006e168c10f962e807700ec9f18073009610ac908404b8bc6083c3f2881f1142012c09e842b1c924a52025c5e32c0649ea01dc6e302063f8a006c0d125da408c90f81d7001a1b74a5a842b26d1003609e80bd001900ae18586e3058a04743078356801706ec00586f701bd002e09180d10096082c0884003803e002c03e803b01a200ac17b80030246037c37b80f902230504a5b832a81f3048c068804b0415037e17b825a800700ec2f494bf007601f49fe85fd03fe0bdc05d85e90dfe1bdc15181430006066406f815306ba524c149820906fd037e02580df0e4608241e3402b8016007c015803b00eb0074103402b8016007c01d807d0176034490e89a9303a01d4015873302221d3408982e308322a9407c848c822702ec3a680d90e1e03cc1b38112822300ec03e80bb0e9a01d401d80d11352042c03d407580fa00ec05d8007032100ee03e815500fa566c09080750286048c01d8111026209d4395400385ee04a418984790522000a090d59b072203d60a1802c81af050cacd407d8376091c025807c817b036c27d93888017007c005818f008a034403ec1e90469002e03e8a4b003e02f4005804d803a1624039400bab360a2c149800b057a613c0168021009a02a41b5836101030f2c367879d01ea04ea005d0df005e566c145916305220a14016984f019e0134250800b2379013602496b7063e5afc2d894088017020402491c90c5a08cc23b80a90142471400587f9116609641b683c305d60be436d88dd2395002e04083eb03f621443178543238206a414691750052035c026800a817b292c05e959b051604c413781118e224e6205ec01f149602f40908137051e044413241378c4e4872090c01f149602f407e801d0241044690e8279135209eca63891f13ca0442090d4b50bd2187cc0e85f9016e096c0038120817b17a4343823b05220a4c14580bc826717a4a5f40bd81fa613c016800704da02f2098d263048a3f12094c2eb062617c4a4986011e7a0a6a093c35f078d048601094b70fd60b2203ec1bb048d00ae2cd91ca803f468c9a7802b019a0b8400f91a3269e09ec0c390a2805709ec851401f803e4d3c349924f005601f436e91a301fa4d442f18331241a063c80084f50062014c2ee87df0fca4f844508a4b050a3c94110407d81fa4d44349924f23460b9434f807d2241007e06891a320024d3c07e93510d26493c31286750cee049c090920d007a014c525828504f24c1400f91210fc61f7c9f0821d061200841b441218d260482093d0010d26493c8d1824109ea0524967412385ee02aa090c143249d047e0c781179f3a045613d902081a7067c38382d3271a034c90b4113815e012c27d89ed0a4e4f2c205406b8c7214aa00bc1c7039201aa007c017001e077a088d0211f3a09ec13796f51ee5040e215843d25b103f60dd80bb8dfa0c02019c0bb0bb200ca079c20d0a7611d2078d21f23964e6c373902281df07dc0fe917481cb470c7ce8441238d02ae06c816881331eec1b4406189ba625202dd6d50cce0ec4157404180821c7c03d403f803a02ca011c22b00c2016a006c30b039e4fa2002cbad2b4200345828bd901de00145f083b1118d00165ec80ef001a2c140109849294e5f942b28bd310ba286c0778021000a0dac0cf4005801a2c142b2800517a5003604c8bbb0046008401f800d2dca2f8416a81e3015603c45cf871501c903c6010895d266a4bec1dd8360815700fc5f0839901e605bc5cf4099807e2f840f580a901320e441cc90cd173d00fe01087632aa206d45ec80ef1b2e088c0118bbb03aa00fc09f400d801a2e7c5f083990133026416a853f2b4202aa072cbe11776008c07240ef85aa14f404c40e592ba557a006c00d0133026404140ab97b21d8ca5397e50ac602cc1318bd2801b05bc01086dd01562f841df816d2afa292c006814a815705bc055811307762b12055c72d05aa0d4c5c48697075602ac5dd87590e1e2f62055c16f03d60b543b180a90156548486683d503961cbc0978bcc8133369c16a8bd901de02640cf8531179a1b34af180e481df))) (q (ReplayFast.packedGroup 6 0x83c3ef93e1006e09bc32186450fce22040f181d1005e025405a825700dd00de14280e11e56039a017c82d104220d43ea83bd078200bca89811b0aea540a017d54b173900b60058003203e292c142801f057a0024000800f0022185413c80f31fe6050c09182f905d603c40178f8904623f4c80d89a10fc9007e00f800101ea031c0ff800f0042292c1b080a506d60a4c040401f800200dc0078021018e033c00f802d07065c9c1b08203007900b6016800b003e000cacd80090002004400e8387058602a43a68067149100b6005800f003e000cacd8001006e00242ef832d0022407c896921b028e014c3ae82c30272552c15a401f8006002cacd801f2436002c001901f00a6000401b912d0012177c00780c7019e00b43ae8139271900b689682df0182010c073401f8006002c000800f003e00b417040438d12060c02a401f800200dc004801108721844220801f2be217ac13c931f109a01e43a580a2806f02ac007400980164084001800927310006001800b0002045c290827b001311049c74003801600dc001800101ba192c08b827b08564d9a001c00f017600dc00380ab07ee000c52582850466011c0218008806f004401b864500161d42023c00f018e00841b080a5001e02ec1e5825b008b1e741674043801e033c06380bb00420af41c1929b06c200f61b180a5078500de00f800f007a00dc02181590155010e01b800f007a033c52580b7003e02ec0108373057a0e0c94d850701a60d8201bc00f001600f43a881b7017609e4285800f0016048c01b89a8807b002c3a8827b000100deb6b80b7045e033c023809100ae0bb2007c03d0017063c00780d10e0e002c022800f019a1adc02e85a7001e033402c86b70d5e017c0ef8043006d017601080e88017033400584ac808b002c0228477019a034400e9885093a290412180b301be007a02cc0bf00170084064987d019a011400780d10f7e0b0400586b30d4a3a6c0ed9621026a0224254806b05e5002e005800e808b369c007d5a1008a003c068824e808b011400780d100da008400e81b500b20014041829908062784670810680b30344010801d019a278450d84dd01b50116022800f01a2008400e80ef049d011602c8045001e0344010801d30fa02fc2018ef900ba131433187a906a2076406b82350c0e37940979427034a0a941c285550e2d035e008806d0042020cc0885190c22111441585a480bb0044068802100ba035a05fc0d1053101160228059819a008445f8918808b003c068815f0531003e022800f01a2008402c80bf027e057c008979700564e3205fc2c12b4901660078058808b097c05f400f83e602fc0228021001e1efc45f82150a9101661fb80d100420164008800301af00acc08938c80b301140ef82c1001e0334068813f00b2595a05fc2c101a2067c19a80be805b17ac7ce90210042502427c95a1203609e47f982f9109a1ae2008c01d000a000c1fb80f701ae00b4c27812301c6007407b80d7004200440798005000610e40c240f388d6408206bc01d000a03e406680d701f2021c00e80cd01ee001400183f701e61bdc37f83f1035648744d480fb84f25b6a07cc0f7003a001400183f70002063c0a1921d04f65b6a07bc01d000a061cc278143046a0344c0c4041808201ea079c0f3003a00840028a1b00060fdc00e80f70c12063c07d40f794960a2c07b800307ee085cc0c40f794960a2c00e818f0c4a566a079c01d000a03cc31280da81e7007400280cd14960074312800307ee0084123959b0bda0a2c698802c814b02940f34015a32e00547cb843d2329039e99180f3002a039a079c721264503be4f084dd143500263a680091719038e07e850a8013002407b40e1805a0a2c90240db8002613c0a180da81bf10d424840db846a5cb408f400181b600f485d800101a2037a06dd0bb01b6063c7b940df886a42fa06dc437000342ec06d90c32146000436e86df217e0344a5a836480034304000903f01b6430c00190570fc61a6c3f288a1053a1cc485e40db81fa42fc85190bb088210a47b982c121590006000819081ab292c14782f901aa1d0401080e281ab0be4525828f078a29941e5816f065e54ac69840198032283c20b4023ab4a008a060ca9b225902fe97492d90852067a031c16500c502d629f806f9b4e020a012c021056e009202ed6d704690036466801d016a034402e86251b4e02fc196802100de007c006843700e227fa02ec0d51232233405a80d501b60344a5b860b00420624037801d00ba257cb88853b07120a7cbf280c1060a320a06ac0b501aa036e0f980d10195035606888cd01aa275c21981ae81ab0074b78802100de0d3c01f40b58042233406d818901aa0a6400e80b5049e037c3d583b50d16057cbf280b90fde320c0d68c8481bf035406d88cd016a093c14c802100de0b8474d83470d0a04b4141853b0d3102d614c801d2f025bc404580b90fde196c2ff847d004201bc00e868b2b320d4cc3380b500da08b408c96fd18a2137462740db81aa23340f980212bba5c4412740bf817e022a06ac02100220b82020c39100821d1a069c363284102f61c8804105de1d1a05acadd033d02b603395a2812b190c5ee407d8a82624c19e8565161101d600e809480e718140798a750ae215ac29a8ce480970ef4071403b84f625bc0a19836806f) (q (ReplayFast.packedGroup 6 0x1c0028009002a00aa004c00d00120c7c5258007015e0084007800306d20dacad08001003a004400f807f054e23540b98065044e5c0c04c4011801a623434294fd005500265258007015e0084007800306d2001400695a10002002c00e84a506320c54c128009018601fa004c0072b42000400e82c7098a01fa003c00f0042000c1b4836b001a0bac003800900b2292a004c00d000e0284053800f0042000c1b582f905ee0bac1b480050016292c00983d1063e2e5c25c822700ca03ac2824007801e0084001836b000e0ef4ba88369001a0024008831f06321a8462594f88023003c010800306d60be417b800d07f25ada004c00d019e368400482ed013d0026525800f0042000c1b495a1063209c40084007801e0084001836b05f20da4002800d2b42002c00b81810012012400396b730660c6418f40178792568400e80030f52003c010836900ae0032004c003001e00841b582f7100d000e002800f1496004c0048003079600e40224003801e292c0028013001200841b080170006015200bc0bd00f5000e007800d001202ac05d804102ee002c019800d2b420004001843d0866023c9834009800a003c006800100160d6c00c80090176001c00d93d5087a10cc22a4009801e002400b88f100320d6c0028021004601c41f140238016008a00bc019001e0d6c52580052b42024c00b4023b04a0054062401fab42013200cc009001600cc002800d0d6e006400380fb0ea1006600580330032002c81982791f450066000800b087605ac1e64009801e0be400c80090f3a28c43a240178002008400e80711479002600c800f06b600249ea802305f25684000800b003a0abc4ce810f26c21cc40f64009800a004c006800f0016007c0248009004a1a843b99751002e2652012c00f001a002c00c8005003e292ca7e84c52b420044c1980a100920be406380cf0042074c1e483f50ce609743a480728013003400f8049001e0be417b80050026031c0678025010e074c36b8008804b00642a786a0803f00ac00cc00f05f2003400380190037002c0db4019801e0bdc17c800d000e141c06780010016007413489d90ea25b6c4dd826f01610016ad08001007e568401b800d000a02e405080a7019e292cad284c505ea014c0278805077a007a002d5a100320074002800109ba2f7200cc0252b421cb400c804702fe00dc00d83fb2a6d0096ad0803f0001006601095a119c20064396889d001a021c00e80050f161cb404b95a1000202cc01e803709ba02e40e2804308b22f4200cc01d000a1e2c396800d012e56840078001004200f467084dd1756611404a8e1f2ffe2f445ce898f1c490036000801d001a001426e804b001e002c013800d113a0084ad08ce1003a00143058dbb065a02545d58b0317ba19ac3ad864f13ee2f0c3e4834b005e2ee2006c00b000200d4b6d8751001a10f4219827b21490036013800b006a06dc2fd8751003a27643128013009636eca5b802100b60144016840b004a006403b802905ce0b74a7683a9001900b600782f70059014601a805080b700040058497013501460078027007702ec2854035801e002c013801d13b2027431280130096568400080dd0bd2081cc3f8a3b04ca00d402d82e900760bdc25d85ae8077003c013800b003a189437b86ff009604440938140804f012c007802702ae00b200ac00b002900ae00582e0804f002c007802d1496009c0258dbb00021c044ca8143005648041fa843d087600ec7d1402bab420004005801d000a02cc01b84dd2a46025403082d6804f009c0a1805e804f003c010800b00ba00b41b482eb009652dcad08001003a0424195877900a22b7401b80050166009c01580612749017602e804b00f6015202ec04b0795005601980e7048a0052025c02d0096292c02e8c4b098a568400084a9011501760078a4b00960f0c17c82f7016e260400e829700ba142c1f7805f8016043483b405d801e292c05b804b13020a5c1e1835b27aa16ba025c00b1b76568400780010042007438f805d1496032c0b687b70e8e012c3bc828f0cc2197404281352c9a17a425682fa80bb1c7c0058dbb001e0aeca4c80d5071d01661428233018e002c05383d1063e11b436b87f280af263c0bd808703560c7418f40558002002c3904053801e0084056836a80a30074007862500160084084857e809f003cba88805011a53f4342404d8002007407f404780fa2f5c19e8bd0808702544d88bdc807b1374581403780020074c1e800480673e5c0198ff31fde10bc7fa40339ff600cc13d8f6a806700ccb3e801d00663fcc7fd80fd000e3ff4429863b09421d340548ff70d0a05a4398817705ca30fc2698c2a80671c847f9403180160752017c4590aba009a016c00b0065007e20d82948023022c0004009852a1412001c001003a0492000c00100165b6c000800b01ca0004005804c8003292c005800900060044000959b0c2a0a2c41c40018012000404b800f065a004401082790c8a190c00f8a83174a2ec4054954b15f233845d587970a76545c0a8812b1751007e0078003149600b4018801f057a00242ef820f0fbe4f8413c80370022190c1968021079e3cec41a802f0eba2a4c0278051077a0f04aa58a8114da3384031402f801209e4007832d00223cec41a888d0006000404b8a4b005a00c400f82bd0bbe) (ReplayFast.packedGroup 2 0x61c3c00181eb001e0004005800501da022c06c8007007600aa003ca4b311a1314ad2806902c21a82002c00303d6003c000800b0152592c0188dbb000a195c0d0820300ea5a2cbb484ff0201001600180a90959000e00e80030c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36665 : (runProg 6 (evenMask 217) (s36665,get4 s36665 0) p36665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R Z6841 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4538 u96 96),Z7340,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1761 u100 100),(R Z5521 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6232 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3747,Z6970,(R u1 Z213 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4925 u84 84),Z7575,(R (R u22 Z1100 22) u24 24)⟩,⟨Z1929,(R Z5721 u96 96),Z1929,Z1929⟩,⟨(R u49 Z2932 49),Z6484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4086,Z7104,(R u106 Z489 106)⟩,⟨(R Z1336 u82 82),(R Z5068 u84 84),(R Z7687 u118 118),(R Z1336 u82 82)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5867,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),(R Z6631 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z678,Z4338,(R Z7227 u82 82),Z678⟩,⟨Z1490,(R (R Z5224 u84 84) u96 96),(R (R Z7808 u108 108) u110 110),Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6731 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z6867 u104 104) u118 118),(R u65 Z29 65)⟩,⟨Z940,Z4610,(R Z7383 u108 108),Z940⟩,⟨(R u36 Z1822 36),Z5557,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6300,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u72 Z277 72),Z3823,Z6993,(R u72 Z277 72)⟩,⟨Z1256,Z4976,(R (R Z7614 u104 104) u110 110),Z1256⟩,⟨Z1957,(R Z5751 u96 96),Z1957,Z1957⟩,⟨(R Z2991 u42 42),(R Z6519 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z543 79),Z4130,(R Z7130 u104 104),(R u79 Z543 79)⟩,⟨Z1383,Z5114,(R (R Z7714 u104 104) u110 110),Z1383⟩,⟨Z2235,Z5970,Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R Z6656 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4392,(R Z7248 u82 82),(R Z719 u110 110)⟩,⟨(R u22 Z1508 22),(R Z5256 u84 84),(R (R Z7835 u108 108) u118 118),(R u22 Z1508 22)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6130,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3293 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R Z6896 u108 108),(R u65 Z62 65)⟩,⟨Z984,Z4680,(R Z7432 u118 118),Z984⟩,⟨(R u36 Z1838 36),Z5586,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2767,Z6348,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3862,(R (R Z7020 u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1290,(R Z5010 u96 96),Z7637,Z1290⟩,⟨(R Z2024 u104 104),Z5813,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,(R Z6555 u110 110),Z3018,Z3018⟩⟩,⟨⟨Z587,Z4184,(R Z7172 u118 118),Z587⟩,⟨Z1404,(R Z5146 u96 96),Z7738,Z1404⟩,⟨Z2295,(R Z6012 u108 108),Z2295,Z2295⟩,⟨Z3210,(R Z6690 u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),Z4438,(R (R Z7272 u82 82) u104 104),(R u79 Z744 79)⟩,⟨Z1545,(R Z5287 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2533 113),Z6167,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z6783,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z6916 u82 82),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),Z4719,(R (R Z7470 u104 104) u110 110),(R Z1070 u86 86)⟩,⟨Z1906,Z5649,Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R Z6444 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3923,(R (R Z7048 u82 82) u108 108),(R u65 Z440 65)⟩,⟨Z1306,Z5046,(R Z7662 u108 108),Z1306⟩,⟨Z2083,Z5835,Z2083,Z2083⟩,⟨Z3086,(R Z6588 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R Z617 u108 108),(R Z4232 u84 84),(R Z7193 u82 82),(R Z617 u108 108)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5181,(R (R Z7777 u104 104) u108 108),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2350,Z6050,Z2350,Z2350⟩,⟨(R u63 Z3242 63),Z6713,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4492,(R (R Z7292 u82 82) u118 118),(R u15 Z762 15)⟩,⟨Z1629,(R Z5311 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R Z6202 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,Z6820,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z6849 u104 104),(R u1 Z12 1)⟩,⟨(R u22 Z877 22),(R Z4546 u96 96),Z7350,(R u22 Z877 22)⟩,⟨Z1783,(R Z5534 u96 96),Z1783,Z1783⟩,⟨Z2645,Z6252,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z6974,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z4931 u84 84),(R Z7583 u108 108),(R Z1154 u24 24)⟩,⟨Z1933,(R Z5727 u96 96),Z1933,Z1933⟩,⟨(R u113 Z2947 113),Z6494,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z497,Z4100,(R Z7111 u104 104),Z497⟩,⟨Z1341,(R Z5072 u84 84),Z7694,Z1341⟩,⟨(R (R u106 Z2187 106) u110 110),Z5871,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3122 u108 108),(R (R Z6638 u104 104) u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z690,Z4356,(R (R Z7231 u82 82) u104 104),Z690⟩,⟨Z1495,(R Z5232 u84 84),(R Z7822 u104 104),Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6094 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6741 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z6875 u108 108),(R u65 Z34 65)⟩,⟨Z961,Z4628,(R Z7392 u110 110),Z961⟩,⟨(R u36 Z1826 36),Z5564,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2700,Z6314,Z2700,Z2700⟩⟩,⟨⟨(R u72 Z288 72),Z3830,Z6998,(R u72 Z288 72)⟩,⟨Z1264,Z4982,(R (R Z7623 u108 108) u110 110),Z1264⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5795,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u106 Z2997 106),Z6532,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4144,(R (R Z7153 u104 104) u108 108),(R u79 Z551 79)⟩,⟨Z1392,(R Z5127 u96 96),(R Z7718 u108 108),Z1392⟩,⟨(R Z2240 u108 108),Z5990,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4406,(R (R Z7255 u82 82) u118 118),(R Z723 u110 110)⟩,⟨Z1512,(R (R Z5263 u84 84) u96 96),(R (R Z7845 u108 108) u110 110),Z1512⟩,⟨(R u49 Z2511 49),(R Z6143 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u96 96),Z6764,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z6901 u82 82),(R u65 Z68 65)⟩,⟨(R Z991 u24 24),Z4691,(R Z7440 u110 110),(R Z991 u24 24)⟩,⟨Z1871,(R Z5605 u96 96),Z1871,Z1871⟩,⟨(R u22 Z2773 22),Z6410,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3868,(R Z7028 u108 108),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1294,Z5024,(R Z7641 u118 118),Z1294⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R Z6562 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z591,(R Z4196 u84 84),(R Z7177 u82 82),Z591⟩,⟨Z1408,Z5160,(R Z7746 u118 118),Z1408⟩,⟨Z2317,(R Z6022 u118 118),Z2317,Z2317⟩,⟨(R Z3226 u110 110),(R (R Z6696 u110 110) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4450,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u79 Z748 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5298 u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6174 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z6789 u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z6929,(R u65 Z130 65)⟩,⟨Z1075,Z4728,(R Z7474 u108 108),Z1075⟩,⟨Z1913,(R Z5660 u96 96),Z1913,Z1913⟩,⟨Z2871,Z6454,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z449 65),Z4050,Z7053,(R u65 Z449 65)⟩,⟨Z1312,Z5051,(R Z7670 u104 104),Z1312⟩,⟨(R Z2108 u42 42),Z5855,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,Z6599,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),(R Z4242 u84 84),(R Z7199 u82 82),(R u15 Z634 15)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5185,(R Z7781 u104 104),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2357,Z6058,Z2357,Z2357⟩,⟨(R u127 Z3249 127),Z6719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4502,(R Z7300 u104 104),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,Z6826,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R Z6854 u118 118),(R u65 Z21 65)⟩,⟨Z917,Z4590,(R Z7363 u104 104),Z917⟩,⟨(R Z1812 u100 100),(R Z5539 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2664 36),Z6272,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,Z6979,(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R Z4935 u84 84),(R Z7590 u104 104),(R u88 Z1161 88)⟩,⟨Z1937,(R Z5739 u96 96),Z1937,Z1937⟩,⟨(R u113 Z2956 113),(R Z6506 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4108,(R Z7116 u118 118),(R u106 Z503 106)⟩,⟨Z1366,Z5103,Z7702,Z1366⟩,⟨Z2203,(R Z5935 u108 108),Z2203,Z2203⟩,⟨(R u63 Z3126 63),(R Z6643 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,Z4370,(R (R Z7236 u82 82) u118 118),Z695⟩,⟨Z1500,(R Z5238 u84 84),(R (R Z7826 u104 104) u108 108),Z1500⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z6748 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z6879 u110 110) u118 118),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4636,(R Z7421 u118 118),(R Z967 u84 84)⟩,⟨(R u36 Z1830 36),Z5576,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2738 113),(R Z6323 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7006,(R u15 Z320 15)⟩,⟨Z1274,Z4990,(R Z7627 u110 110),Z1274⟩,⟨Z1978,Z5805,Z1978,Z1978⟩,⟨Z3004,Z6540,Z3004,Z3004⟩⟩,⟨⟨Z562,Z4160,(R (R Z7163 u108 108) u110 110),Z562⟩,⟨Z1396,Z5135,(R Z7726 u108 108),Z1396⟩,⟨Z2249,Z5996,Z2249,Z2249⟩,⟨Z3194,(R Z6679 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z729 15),Z4414,(R Z7259 u82 82),(R u15 Z729 15)⟩,⟨Z1516,(R (R Z5267 u84 84) u96 96),(R (R Z7849 u110 110) u118 118),Z1516⟩,⟨(R u113 Z2525 113),(R Z6151 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6772 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R Z6906 u82 82),(R u1 Z90 1)⟩,⟨Z1023,Z4702,(R Z7448 u108 108),Z1023⟩,⟨Z1892,Z5622,Z1892,Z1892⟩,⟨(R u63 Z2815 63),(R Z6423 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3879,(R Z7036 u118 118),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1298,Z5028,(R Z7647 u108 108),Z1298⟩,⟨(R u36 Z2035 36),Z5827,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3056 127),Z6567,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,(R Z4204 u84 84),(R (R Z7184 u82 82) u110 110),Z602⟩,⟨Z1412,Z5164,(R Z7753 u104 104),Z1412⟩,⟨Z2338,Z6030,Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R Z6703 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4462,(R (R Z7284 u82 82) u108 108),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6188 u82 82),Z2541,Z2541⟩,⟨Z3452,Z6809,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3722,Z6936,(R u36 Z161 36)⟩,⟨(R u22 Z1084 22),Z4912,(R (R Z7484 u110 110) u118 118),(R u22 Z1084 22)⟩,⟨Z1920,Z5677,Z1920,Z1920⟩,⟨(R Z2884 u24 24),(R Z6466 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z459,Z4066,Z7079,Z459⟩,⟨Z1320,Z5056,(R (R Z7678 u108 108) u110 110),Z1320⟩,⟨(R u106 Z2115 106),Z5859,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3097,Z6608,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z648 79),(R Z4250 u84 84),(R Z7216 u82 82),(R u79 Z648 79)⟩,⟨Z1470,Z5189,(R Z7790 u108 108),Z1470⟩,⟨Z2364,Z6070,Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z6723,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4518 u96 96),(R Z7305 u118 118),(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5477,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3508,Z6830,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z6863 u104 104),(R u65 Z25 65)⟩,⟨Z925,Z4605,(R (R Z7379 u104 104) u110 110),Z925⟩,⟨Z1817,Z5553,Z1817,Z1817⟩,⟨Z2678,(R Z6286 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u22 Z264 22),Z3773,(R Z6987 u108 108),(R u22 Z264 22)⟩,⟨(R u88 (R u72 Z1218 72) 88),Z4970,Z7602,(R u88 (R u72 Z1218 72) 88)⟩,⟨Z1941,(R Z5747 u96 96),Z1941,Z1941⟩,⟨(R Z2986 u42 42),(R Z6514 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z518 15),Z4118,(R Z7124 u110 110),(R u15 Z518 15)⟩,⟨Z1375,Z5110,(R Z7707 u108 108),Z1375⟩,⟨Z2215,Z5958,Z2215,Z2215⟩,⟨(R u127 Z3151 127),(R Z6650 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z709,(R Z4378 u96 96),(R (R Z7244 u82 82) u110 110),Z709⟩,⟨Z1504,(R Z5246 u84 84),(R (R Z7830 u104 104) u118 118),Z1504⟩,⟨Z2477,Z6110,Z2477,Z2477⟩,⟨(R u63 Z3273 63),(R Z6754 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z6884 u82 82),(R u1 Z42 1)⟩,⟨Z974,Z4646,Z7425,Z974⟩,⟨(R u36 Z1834 36),Z5582,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2745 113),Z6340,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3858,(R Z7014 u118 118),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1286,(R Z5006 u96 96),(R Z7632 u118 118),Z1286⟩,⟨Z2001,Z5809,Z2001,Z2001⟩,⟨(R u106 Z3008 106),Z6546,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z580,Z4174,(R Z7167 u110 110),Z580⟩,⟨Z1400,(R Z5140 u96 96),Z7731,Z1400⟩,⟨(R u36 Z2259 36),(R Z6004 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3199,(R (R Z6684 u108 108) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),Z4422,(R (R Z7263 u82 82) u118 118),(R u15 Z737 15)⟩,⟨(R u22 Z1520 22),(R Z5281 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2529 113),Z6160,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6777 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R (R Z6912 u82 82) u108 108),(R u65 Z115 65)⟩,⟨Z1049,Z4712,(R Z7456 u108 108),Z1049⟩,⟨Z1899,Z5643,Z1899,Z1899⟩,⟨(R u127 Z2840 127),(R Z6432 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R Z7041 u82 82),(R u1 Z415 1)⟩,⟨Z1302,Z5034,(R Z7653 u104 104),Z1302⟩,⟨(R u36 Z2042 36),Z5831,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3063 127),(R Z6576 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4218 u84 84),(R Z7189 u82 82),(R Z613 u108 108)⟩,⟨Z1423,Z5170,(R (R Z7761 u108 108) u118 118),Z1423⟩,⟨(R Z2343 u110 110),Z6038,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3237 63),Z6708,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4472 u96 96),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6195 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z6816 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3742,(R Z6942 u110 110),(R (R Z191 u84 84) u100 100)⟩,⟨(R u22 Z1094 22),Z4919,Z7567,(R u22 Z1094 22)⟩,⟨Z1925,Z5701,Z1925,Z1925⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6475 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z483 u42 42),Z4074,Z7096,(R Z483 u42 42)⟩,⟨Z1327,(R (R Z5062 u84 84) u96 96),(R Z7682 u110 110),Z1327⟩,⟨(R u106 Z2170 106),Z5863,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3108,(R Z6623 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),Z4322,(R (R Z7223 u82 82) u110 110),(R u79 Z659 79)⟩,⟨Z1480,(R Z5213 u84 84),(R (R Z7798 u104 104) u108 108),Z1480⟩,⟨(R Z2371 u42 42),(R Z6076 u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3257 127),(R Z6727 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4530 u96 96),Z7333,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u42 42),(R Z5510 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6224 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z6836,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R Z6843 u108 108),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4540 u96 96),(R Z7341 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6234,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z6971,(R u65 Z221 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z4926 u84 84) u96 96),(R Z7576 u118 118),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1930,(R Z5722 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2940 113),(R Z6486 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4088,(R Z7105 u118 118),(R u106 Z492 106)⟩,⟨(R Z1338 u82 82),(R Z5069 u84 84),Z7688,(R Z1338 u82 82)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5868,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3119,(R Z6632 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z684,Z4340,(R Z7228 u82 82),Z684⟩,⟨Z1491,(R Z5226 u84 84),(R (R Z7810 u108 108) u118 118),Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),Z6733,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z6868 u104 104),(R u65 Z30 65)⟩,⟨Z941,Z4614,(R Z7389 u108 108),Z941⟩,⟨(R u36 Z1823 36),Z5558,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6306,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z282,Z3826,(R Z6994 u104 104),Z282⟩,⟨Z1259,Z4977,(R Z7615 u104 104),Z1259⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5791,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z2992,Z6524,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z544 79),Z4136,(R Z7132 u108 108),(R u79 Z544 79)⟩,⟨Z1388,(R Z5116 u96 96),(R Z7715 u104 104),Z1388⟩,⟨(R Z2236 u108 108),Z5980,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z6663,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4400,(R (R Z7250 u82 82) u104 104),(R Z720 u110 110)⟩,⟨(R u22 Z1509 22),(R Z5257 u84 84),(R Z7840 u118 118),(R u22 Z1509 22)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6136,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3295 127),(R Z6761 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,Z6898,(R u65 Z63 65)⟩,⟨Z985,Z4684,Z7434,Z985⟩,⟨(R u36 Z1839 36),(R Z5599 u96 96),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u22 Z2768 22),Z6402,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R Z7021 u104 104),(R u79 Z346 79)⟩,⟨Z1291,(R Z5011 u96 96),(R Z7638 u108 108),Z1291⟩,⟨(R Z2025 u104 104),Z5814,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6556 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,Z4186,(R Z7173 u82 82),Z588⟩,⟨Z1405,(R Z5147 u96 96),(R Z7739 u118 118),Z1405⟩,⟨Z2300,(R Z6016 u110 110),Z2300,Z2300⟩,⟨Z3216,(R Z6691 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),Z4440,(R (R (R Z7273 u82 82) u104 104) u108 108),(R u79 Z745 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5288 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z6784,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z6917,(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),Z4720,(R Z7471 u104 104),(R Z1071 u86 86)⟩,⟨Z1907,(R Z5654 u96 96),Z1907,Z1907⟩,⟨(R u127 Z2852 127),Z6446,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3927,(R Z7050 u82 82),(R u65 Z441 65)⟩,⟨Z1307,Z5047,(R Z7665 u118 118),Z1307⟩,⟨(R Z2104 u42 42),Z5836,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,Z6591,Z3087,Z3087⟩⟩,⟨⟨Z618,(R Z4234 u84 84),(R (R Z7195 u82 82) u104 104),Z618⟩,⟨(R (R Z1442 u84 84) u96 96),Z5182,(R (R Z7778 u104 104) u110 110),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2351,Z6052,Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z6714 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4494,Z7294,(R u15 Z764 15)⟩,⟨(R Z1630 u24 24),(R Z5312 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),(R Z6204 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R Z6822 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R Z6851 u108 108),(R u1 Z18 1)⟩,⟨(R u22 Z881 22),(R Z4548 u96 96),(R Z7351 u118 118),(R u22 Z881 22)⟩,⟨Z1808,(R Z5536 u96 96),Z1808,Z1808⟩,⟨Z2647,Z6256,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z6975 u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z4932 u84 84),(R Z7584 u110 110),(R u88 Z1156 88)⟩,⟨Z1934,(R Z5728 u96 96),Z1934,Z1934⟩,⟨(R u113 Z2952 113),Z6495,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4102,(R Z7113 u108 108),(R u106 Z498 106)⟩,⟨Z1343,Z5088,(R Z7698 u104 104),Z1343⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5872,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3123 u108 108),(R (R Z6639 u104 104) u110 110),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z691,Z4358,(R (R Z7233 u82 82) u108 108),Z691⟩,⟨Z1496,(R Z5233 u84 84),(R (R (R Z7823 u104 104) u108 108) u110 110),Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6096 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6745,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z6876 u108 108) u118 118),Z35⟩,⟨(R Z964 u84 84),Z4630,(R Z7395 u118 118),(R Z964 u84 84)⟩,⟨(R u36 Z1827 36),Z5565,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2706 49),Z6316,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z291,Z3831,(R Z6999 u118 118),Z291⟩,⟨Z1265,Z4986,(R Z7624 u108 108),Z1265⟩,⟨(R (R Z1975 u110 110) u118 118),Z5802,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u106 Z3001 106),Z6535,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4146 u96 96),(R (R Z7154 u104 104) u110 110),(R u79 Z555 79)⟩,⟨Z1393,Z5129,(R (R Z7723 u108 108) u110 110),Z1393⟩,⟨Z2241,Z5991,Z2241,Z2241⟩,⟨Z3175,(R (R Z6674 u108 108) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z726 15),Z4408,(R Z7256 u82 82),(R u15 Z726 15)⟩,⟨Z1513,(R (R Z5264 u84 84) u96 96),(R (R Z7846 u108 108) u118 118),Z1513⟩,⟨(R u49 Z2515 49),(R Z6144 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z6767,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z6902 u82 82),(R u65 Z70 65)⟩,⟨(R Z992 u24 24),Z4692,Z7441,(R Z992 u24 24)⟩,⟨Z1873,(R Z5606 u96 96),Z1873,Z1873⟩,⟨Z2774,Z6412,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z390 72),Z3874,(R (R Z7029 u108 108) u118 118),(R u72 Z390 72)⟩,⟨Z1295,Z5025,Z7642,Z1295⟩,⟨(R u36 Z2031 36),Z5824,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3049 127),(R Z6563 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z593,(R Z4198 u84 84),(R Z7179 u82 82),Z593⟩,⟨Z1409,Z5161,(R (R Z7749 u104 104) u108 108),Z1409⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6699 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4454,(R (R Z7277 u82 82) u104 104),(R u79 Z749 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5299 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6176 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z6790,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R Z6930 u118 118),Z139⟩,⟨(R u22 Z1081 22),Z4730,(R Z7480 u108 108),(R u22 Z1081 22)⟩,⟨Z1917,(R Z5661 u96 96),Z1917,Z1917⟩,⟨(R Z2881 u24 24),Z6456,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R Z7066 u118 118),(R u65 Z450 65)⟩,⟨Z1315,Z5052,(R (R Z7671 u104 104) u118 118),Z1315⟩,⟨(R u106 Z2110 106),Z5856,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3094,Z6600,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z645 79),(R Z4244 u84 84),(R (R Z7200 u82 82) u118 118),(R u79 Z645 79)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5186,(R (R Z7787 u108 108) u110 110),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2358,Z6062,Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z6720,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4506,(R Z7302 u108 108),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5429,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6210 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z6827 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z6855,(R u65 Z22 65)⟩,⟨Z922,Z4592,(R Z7365 u108 108),Z922⟩,⟨(R Z1813 u100 100),(R Z5540 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R Z6276 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z6980 u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R Z4936 u84 84),(R Z7592 u108 108),(R u88 Z1162 88)⟩,⟨Z1938,(R Z5743 u96 96),Z1938,Z1938⟩,⟨(R u113 Z2958 113),(R Z6507 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4112,Z7117,(R u106 Z504 106)⟩,⟨Z1369,(R Z5104 u96 96),(R Z7703 u118 118),Z1369⟩,⟨Z2211,Z5943,Z2211,Z2211⟩,⟨(R u63 Z3127 63),(R Z6644 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4372,(R Z7237 u82 82),Z702⟩,⟨Z1501,(R Z5243 u84 84),(R (R Z7827 u104 104) u110 110),Z1501⟩,⟨Z2465,(R Z6102 u82 82),Z2465,Z2465⟩,⟨(R u63 Z3270 63),(R Z6749 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z6881 u118 118),(R u1 Z39 1)⟩,⟨Z969,Z4638,Z7422,Z969⟩,⟨(R u36 Z1831 36),Z5577,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2739 113),Z6328,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3848,(R Z7007 u118 118),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1282,Z4993,(R (R Z7628 u110 110) u118 118),Z1282⟩,⟨Z1989,Z5806,Z1989,Z1989⟩,⟨(R u106 Z3005 106),(R Z6542 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z565,Z4168,(R Z7164 u108 108),Z565⟩,⟨Z1397,Z5136,(R Z7727 u110 110),Z1397⟩,⟨(R u36 Z2250 36),Z6000,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3195,(R Z6680 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),Z4415,(R (R Z7260 u82 82) u108 108),(R u15 Z730 15)⟩,⟨(R u22 Z1517 22),(R Z5277 u84 84),(R (R Z7851 u110 110) u118 118),(R u22 Z1517 22)⟩,⟨(R u113 Z2526 113),(R Z6152 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6774 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z6907 u82 82),(R u1 Z91 1)⟩,⟨(R u22 Z1025 22),Z4704,Z7450,(R u22 Z1025 22)⟩,⟨Z1893,Z5623,Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z6424 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3880,(R Z7037 u82 82),(R (R u72 Z401 72) u104 104)⟩,⟨Z1299,Z5031,(R Z7648 u110 110),Z1299⟩,⟨(R u36 Z2036 36),Z5828,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3057 127),Z6568,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z603,(R Z4206 u84 84),(R Z7185 u82 82),Z603⟩,⟨Z1413,Z5167,(R Z7754 u108 108),Z1413⟩,⟨Z2339,Z6032,Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z6704 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4466,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6190 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R Z6811 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3724,Z6937,(R Z162 u8 8)⟩,⟨(R u22 Z1085 22),Z4915,(R Z7485 u110 110),(R u22 Z1085 22)⟩,⟨Z1922,Z5679,Z1922,Z1922⟩,⟨(R Z2885 u24 24),(R Z6468 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z471,Z4068,(R Z7080 u118 118),Z471⟩,⟨Z1321,(R Z5059 u84 84),(R Z7679 u108 108),Z1321⟩,⟨(R u106 Z2116 106),Z5860,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,(R Z6611 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),(R Z4252 u84 84),(R Z7218 u82 82),(R u79 Z656 79)⟩,⟨Z1471,Z5190,(R (R Z7792 u110 110) u118 118),Z1471⟩,⟨Z2368,Z6072,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z6724 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4520 u96 96),Z7306,(R u79 (R u72 Z793 72) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,(R Z6832 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R (R Z6864 u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z926,Z4606,(R Z7380 u104 104),Z926⟩,⟨(R u36 Z1819 36),Z5554,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2684,(R Z6288 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u22 Z267 22),Z3774,(R Z6988 u110 110),(R u22 Z267 22)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4973,Z7604,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1942,(R Z5748 u96 96),Z1942,Z1942⟩,⟨(R Z2988 u42 42),(R Z6515 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4120,Z7125,(R u15 Z519 15)⟩,⟨Z1376,Z5111,(R Z7708 u110 110),Z1376⟩,⟨Z2229,Z5960,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z6651 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z711,(R Z4380 u96 96),(R Z7245 u82 82),Z711⟩,⟨(R u22 Z1505 22),(R (R Z5247 u84 84) u96 96),(R Z7831 u104 104),(R u22 Z1505 22)⟩,⟨Z2478,Z6118,Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R Z6755 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z6888,(R u1 Z43 1)⟩,⟨Z978,Z4648,(R Z7427 u104 104),Z978⟩,⟨(R u36 Z1835 36),Z5583,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2750 u118 118),(R Z6342 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3859,(R (R Z7017 u104 104) u108 108),(R u79 Z340 79)⟩,⟨Z1287,(R Z5007 u96 96),Z7633,Z1287⟩,⟨Z2002,Z5810,Z2002,Z2002⟩,⟨(R u106 Z3010 106),Z6548,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z581,Z4176,(R (R Z7168 u110 110) u118 118),Z581⟩,⟨Z1401,(R Z5143 u96 96),(R Z7732 u118 118),Z1401⟩,⟨(R u36 Z2260 36),Z6006,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3200,(R Z6686 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),Z4424,(R Z7264 u82 82),(R u15 Z741 15)⟩,⟨Z1532,(R Z5282 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2530 113),(R Z6162 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z6780,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R (R Z6913 u82 82) u110 110),(R u65 Z116 65)⟩,⟨Z1063,Z4714,Z7458,Z1063⟩,⟨Z1900,Z5645,Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R Z6434 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R Z7042 u82 82),(R u1 Z426 1)⟩,⟨Z1303,Z5042,(R Z7655 u108 108),Z1303⟩,⟨Z2044,Z5832,Z2044,Z2044⟩,⟨Z3068,Z6580,Z3068,Z3068⟩⟩,⟨⟨(R Z614 u108 108),(R Z4222 u84 84),(R Z7190 u82 82),(R Z614 u108 108)⟩,⟨Z1424,Z5171,(R (R Z7764 u110 110) u118 118),Z1424⟩,⟨(R Z2344 u110 110),Z6040,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3238 63),(R Z6710 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4478,(R (R Z7289 u82 82) u110 110),Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5308 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6196 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z6817,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z194,Z3743,Z6943,Z194⟩,⟨(R u22 Z1095 22),Z4920,(R Z7571 u104 104),(R u22 Z1095 22)⟩,⟨Z1926,Z5704,Z1926,Z1926⟩,⟨Z2912,(R Z6476 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z484 u42 42),Z4076,Z7098,(R Z484 u42 42)⟩,⟨Z1330,(R Z5064 u84 84),(R (R Z7683 u110 110) u118 118),Z1330⟩,⟨(R u106 Z2171 106),Z5864,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3110,(R Z6624 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z660 79),(R Z4326 u96 96),(R Z7224 u82 82),(R u79 Z660 79)⟩,⟨Z1481,(R Z5218 u84 84),(R (R Z7799 u104 104) u110 110),Z1481⟩,⟨Z2372,Z6078,Z2372,Z2372⟩,⟨(R u127 Z3258 127),Z6728,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4532 u96 96),(R Z7336 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z1755 106),Z5515,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2623 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3528,(R Z6837 u118 118),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3542,Z6845,(R u1 Z7 1)⟩,⟨(R u22 Z875 22),(R Z4542 u96 96),(R Z7346 u104 104),(R u22 Z875 22)⟩,⟨(R u36 Z1770 36),Z5531,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2635 113),Z6244,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z6972,(R u65 Z225 65)⟩,⟨Z1129,(R Z4928 u84 84),Z7577,Z1129⟩,⟨Z1931,(R Z5723 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2943 113),(R Z6487 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4092,Z7106,(R u106 Z495 106)⟩,⟨(R Z1339 u82 82),(R Z5070 u84 84),(R Z7690 u104 104),(R Z1339 u82 82)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5869,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R Z3120 u108 108),(R (R Z6635 u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z688,Z4350,(R Z7229 u82 82),Z688⟩,⟨Z1492,(R Z5230 u84 84),(R (R Z7813 u110 110) u118 118),Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6090,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6736,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z6872 u118 118),(R u65 Z31 65)⟩,⟨Z943,Z4618,(R (R Z7390 u108 108) u118 118),Z943⟩,⟨(R u36 Z1824 36),Z5562,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6310,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u72 Z284 72),Z3827,(R Z6996 u108 108),(R u72 Z284 72)⟩,⟨Z1260,Z4978,(R Z7617 u104 104),Z1260⟩,⟨(R (R Z1972 u104 104) u110 110),Z5792,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u106 Z2994 106),(R Z6526 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4138,Z7136,(R u79 Z545 79)⟩,⟨Z1389,Z5118,(R (R Z7716 u104 104) u118 118),Z1389⟩,⟨(R Z2237 u108 108),Z5982,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z6664,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4402,(R (R Z7252 u82 82) u108 108),(R Z721 u110 110)⟩,⟨Z1510,(R (R Z5259 u84 84) u96 96),(R (R Z7843 u108 108) u110 110),Z1510⟩,⟨(R (R Z2505 u104 104) u108 108),Z6140,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R Z6899 u118 118),(R u65 Z65 65)⟩,⟨Z986,Z4686,(R Z7437 u104 104),Z986⟩,⟨(R u36 Z1843 36),(R Z5602 u96 96),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u22 Z2769 22),Z6404,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u72 Z380 72),Z3864,(R Z7022 u108 108),(R u72 Z380 72)⟩,⟨Z1292,Z5021,(R Z7639 u110 110),Z1292⟩,⟨(R Z2027 u104 104),Z5815,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z6559,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z589,Z4188,(R Z7175 u82 82),Z589⟩,⟨Z1406,Z5157,(R Z7743 u108 108),Z1406⟩,⟨Z2301,Z6019,Z2301,Z2301⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6692 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4446,(R (R (R Z7274 u82 82) u104 104) u110 110),(R u79 Z746 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5289 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6170 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z6786 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z6920,(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),Z4724,(R (R Z7472 u104 104) u118 118),(R Z1072 u86 86)⟩,⟨Z1911,(R Z5655 u96 96),Z1911,Z1911⟩,⟨Z2855,Z6448,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),(R Z3931 u96 96),(R (R Z7051 u82 82) u118 118),(R u65 Z446 65)⟩,⟨Z1308,Z5049,(R (R Z7668 u104 104) u108 108),Z1308⟩,⟨(R Z2105 u42 42),Z5853,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3091,Z6592,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),(R Z4238 u84 84),(R (R Z7197 u82 82) u108 108),(R u15 Z621 15)⟩,⟨(R Z1443 u96 96),Z5183,(R Z7779 u104 104),(R Z1443 u96 96)⟩,⟨Z2352,Z6054,Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z6715,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4498,Z7295,(R u15 Z765 15)⟩,⟨(R Z1631 u24 24),(R Z5420 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z6824 u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z6852 u110 110),(R u65 Z19 65)⟩,⟨(R u22 Z882 22),(R Z4550 u96 96),(R Z7355 u104 104),(R u22 Z882 22)⟩,⟨Z1809,(R Z5537 u96 96),Z1809,Z1809⟩,⟨Z2654,Z6260,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z6977 u108 108),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z4933 u84 84),Z7585,(R u88 Z1158 88)⟩,⟨Z1935,(R Z5729 u96 96),Z1935,Z1935⟩,⟨(R u113 Z2953 113),Z6500,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4104,(R Z7114 u110 110),(R u106 Z500 106)⟩,⟨Z1356,Z5093,(R Z7700 u108 108),Z1356⟩,⟨Z2189,Z5915,Z2189,Z2189⟩,⟨Z3124,(R (R Z6640 u104 104) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z692,Z4362,(R (R Z7234 u82 82) u110 110),Z692⟩,⟨Z1497,(R Z5234 u84 84),(R (R Z7824 u104 104) u108 108),Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6098,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6746 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z6877 u108 108),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z4632,(R Z7397 u118 118),(R Z965 u84 84)⟩,⟨(R u36 Z1828 36),Z5573,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),Z6320,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3832,(R Z7002 u104 104),(R Z298 u86 86)⟩,⟨Z1268,Z4987,(R (R Z7625 u108 108) u118 118),Z1268⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5803,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3002,Z6536,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),(R Z4148 u96 96),(R Z7155 u104 104),(R u79 Z556 79)⟩,⟨Z1394,Z5130,(R Z7724 u108 108),Z1394⟩,⟨(R u36 Z2247 36),Z5992,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3177,(R (R Z6675 u108 108) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z727 15),Z4412,(R Z7257 u82 82),(R u15 Z727 15)⟩,⟨(R u22 Z1514 22),(R (R Z5265 u84 84) u96 96),(R Z7847 u108 108),(R u22 Z1514 22)⟩,⟨(R u49 Z2518 49),Z6148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z6768,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z6904 u82 82),Z88⟩,⟨(R Z995 u24 24),Z4694,(R Z7442 u118 118),(R Z995 u24 24)⟩,⟨Z1885,(R Z5607 u96 96),Z1885,Z1885⟩,⟨Z2806,Z6416,Z2806,Z2806⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3875,(R (R Z7032 u110 110) u118 118),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1296,Z5026,Z7643,Z1296⟩,⟨Z2032,Z5825,Z2032,Z2032⟩,⟨(R u127 Z3050 127),(R Z6564 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z594,(R Z4200 u84 84),(R (R Z7181 u82 82) u104 104),Z594⟩,⟨Z1410,Z5162,(R Z7751 u104 104),Z1410⟩,⟨Z2319,Z6027,Z2319,Z2319⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6700 u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4456,(R (R Z7278 u82 82) u108 108),(R u79 Z750 79)⟩,⟨Z1553,(R Z5300 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2539 113),(R Z6182 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3437,(R Z6791 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z6934,Z141⟩,⟨(R u22 Z1082 22),(R Z4904 u84 84),(R (R Z7481 u108 108) u118 118),(R u22 Z1082 22)⟩,⟨Z1918,(R Z5662 u96 96),Z1918,Z1918⟩,⟨(R Z2882 u24 24),Z6460,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4056 u84 84),Z7069,(R u65 Z452 65)⟩,⟨Z1317,Z5053,(R Z7672 u104 104),Z1317⟩,⟨(R u106 Z2112 106),Z5857,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3095,(R Z6603 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z646 79),(R Z4246 u84 84),(R Z7201 u82 82),(R u79 Z646 79)⟩,⟨Z1447,Z5187,(R Z7788 u108 108),Z1447⟩,⟨Z2362,Z6063,Z2362,Z2362⟩,⟨(R u127 Z3251 127),Z6721,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4510,(R Z7303 u110 110),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5430,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6212 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3500,Z6828,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z6856 u104 104),(R u65 Z23 65)⟩,⟨Z923,Z4598,(R Z7372 u108 108),Z923⟩,⟨(R Z1814 u100 100),(R Z5541 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6280 u110 110),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z244,Z3769,Z6981,Z244⟩,⟨Z1171,Z4966,(R Z7598 u104 104),Z1171⟩,⟨Z1939,(R Z5745 u96 96),Z1939,Z1939⟩,⟨Z2965,(R Z6508 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z506,Z4114,(R Z7121 u104 104),Z506⟩,⟨Z1370,Z5106,Z7704,Z1370⟩,⟨Z2212,(R Z5947 u118 118),Z2212,Z2212⟩,⟨(R u63 Z3128 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4374,(R (R Z7241 u82 82) u104 104),Z703⟩,⟨(R u22 Z1502 22),(R Z5244 u84 84),(R (R (R Z7828 u104 104) u110 110) u118 118),(R u22 Z1502 22)⟩,⟨Z2468,(R Z6104 u82 82),Z2468,Z2468⟩,⟨(R u63 Z3271 63),(R Z6752 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z6882,(R u1 Z40 1)⟩,⟨Z972,Z4640,Z7423,Z972⟩,⟨(R u36 Z1832 36),Z5579,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2743 113),(R Z6330 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3849,(R Z7011 u108 108),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1283,Z5000,(R Z7629 u110 110),Z1283⟩,⟨Z1990,Z5807,Z1990,Z1990⟩,⟨Z3006,(R Z6543 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z574,Z4170,(R (R Z7165 u108 108) u118 118),Z574⟩,⟨Z1398,Z5137,(R (R Z7728 u110 110) u118 118),Z1398⟩,⟨(R u36 Z2251 36),(R Z6002 u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3196,(R (R Z6682 u108 108) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),Z4416,(R (R Z7261 u82 82) u110 110),(R u15 Z732 15)⟩,⟨(R u22 Z1518 22),(R Z5279 u84 84),(R Z7852 u118 118),(R u22 Z1518 22)⟩,⟨(R u113 Z2527 113),(R Z6154 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6775 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R Z6908 u82 82),(R u1 Z92 1)⟩,⟨(R u22 Z1026 22),Z4708,(R Z7451 u118 118),(R u22 Z1026 22)⟩,⟨Z1894,Z5628,Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6428,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3881,(R Z7038 u82 82),Z406⟩,⟨Z1300,Z5032,Z7649,Z1300⟩,⟨Z2038,Z5829,Z2038,Z2038⟩,⟨(R u127 Z3061 127),Z6572,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z605,(R (R Z4210 u84 84) u96 96),(R (R Z7186 u82 82) u118 118),Z605⟩,⟨Z1414,Z5168,(R (R Z7759 u108 108) u110 110),Z1414⟩,⟨Z2341,(R Z6034 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3234 63),Z6706,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R (R Z7286 u82 82) u108 108),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6192 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z6813 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3735,(R Z6939 u104 104),(R u72 Z172 72)⟩,⟨(R u22 Z1086 22),Z4916,(R Z7486 u118 118),(R u22 Z1086 22)⟩,⟨Z1923,Z5698,Z1923,Z1923⟩,⟨(R u88 Z2892 88),Z6472,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z480,Z4070,Z7081,Z480⟩,⟨Z1324,(R Z5060 u84 84),(R (R Z7680 u108 108) u118 118),Z1324⟩,⟨Z2121,Z5861,Z2121,Z2121⟩,⟨Z3101,(R Z6612 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),Z4314,(R (R Z7220 u82 82) u104 104),(R u79 Z657 79)⟩,⟨Z1478,Z5191,(R Z7794 u118 118),Z1478⟩,⟨(R Z2369 u42 42),(R Z6074 u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3255 127),Z6725,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z811,(R Z4522 u96 96),(R Z7330 u118 118),Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3512,(R Z6834 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R (R Z6865 u104 104) u110 110),(R u65 Z27 65)⟩,⟨Z938,Z4607,(R (R Z7381 u104 104) u118 118),Z938⟩,⟨(R u36 Z1820 36),Z5555,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2694 u100 100),Z6292,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z269 u8 8),Z3813,(R Z6990 u118 118),(R Z269 u8 8)⟩,⟨Z1235,Z4974,(R Z7612 u104 104),Z1235⟩,⟨Z1943,(R Z5749 u96 96),Z1943,Z1943⟩,⟨(R Z2989 u42 42),(R Z6516 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4122 u84 84),(R Z7126 u118 118),(R u15 Z531 15)⟩,⟨Z1377,Z5112,(R Z7712 u104 104),Z1377⟩,⟨Z2230,(R Z5964 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z6652 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,Z4388,(R (R Z7246 u82 82) u118 118),Z714⟩,⟨Z1506,(R Z5254 u84 84),(R (R Z7832 u104 104) u118 118),Z1506⟩,⟨Z2479,Z6120,Z2479,Z2479⟩,⟨(R u127 Z3291 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z6889,(R u1 Z44 1)⟩,⟨Z979,Z4676,(R Z7429 u108 108),Z979⟩,⟨(R u36 Z1836 36),Z5584,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2761,(R Z6344 u118 118),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R (R Z7018 u104 104) u110 110),(R u79 Z341 79)⟩,⟨Z1288,(R Z5008 u96 96),Z7635,Z1288⟩,⟨Z2015,Z5811,Z2015,Z2015⟩,⟨(R u106 Z3011 106),(R Z6551 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z585,Z4178,(R Z7169 u110 110),Z585⟩,⟨Z1402,(R Z5144 u96 96),(R Z7734 u104 104),Z1402⟩,⟨Z2261,Z6008,Z2261,Z2261⟩,⟨Z3201,(R Z6687 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),(R Z4426 u96 96),(R (R Z7265 u82 82) u104 104),(R u79 Z742 79)⟩,⟨Z1533,(R Z5283 u84 84),Z1533,Z1533⟩,⟨(R u113 Z2531 113),(R Z6164 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,Z6781,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R Z6914 u82 82),(R u65 Z117 65)⟩,⟨Z1064,Z4716,(R Z7459 u118 118),Z1064⟩,⟨Z1901,Z5647,Z1901,Z1901⟩,⟨(R u127 Z2847 127),Z6440,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R Z7044 u82 82),(R u65 Z434 65)⟩,⟨Z1304,Z5043,Z7657,Z1304⟩,⟨(R u36 Z2047 36),Z5833,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3071,(R Z6583 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z615 u108 108),(R Z4224 u84 84),(R Z7191 u82 82),(R Z615 u108 108)⟩,⟨Z1430,Z5178,(R Z7766 u118 118),Z1430⟩,⟨(R Z2345 u110 110),Z6042,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3239 63),(R Z6711 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4482,(R (R Z7290 u82 82) u118 118),(R u15 Z759 15)⟩,⟨(R Z1627 u24 24),(R Z5309 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6198 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,Z6818,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3745,(R Z6944 u118 118),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),(R Z4923 u84 84),(R Z7573 u108 108),(R u22 Z1096 22)⟩,⟨Z1927,(R Z5717 u96 96),Z1927,Z1927⟩,⟨(R u49 Z2920 49),(R Z6480 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4078 u96 96),(R Z7100 u104 104),(R Z485 u42 42)⟩,⟨Z1333,(R Z5065 u84 84),(R Z7684 u110 110),Z1333⟩,⟨(R u106 Z2172 106),Z5865,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,Z6627,Z3112,Z3112⟩⟩,⟨⟨Z669,(R Z4328 u96 96),(R (R Z7225 u82 82) u118 118),Z669⟩,⟨Z1482,(R Z5222 u84 84),(R (R Z7801 u104 104) u118 118),Z1482⟩,⟨(R Z2373 u42 42),Z6080,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3259 127),(R Z6729 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4534 u96 96),(R Z7338 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z1756 106),Z5517,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2624 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3531,Z6838,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R Z6846 u118 118),(R u1 Z9 1)⟩,⟨(R u22 Z876 22),(R Z4544 u96 96),(R Z7349 u110 110),(R u22 Z876 22)⟩,⟨Z1782,(R Z5533 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z6248,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z6973,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z4929 u84 84),(R Z7581 u104 104),(R Z1153 u24 24)⟩,⟨Z1932,(R Z5724 u96 96),Z1932,Z1932⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z496,Z4098,Z7107,Z496⟩,⟨(R Z1340 u82 82),(R Z5071 u84 84),(R Z7692 u108 108),(R Z1340 u82 82)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5870,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z6636 u104 104) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z689,Z4354,(R Z7230 u82 82),Z689⟩,⟨Z1494,(R Z5231 u84 84),(R (R Z7818 u104 104) u108 108),Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6092,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z6737,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z6874 u108 108) u110 110),(R u65 Z32 65)⟩,⟨Z960,Z4626,(R Z7391 u108 108),Z960⟩,⟨(R u36 Z1825 36),Z5563,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6312,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u72 Z286 72),Z3829,(R Z6997 u110 110),(R u72 Z286 72)⟩,⟨Z1262,(R Z4980 u96 96),(R Z7618 u108 108),Z1262⟩,⟨(R (R Z1973 u104 104) u118 118),Z5793,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2995,(R Z6528 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z550 79),Z4142,Z7144,(R u79 Z550 79)⟩,⟨Z1390,Z5125,(R Z7717 u104 104),Z1390⟩,⟨(R Z2238 u108 108),Z5984,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6668 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4404,(R Z7254 u82 82),(R Z722 u110 110)⟩,⟨(R u22 Z1511 22),(R (R Z5262 u84 84) u96 96),(R (R (R Z7844 u108 108) u110 110) u118 118),(R u22 Z1511 22)⟩,⟨(R u49 Z2509 49),(R Z6142 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z6763 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,Z6900,(R u65 Z66 65)⟩,⟨Z990,Z4688,(R Z7439 u108 108),Z990⟩,⟨(R u36 Z1844 36),(R Z5604 u96 96),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u22 Z2771 22),Z6406,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3866,(R (R Z7027 u108 108) u110 110),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1293,Z5023,Z7640,Z1293⟩,⟨(R Z2028 u104 104),Z5816,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z6560,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z590,(R Z4194 u84 84),(R Z7176 u82 82),Z590⟩,⟨Z1407,Z5159,(R Z7744 u110 110),Z1407⟩,⟨Z2314,Z6020,Z2314,Z2314⟩,⟨(R Z3225 u118 118),(R (R Z6695 u110 110) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4448,(R (R Z7275 u82 82) u104 104),(R u79 Z747 79)⟩,⟨(R Z1549 u96 96),(R Z5290 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2536 113),(R Z6172 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,(R Z6788 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R Z6925 u104 104),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),Z4726,(R Z7473 u104 104),(R Z1074 u86 86)⟩,⟨Z1912,(R Z5659 u96 96),Z1912,Z1912⟩,⟨Z2859,Z6450,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3955,(R Z7052 u82 82),(R u65 Z447 65)⟩,⟨Z1311,Z5050,(R (R Z7669 u104 104) u110 110),Z1311⟩,⟨(R Z2107 u42 42),Z5854,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3092,(R Z6596 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),(R Z4240 u84 84),(R (R Z7198 u82 82) u110 110),(R u15 Z622 15)⟩,⟨(R Z1444 u84 84),Z5184,(R (R Z7780 u104 104) u118 118),(R Z1444 u84 84)⟩,⟨Z2356,Z6056,Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z6716,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4500,Z7296,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5422,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z6825 u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z6853,(R u65 Z20 65)⟩,⟨Z888,(R Z4552 u96 96),(R Z7357 u108 108),Z888⟩,⟨Z1810,(R Z5538 u96 96),Z1810,Z1810⟩,⟨Z2662,Z6264,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z6978 u110 110),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R Z4934 u84 84),Z7587,(R u88 Z1159 88)⟩,⟨Z1936,(R Z5738 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2955 113),Z6504,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4106,Z7115,(R u106 Z501 106)⟩,⟨Z1364,Z5102,(R Z7701 u110 110),Z1364⟩,⟨Z2191,Z5922,Z2191,Z2191⟩,⟨(R u63 Z3125 63),(R Z6642 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,Z4366,(R Z7235 u82 82),Z694⟩,⟨Z1499,(R (R Z5236 u84 84) u96 96),(R (R (R Z7825 u104 104) u108 108) u118 118),Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6099,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6747,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z6878 u110 110),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4634,(R Z7419 u110 110),(R Z966 u84 84)⟩,⟨(R u36 Z1829 36),Z5575,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2719 49),(R Z6322 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3842,(R Z7004 u108 108),Z300⟩,⟨Z1273,Z4989,(R Z7626 u108 108),Z1273⟩,⟨Z1977,Z5804,Z1977,Z1977⟩,⟨(R u106 Z3003 106),Z6539,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4158,(R Z7157 u104 104),(R u79 Z557 79)⟩,⟨Z1395,Z5134,(R (R Z7725 u108 108) u118 118),Z1395⟩,⟨Z2248,Z5995,Z2248,Z2248⟩,⟨Z3188,(R (R Z6676 u108 108) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),Z4413,(R (R Z7258 u82 82) u104 104),(R u15 Z728 15)⟩,⟨(R u22 Z1515 22),(R (R Z5266 u84 84) u96 96),(R (R Z7848 u108 108) u118 118),(R u22 Z1515 22)⟩,⟨(R u49 Z2524 49),(R Z6150 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z6770,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R Z6905 u82 82),(R u1 Z89 1)⟩,⟨(R Z996 u24 24),Z4696,(R Z7446 u104 104),(R Z996 u24 24)⟩,⟨Z1886,Z5621,Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6420,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3878,(R Z7034 u118 118),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1297,Z5027,(R Z7645 u104 104),Z1297⟩,⟨Z2033,Z5826,Z2033,Z2033⟩,⟨(R u127 Z3051 127),Z6566,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z599,(R Z4202 u84 84),(R (R Z7183 u82 82) u108 108),Z599⟩,⟨Z1411,Z5163,(R (R Z7752 u104 104) u118 118),Z1411⟩,⟨Z2321,Z6028,Z2321,Z2321⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6702 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4460,(R (R (R Z7283 u82 82) u108 108) u110 110),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6184 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,Z6792,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z155,Z3719,Z6935,Z155⟩,⟨(R u22 Z1083 22),(R Z4910 u96 96),(R Z7483 u110 110),(R u22 Z1083 22)⟩,⟨Z1919,Z5676,Z1919,Z1919⟩,⟨(R Z2883 u24 24),Z6464,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z455,Z4062,Z7070,Z455⟩,⟨Z1318,Z5054,(R Z7673 u108 108),Z1318⟩,⟨(R u106 Z2113 106),Z5858,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3096,(R Z6604 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z647 79),(R Z4248 u84 84),(R Z7215 u82 82),(R u79 Z647 79)⟩,⟨Z1464,Z5188,(R (R Z7789 u108 108) u118 118),Z1464⟩,⟨Z2363,Z6068,Z2363,Z2363⟩,⟨(R u127 Z3252 127),Z6722,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u72 Z789 72) 79),Z4512,Z7304,(R u79 (R u72 Z789 72) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6214 u82 82) u108 108),Z2594,Z2594⟩,⟨Z3506,Z6829,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z6858 u108 108),(R u65 Z24 65)⟩,⟨Z924,Z4600,(R (R Z7378 u104 104) u108 108),Z924⟩,⟨(R Z1815 u100 100),Z5551,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2667 36),Z6284,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z247,Z3771,(R Z6985 u104 104),Z247⟩,⟨Z1181,(R Z4968 u96 96),(R Z7600 u108 108),Z1181⟩,⟨Z1940,(R Z5746 u96 96),Z1940,Z1940⟩,⟨Z2978,Z6512,Z2978,Z2978⟩⟩,⟨⟨Z512,Z4116,(R Z7123 u108 108),Z512⟩,⟨Z1371,Z5107,(R Z7705 u104 104),Z1371⟩,⟨Z2214,Z5956,Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z705,Z4376,(R (R Z7243 u82 82) u108 108),Z705⟩,⟨Z1503,(R Z5245 u84 84),(R (R Z7829 u104 104) u110 110),Z1503⟩,⟨Z2469,Z6108,Z2469,Z2469⟩,⟨(R u63 Z3272 63),(R Z6753 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z6883 u118 118),(R u1 Z41 1)⟩,⟨Z973,Z4644,Z7424,Z973⟩,⟨(R u36 Z1833 36),Z5581,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2744 113),(R Z6332 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3854,(R Z7012 u110 110),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1285,(R Z5003 u96 96),Z7631,Z1285⟩,⟨Z1999,Z5808,Z1999,Z1999⟩,⟨(R u106 Z3007 106),(R Z6544 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z579,Z4172,(R Z7166 u108 108),Z579⟩,⟨Z1399,(R Z5139 u96 96),(R Z7730 u118 118),Z1399⟩,⟨Z2252,(R Z6003 u104 104),Z2252,Z2252⟩,⟨Z3197,(R (R Z6683 u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),Z4420,(R Z7262 u82 82),(R u15 Z735 15)⟩,⟨Z1519,(R Z5280 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6158,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z6776,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,(R (R Z6910 u82 82) u104 104),(R u1 Z104 1)⟩,⟨(R u22 Z1027 22),Z4710,(R Z7454 u104 104),(R u22 Z1027 22)⟩,⟨Z1896,Z5629,Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R Z6430 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7040 u82 82),(R u1 Z414 1)⟩,⟨Z1301,Z5033,(R Z7650 u118 118),Z1301⟩,⟨(R u36 Z2041 36),Z5830,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3062 127),(R Z6575 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z612,(R (R Z4212 u84 84) u96 96),(R Z7187 u82 82),Z612⟩,⟨Z1418,Z5169,(R Z7760 u108 108),Z1418⟩,⟨(R Z2342 u110 110),(R Z6036 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3235 63),Z6707,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4470 u96 96),(R (R Z7287 u82 82) u110 110),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5306 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6194 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z6815,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3739,(R Z6941 u108 108),(R u72 Z178 72)⟩,⟨(R u22 Z1093 22),Z4917,(R Z7488 u118 118),(R u22 Z1093 22)⟩,⟨Z1924,Z5699,Z1924,Z1924⟩,⟨(R u88 Z2903 88),(R Z6474 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z482 u42 42),Z4072,Z7095,(R Z482 u42 42)⟩,⟨Z1326,(R Z5061 u84 84),(R Z7681 u108 108),Z1326⟩,⟨Z2135,Z5862,Z2135,Z2135⟩,⟨Z3106,Z6620,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),Z4316,(R (R Z7222 u82 82) u108 108),(R u79 Z658 79)⟩,⟨Z1479,Z5192,Z7795,Z1479⟩,⟨(R Z2370 u42 42),(R Z6075 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3256 127),(R Z6726 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4524 u96 96),Z7332,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6223 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3514,(R Z6835 u110 110),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z6866 u104 104),(R u65 Z28 65)⟩,⟨Z939,Z4608,(R Z7382 u104 104),Z939⟩,⟨(R u36 Z1821 36),Z5556,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2695 u84 84),Z6298,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u72 Z275 72),Z3814,Z6992,(R u72 Z275 72)⟩,⟨Z1236,Z4975,(R (R Z7613 u104 104) u108 108),Z1236⟩,⟨Z1944,(R Z5750 u96 96),Z1944,Z1944⟩,⟨(R Z2990 u42 42),(R Z6518 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4124 u84 84),Z7127,(R u79 Z539 79)⟩,⟨Z1381,Z5113,(R (R Z7713 u104 104) u108 108),Z1381⟩,⟨Z2231,Z5968,Z2231,Z2231⟩,⟨(R u127 Z3154 127),(R Z6655 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z718,Z4390,(R Z7247 u82 82),Z718⟩,⟨Z1507,(R Z5255 u84 84),(R Z7834 u108 108),Z1507⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6126,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3292 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z6894 u104 104),(R u1 Z45 1)⟩,⟨Z980,Z4678,Z7431,Z980⟩,⟨(R u36 Z1837 36),Z5585,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u22 Z2762 22),Z6346,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R Z7019 u104 104),(R u79 Z343 79)⟩,⟨Z1289,(R Z5009 u96 96),(R Z7636 u104 104),Z1289⟩,⟨Z2016,Z5812,Z2016,Z2016⟩,⟨Z3013,(R Z6552 u108 108),Z3013,Z3013⟩⟩,⟨⟨Z586,Z4182,Z7171,Z586⟩,⟨Z1403,(R Z5145 u96 96),(R Z7736 u108 108),Z1403⟩,⟨(R u36 Z2262 36),(R Z6011 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3203,(R Z6688 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R Z4428 u96 96),(R (R Z7267 u82 82) u108 108),(R u79 Z743 79)⟩,⟨Z1536,(R Z5284 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6166,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z6782,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R (R Z6915 u82 82) u118 118),(R u65 Z118 65)⟩,⟨Z1069,Z4718,(R (R Z7469 u104 104) u108 108),Z1069⟩,⟨Z1905,Z5648,Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R Z6442 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3903,(R (R Z7046 u82 82) u104 104),(R u65 Z437 65)⟩,⟨Z1305,Z5045,(R Z7660 u104 104),Z1305⟩,⟨(R Z2054 u8 8),Z5834,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3085,(R Z6584 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z616 u108 108),(R Z4230 u84 84),(R Z7192 u82 82),(R Z616 u108 108)⟩,⟨Z1436,Z5179,(R Z7768 u118 118),Z1436⟩,⟨Z2347,Z6044,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6712 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4490,(R Z7291 u82 82),(R u15 Z761 15)⟩,⟨(R Z1628 u24 24),(R Z5310 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),(R Z6200 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,Z6819,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3746,(R Z6969 u118 118),(R u1 Z207 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4924 u84 84),(R Z7574 u110 110),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1928,(R Z5720 u96 96),Z1928,Z1928⟩,⟨(R u49 Z2921 49),Z6483,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,(R Z4080 u96 96),(R Z7102 u108 108),Z486⟩,⟨(R Z1335 u82 82),(R Z5067 u84 84),(R Z7685 u118 118),(R Z1335 u82 82)⟩,⟨(R u106 Z2182 106),Z5866,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3115,Z6628,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4334,(R Z7226 u82 82),Z671⟩,⟨Z1483,(R Z5223 u84 84),(R Z7802 u104 104),Z1483⟩,⟨Z2401,(R Z6082 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z6730,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4536 u96 96),(R Z7339 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z1758 106),Z5519,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2632 113),(R Z6230 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z6839,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36665 ok36665)
