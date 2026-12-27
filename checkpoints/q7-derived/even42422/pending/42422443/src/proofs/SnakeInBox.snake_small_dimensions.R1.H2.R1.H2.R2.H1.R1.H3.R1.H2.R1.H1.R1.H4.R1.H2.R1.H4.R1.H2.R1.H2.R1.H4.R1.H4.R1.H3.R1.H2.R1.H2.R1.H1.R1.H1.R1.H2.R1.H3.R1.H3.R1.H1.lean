import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s23444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550679928886) (lf 57349) (lf 57349)) (node (lf 1053937981860438154) (lf 1098989367538212938) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12765696389844703002650) (lf 972891874627551270) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249050861)) (node (node (lf 95117487743115) (lf 945830694914506760) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852236851) (lf 945837295004172300) (lf 7852236851) (lf 7852236851)) (node (lf 7047274535) (lf 8560226102284798001212) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 3691175955) (lf 14965588004) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 115458653700134) (lf 516143) (lf 516143)) (lf 7449731119) (lf 3178857)) (node (node (lf 1564823) (lf 936853737799548978) (lf 1564823) (lf 1564823)) (node (lf 62128917192783) (lf 828755793682972708) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279) (lf 1277980))) (node (node (node (lf 4630618117) (lf 123159932829786) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 1099000918718709842) (lf 7315234829) (lf 7315234829)) (node (lf 778331) (lf 8560199070791429079082) (lf 778331) (lf 778331)) (lf 2105595)) (node (node (lf 9731956875) (lf 846753702135431180) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161174) (lf 6789167508031340363788) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136905372803301) (lf 9003074065242245660740) (lf 136905372803301) (lf 136905372803301)) (lf 3211569)) (node (node (lf 1946378251) (lf 122609505796132) (lf 1946378251) (lf 1946378251)) (node (lf 117661570228358) (lf 882806691967041592) (lf 117661570228358) (lf 117661570228358)) (lf 111225898279995991999184976) (lf 3449251)) (node (node (lf 10773348923201055662084) (lf 1044957721445335096) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1080987069898670224) (lf 936849882931986468) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 136905775554745) (lf 100066832859176))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 828743704423890952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9445746397715736690848) (lf 9002920932959310135346) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 8658067569)) (node (node (lf 79724190736521) (lf 12819005476) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 7674692288364302270476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906726091) (lf 3162439)) (node (node (lf 1279039888305635340) (lf 105015306240038) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15906513099) (lf 1098981673104474172) (lf 15906513099) (lf 15906513099)) (lf 7718199347) (lf 92368640737296)) (node (node (lf 3825541157) (lf 909834889686761540) (lf 3825541157) (lf 3825541157)) (node (lf 7852417093) (lf 1044942872669356068) (lf 7852417093) (lf 7852417093)) (lf 9187586568371679461560) (lf 95669054717996))) (node (node (node (lf 5033517067) (lf 14966489151) (lf 5033517067) (lf 5033517067)) (node (lf 1369155862324903952) (lf 9002812823478508863496) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 7047258149) (lf 7969903268128231079992) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 14161191059) (lf 111060607295562) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 9003074034455920082956) (lf 68723570860061) (lf 68723570860061)) (lf 16175177963) (lf 3342673)) (node (node (lf 6936696433977169445004) (lf 129755190755366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906414733) (lf 1098993767732379730) (lf 15906414733) (lf 15906414733)) (lf 139104933028083) (lf 138548129792016)) (node (node (lf 1400875) (lf 1099000917779185732) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 1062968266563715108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099) (lf 8855274920576303972398)))) (node (node (node (node (lf 1106053) (lf 123157785346106) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 972891875097378896) (lf 3020251173) (lf 3020251173)) (node (lf 120410684874907) (lf 7231952432688632627242) (lf 120410684874907) (lf 120410684874907)) (lf 139104664527037)) (node (node (lf 9731940485) (lf 1062924286098661384) (lf 9731940485) (lf 9731940485)) (node (lf 7852204069) (lf 76968364376076) (lf 7852204069) (lf 7852204069)) (node (lf 15638257863) (lf 9002983988851651575868) (lf 15638257863) (lf 15638257863)) (lf 3195173)) (node (node (lf 12282159239) (lf 105015708942372) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 1062942980480794666) (lf 1613893) (lf 1613893)) (lf 16175194287) (lf 3342697)) (node (node (lf 8191210140627507527822) (lf 1062972119552196658) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271053890756686) (lf 936842186350477348) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16577650871) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 1099000919121363032) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827035) (lf 9002983978956046925866) (lf 1827035) (lf 1827035)) (lf 2105535)) (node (node (lf 11745222795) (lf 1004410478438940684) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 8707628891700623392780) (lf 8120639543) (lf 8120639543)) (node (lf 1117024664621465828) (lf 7969930299621600002122) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359031)) (node (node (lf 10537361555) (lf 118760074313764) (lf 10537361555) (lf 10537361555)) (node (lf 1486246157188972619) (lf 945857086750343224) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 141303419347177) (lf 3375485)) (node (node (lf 10847144907794660253702) (lf 882810542942093372) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 63228026183699) (lf 1098979471933243428) (lf 63228026183699) (lf 63228026183699)) (lf 141303956283625) (lf 123156577386536))) (node (node (node (lf 9740061023700435124228) (lf 131956428636256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130854635823246) (lf 828737101985251336) (lf 130854635823246) (lf 130854635823246)) (node (lf 1594336947366314084) (lf 9003074055346641010738) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8657969249)) (node (node (lf 114909770817677) (lf 14966489126) (lf 114909770817677) (lf 114909770817677)) (node (lf 103916399583387) (lf 7969876222341210996748) (lf 103916399583387) (lf 103916399583387)) (lf 16846250187) (lf 3342663)) (node (node (lf 1279055281669775372) (lf 105015977410598) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 13624713357) (lf 1044942875622441028) (lf 13624713357) (lf 13624713357)) (lf 16443662515) (lf 94567664025616)) (node (node (lf 57728185999397) (lf 936856481008582724) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 972886377069330468) (lf 1761367) (lf 1761367)) (lf 8389615731) (lf 1409068))) (node (node (node (lf 11476787339) (lf 81372988039176) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 9002839845076273135624) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852564549) (lf 8560226100085774745656) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 14161240211) (lf 115461539922002) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 103364025614372) (lf 68723570745373) (lf 68723570745373)) (lf 16175177957) (lf 3408215)) (node (node (lf 221207) (lf 134155384815654) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 1062977065341255784) (lf 44535523139655) (lf 44535523139655)) (lf 138555110105330) (lf 136349106503696)) (node (node (lf 10994736881380184383498) (lf 1044943972181205062) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6510288983) (lf 1099008059235991588) (lf 6510288983) (lf 6510288983)) (lf 14020102025499227619436) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 1785946) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1062972121565462608) (lf 24741897609229) (lf 24741897609229)) (node (lf 2072795) (lf 7305757423382114566186) (lf 2072795) (lf 2072795)) (lf 1056891)) (node (node (lf 95118293049477) (lf 81373256474636) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 891789696731217932) (lf 31339772796967) (lf 31339772796967)) (node (lf 1908841) (lf 7969903274725300846660) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 5973155849) (lf 107764957872164) (lf 5973155849) (lf 5973155849)) (node (lf 1468229559387799623) (lf 882803393432158258) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16040911023) (lf 3309933)) (node (node (lf 6509830173) (lf 882806688410271800) (lf 6509830173) (lf 6509830173)) (node (lf 14027448465) (lf 846774590507466788) (lf 14027448465) (lf 14027448465)) (lf 66528306077785) (lf 6420241649148895789096))) (node (node (node (lf 882786900221427845) (lf 119860592590926) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 130304812884109) (lf 1099008059235991647) (lf 130304812884109) (lf 130304812884109)) (node (lf 12987084341976450662480) (lf 7969822200036403380274) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 2023663)) (node (node (lf 13892968591) (lf 1004418175020449804) (lf 13892968591) (lf 13892968591)) (node (lf 8120639529) (lf 7231952416195958210572) (lf 8120639529) (lf 8120639529)) (node (lf 1117024664621449384) (lf 8707836094666878156880) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506491)) (node (node (lf 12550627475) (lf 127558314950692) (lf 12550627475) (lf 12550627475)) (node (lf 14698537163) (lf 1098979474081218616) (lf 14698537163) (lf 14698537163)) (lf 9445818464107210014928) (lf 3506557)) (node (node (lf 31338833174565) (lf 972882535489667132) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092909203) (lf 936852081955274788) (lf 133605092909203) (lf 133605092909203)) (lf 136905641107641) (lf 113260972589096))) (node (node (node (lf 79174032212100) (lf 138555109113976) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154452497) (lf 1044909887320260616) (lf 3154452497) (lf 3154452497)) (node (lf 1925351) (lf 9002857885863061717048) (lf 1925351) (lf 1925351)) (lf 17249018097)) (node (node (lf 936828446616682632) (lf 122607895740472) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010609527555859234970) (lf 7969930265536739541004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68727060930661) (lf 3342667)) (node (node (lf 88521223348365) (lf 122608834625574) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712325) (lf 936859783100235850) (lf 1712325) (lf 1712325)) (lf 16846315699) (lf 9150404794865009737744)) (node (node (lf 7046766601) (lf 1044942878508122180) (lf 7046766601) (lf 7046766601)) (node (lf 119311441748119) (lf 1062960569982205988) (lf 119311441748119) (lf 119311441748119)) (lf 8255135803) (lf 113261241024556))) (node (node (node (lf 1155085) (lf 122604673613832) (lf 1155085) (lf 1155085)) (node (lf 133053390700723) (lf 7969876220142187741192) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443580645) (lf 9002983986652628320312) (lf 16443580645) (lf 16443580645)) (lf 3293453)) (node (node (lf 85771907383428) (lf 127553281785951) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100905906333) (lf 115458653700132) (lf 139100905906333) (lf 139100905906333)) (lf 16175177901) (lf 3408225)) (node (node (lf 1319067) (lf 882798991828877354) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 103358119854116) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 8265123208911926280208)) (node (node (lf 102815948431499) (lf 1004417079669555274) (lf 102815948431499) (lf 102815948431499)) (node (lf 991321) (lf 882806686598234150) (lf 991321) (lf 991321)) (lf 139105067245805) (lf 9150512897748741242926)))) (node (node (node (node (lf 872488965) (lf 2064508) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 972892974609006674) (lf 3020201997) (lf 3020201997)) (node (lf 2072733) (lf 8707709972986590625834) (lf 2072733) (lf 2072733)) (lf 1007727)) (node (node (lf 1171471) (lf 122604942032908) (lf 1171471) (lf 1171471)) (node (lf 855785096552530070) (lf 1062926485121433612) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 13282196222757368004648) (lf 9002947964452679057476) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326247)) (node (node (lf 1261056277933637640) (lf 122608834625572) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12027736550504854511622) (lf 1044932980017791026) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 62129722695761) (lf 3482023)) (node (node (lf 10805813393) (lf 945860937456959544) (lf 10805813393) (lf 10805813393)) (node (lf 16175079633) (lf 846777889042399268) (lf 16175079633) (lf 16175079633)) (lf 113643491687329514818043960) (lf 8855211866882985787432))) (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 7969624018563054534664) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 106390194929471083827036192) (lf 9002857882564526833714) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 1958079)) (node (node (lf 1140957193) (lf 1044957718492545036) (lf 1140957193) (lf 1140957193)) (node (lf 16644513974) (lf 9002839847275296391180) (lf 16644513974) (lf 16644513974)) (node (lf 8255266891) (lf 9003074076237361938520) (lf 8255266891) (lf 8255266891)) (lf 3195205)) (node (node (lf 14698373275) (lf 134153237332004) (lf 14698373275) (lf 14698373275)) (node (lf 129206509461643) (lf 936852086518841404) (lf 129206509461643) (lf 129206509461643)) (lf 1153054011731804368) (lf 3506559)) (node (node (lf 2751782921) (lf 1098981670956818492) (lf 2751782921) (lf 2751782921)) (node (lf 133055538421906) (lf 1098981670956531748) (lf 133055538421906) (lf 133055538421906)) (lf 136904835801273) (lf 136350717116456))) (node (node (node (lf 92368641532036) (lf 8855446079352376918102) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583670313) (lf 972852292208607240) (lf 7583670313) (lf 7583670313)) (node (lf 1876069) (lf 7969876246530466807864) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 5570453523) (lf 107762072412228) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 9002956940865608237068) (lf 1548349) (lf 1548349)) (lf 13429788193594314407980) (lf 3178833)) (node (node (lf 103914386137229) (lf 122609640030246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1712269) (lf 1062963871201722448) (lf 1712269) (lf 1712269)) (lf 8389599349) (lf 119856431841296)) (node (node (lf 15570763945) (lf 1062957271447494724) (lf 15570763945) (lf 15570763945)) (node (lf 9076798002144061571270) (lf 1098992666072973348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846315739) (lf 8855419034664868462636))) (node (node (node (lf 9887652990688889487364) (lf 909801897895477256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094107699) (lf 828743704692326412) (lf 4094107699) (lf 4094107699)) (node (lf 16443547845) (lf 9002893916859104002108) (lf 16443547845) (lf 16443547845)) (lf 3375389)) (node (node (lf 10470203524) (lf 134153237594228) (lf 10470203524) (lf 10470203524)) (node (lf 1135011022429847708) (lf 134150351650852) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 9298240007368016167084) (lf 3514795)) (node (node (lf 1826977) (lf 1004403883919212594) (lf 1826977) (lf 1826977)) (node (lf 8191291231262545068174) (lf 118753161691172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712130803) (lf 92369446043676)) (node (node (lf 129205167055019) (lf 1004421477716131914) (lf 129205167055019) (lf 129205167055019)) (node (lf 136354476007638) (lf 1062952873400696870) (lf 136354476007638) (lf 136354476007638)) (lf 16980598973) (lf 131953610063926))))) (node (node (node (node (node (lf 90117) (lf 9150666024534118629430) (lf 90117) (lf 90117)) (node (lf 1053944578930204810) (lf 1099000918181838922) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14698569931) (lf 1044949469739221030) (lf 14698569931) (lf 14698569931)) (lf 141304224653501)) (node (node (lf 9731940491) (lf 1004418174752014344) (lf 9731940491) (lf 9731940491)) (node (lf 7852154917) (lf 972858892768444428) (lf 7852154917) (lf 7852154917)) (node (lf 6912794663) (lf 8707800054874742849596) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 5838921751) (lf 122606955348004) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 134150351650854) (lf 1564859) (lf 1564859)) (lf 16175194347) (lf 3211625)) (node (node (lf 1826967) (lf 936846585403932722) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 846770192460890148) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 1044957723592818776) (lf 33538124849165) (lf 33538124849165)) (node (lf 778327) (lf 8707773023381373927466) (lf 778327) (lf 778327)) (lf 2105591)) (node (node (lf 9731956871) (lf 1004406080392364044) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 6936741460621285212172) (lf 1515577) (lf 1515577)) (node (lf 132506789388457) (lf 7969930297422576746566) (lf 132506789388457) (lf 132506789388457)) (lf 3244337)) (node (node (lf 3959660571) (lf 115461539381284) (lf 3959660571) (lf 3959660571)) (node (lf 126457663250566) (lf 891813891221798968) (lf 126457663250566) (lf 126457663250566)) (lf 132507192107241) (lf 3506553)) (node (node (lf 30239724216359) (lf 1062972119954849848) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 972878680487821348) (lf 1728595) (lf 1728595)) (lf 136905775456473) (lf 100066832859176))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (node (lf 104465350082702) (lf 846758102933405704) (lf 104465350082702) (lf 104465350082702)) (node (lf 843877) (lf 9002947954557074407474) (lf 843877) (lf 843877)) (lf 8658067553)) (node (node (lf 114908697059465) (lf 9932890148) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399648939) (lf 8560136003903971360780) (lf 103916399648939) (lf 103916399648939)) (lf 15906726059) (lf 3211591)) (node (node (lf 1279055281669775386) (lf 122607492284454) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 14027415693) (lf 936856484565352516) (lf 14027415693) (lf 14027415693)) (lf 16577896691) (lf 92368640737296)) (node (node (lf 2751766537) (lf 909834883244310596) (lf 2751766537) (lf 2751766537)) (node (lf 7852466245) (lf 1062957271447273508) (lf 7852466245) (lf 7852466245)) (lf 9445854497302006923448) (lf 95669054717996))) (node (node (node (lf 10403029131) (lf 127556167467103) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 7231952413996934955016) (lf 1466419) (lf 1466419)) (node (lf 7852630117) (lf 8707773031077955321912) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 12013723795) (lf 122609103700042) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 93468420816932) (lf 4094009373) (lf 4094009373)) (lf 132507057873069) (lf 3162451)) (node (node (lf 270363) (lf 129757338239014) (lf 270363) (lf 270363)) (node (lf 1941645) (lf 1044953870738718808) (lf 1941645) (lf 1941645)) (lf 139104933028069) (lf 113259361976336)) (node (node (lf 58827026571307) (lf 909835982755938374) (lf 58827026571307) (lf 58827026571307)) (node (lf 1777753) (lf 1098997064119549988) (lf 1777753) (lf 1777753)) (lf 9298289549712696230074) (lf 1425454)))) (node (node (node (node (lf 1138821) (lf 136351925076026) (lf 1138821) (lf 1138821)) (node (lf 4094009387) (lf 1004421478118785104) (lf 4094009387) (lf 4094009387)) (node (lf 9224371956382669815962) (lf 7969822195638356869162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980549821)) (node (node (lf 95118293082253) (lf 1098953083654496264) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852236837) (lf 765688905285795852) (lf 7852236837) (lf 7852236837)) (node (lf 16040911047) (lf 8707908141265799938108) (lf 16040911047) (lf 16040911047)) (lf 3227941)) (node (node (lf 14429642887) (lf 122607894986788) (lf 14429642887) (lf 14429642887)) (node (lf 178127595151364) (lf 1098971777499824170) (lf 178127595151364) (lf 178127595151364)) (lf 16040943823) (lf 3178861)) (node (node (lf 1318945) (lf 1099000916571226162) (lf 1318945) (lf 1318945)) (node (lf 1513262256791076880) (lf 972870983906312228) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 9150697582724241866934) (lf 138548935098396))) (node (node (node (lf 10000375941) (lf 138554572243056) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 1062977062656868447) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827031) (lf 6936804531906789441586) (lf 1827031) (lf 1827031)) (lf 2056439)) (node (node (lf 13892706443) (lf 909804096918732812) (lf 13892706443) (lf 13892706443)) (node (lf 3825655849) (lf 8707664920497642422284) (lf 3825655849) (lf 3825655849)) (node (lf 1080992019110461608) (lf 8560226109981379395658) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522871)) (node (node (lf 10537361547) (lf 118753631862820) (lf 10537361547) (lf 10537361547)) (node (lf 1486237360290619402) (lf 972878684514615352) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 132507057856721) (lf 3391869)) (node (node (lf 10847144912192706764806) (lf 882808887433527356) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470512453668972421138) (lf 882808885621522468) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 141303956283577) (lf 131952670539816))) (node (node (node (lf 92918464454791) (lf 136354475212896) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485289) (lf 846751500763168776) (lf 3154485289) (lf 3154485289)) (node (lf 1892581) (lf 7674692312553558081592) (lf 1892581) (lf 1892581)) (lf 17249050873)) (node (node (lf 114909770817673) (lf 122606956216362) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001394393259) (lf 8560172032700990390284) (lf 138001394393259) (lf 138001394393259)) (lf 16846250155) (lf 3162443)) (node (node (lf 103914386186389) (lf 122608163455014) (lf 103914386186389) (lf 103914386186389)) (node (lf 1941707) (lf 1098986071150985284) (lf 1941707) (lf 1941707)) (lf 16577880275) (lf 95667175669776)) (node (node (lf 57727112224777) (lf 1004417079266902084) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106587207) (lf 1062958370958917668) (lf 48934106587207) (lf 48934106587207)) (lf 8389615723) (lf 131952938975276))) (node (node (node (lf 11476885643) (lf 122605479723016) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 8707709954294892953608) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852564517) (lf 9002947957855609290808) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 14161436819) (lf 122609640570962) (lf 14161436819) (lf 14161436819)) (node (lf 103916399599773) (lf 107762072191012) (lf 103916399599773) (lf 103916399599773)) (lf 132507057823917) (lf 3391835)) (node (node (lf 778267) (lf 860288695306485802) (lf 778267) (lf 778267)) (node (lf 100949364644900102929432590) (lf 1099005862360285288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136355885498596) (lf 8855364976076177129488)) (node (node (lf 102816082665643) (lf 1062958370959122502) (lf 102816082665643) (lf 102816082665643)) (node (lf 8120901719) (lf 846770192460890150) (lf 8120901719) (lf 8120901719)) (lf 14020102025499227619388) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 1835104) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 1098992671106433104) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794205) (lf 7453331375972059414570) (lf 1794205) (lf 1794205)) (lf 1056887)) (node (node (lf 11610988677) (lf 122605479755788) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 936825693676011532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13282196226605860044900) (lf 7969930296323065118788) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559)) (node (node (lf 1261038684136980488) (lf 107758515421220) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 1468220762757849094) (lf 891810592686915634) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16040714415) (lf 3342701)) (node (node (lf 270353) (lf 1004410481391730744) (lf 270353) (lf 270353)) (node (lf 132506252353743) (lf 936846584397053988) (lf 132506252353743) (lf 132506252353743)) (lf 113643749955258445950943320) (lf 94569274638376))) (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (node (lf 103365704237196) (lf 1099008066416705644) (lf 103365704237196) (lf 103365704237196)) (node (lf 12986944728738332016672) (lf 9002839868166017318962) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 2023647)) (node (node (lf 1187857) (lf 972854491702034444) (lf 1187857) (lf 1187857)) (node (lf 991289) (lf 7305739392490930634764) (lf 991289) (lf 991289)) (node (lf 1925227) (lf 9002983999846767853648) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 14698111123) (lf 129755190755364) (lf 14698111123) (lf 14698111123)) (node (lf 15772278987) (lf 882808890990297148) (lf 15772278987) (lf 15772278987)) (lf 1153054011731837160) (lf 3539325)) (node (node (lf 22542605918217) (lf 1004421476776607804) (lf 22542605918217) (lf 22542605918217)) (node (lf 133055538446547) (lf 972880879511109668) (lf 133055538446547) (lf 133055538446547)) (lf 141303956185305) (lf 117659019165736))) (node (node (node (lf 756683911430455428) (lf 8265123242996786741326) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686697) (lf 1062924286098178056) (lf 7583686697) (lf 7583686697)) (node (lf 1990887) (lf 7305793459875714990136) (lf 1990887) (lf 1990887)) (lf 17249018081)) (node (node (lf 936836693155233932) (lf 105015978131516) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150620029082) (lf 8560226075896518934540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68727060930605) (lf 3359055)) (node (node (lf 103914654638229) (lf 111063492804646) (lf 103914654638229) (lf 103914654638229)) (node (lf 15906513093) (lf 1098989369685868618) (lf 15906513093) (lf 15906513093)) (lf 16309182643) (lf 1179664)) (node (node (lf 57728185999369) (lf 1044942872669577284) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804250415303) (lf 972891874627551268) (lf 135804250415303) (lf 135804250415303)) (lf 16980599027) (lf 123156845821996))) (node (node (node (lf 24740957921293) (lf 1004400582565707784) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053122240658) (lf 7969930263337716285448) (lf 133053122240658) (lf 133053122240658)) (node (lf 15638241477) (lf 9003074058645175894072) (lf 15638241477) (lf 15638241477)) (lf 3326221)) (node (node (lf 10470203538) (lf 127558315311208) (lf 10470203538) (lf 10470203538)) (node (lf 103916332482716) (lf 118757188632612) (lf 103916332482716) (lf 103916332482716)) (lf 16980484325) (lf 3440993)) (node (node (lf 1319063) (lf 1062942977796333610) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 107756703236132) (lf 113813078204559) (lf 113813078204559)) (lf 8121147479) (lf 8855419019271705673744)) (node (node (lf 129205167038635) (lf 945866978798223434) (lf 129205167038635) (lf 129205167038635)) (node (lf 8120967257) (lf 936849882931986470) (lf 8120967257) (lf 8120967257)) (lf 16980599029) (lf 102266795671606)))) (node (node (node (node (lf 2483101701) (lf 136353267253326) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 1044950569250971730) (lf 7315234853) (lf 7315234853)) (node (lf 138553499271324) (lf 7453367404769078444074) (lf 138553499271324) (lf 138553499271324)) (lf 1007711)) (node (node (lf 3154255887) (lf 105012756004876) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974287311026) (lf 828739301008523276) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 136905372803303) (lf 8707836088069808390212) (lf 136905372803303) (lf 136905372803303)) (lf 3162411)) (node (node (lf 10330573028833030750216) (lf 111057050353700) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 127008023109831) (lf 1062947378527305778) (lf 127008023109831) (lf 127008023109831)) (lf 7584194665) (lf 3252619)) (node (node (lf 15100813469) (lf 1004418177973239864) (lf 15100813469) (lf 15100813469)) (node (lf 15101206673) (lf 882806686598234148) (lf 15101206673) (lf 15101206673)) (lf 113643749955258445145505848) (lf 6715398561528040243240))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (node (lf 129754989961356) (lf 8707493781512778776584) (lf 129754989961356) (lf 129754989961356)) (node (lf 15101272273) (lf 7674728338052042227762) (lf 15101272273) (lf 15101272273)) (lf 9445859000902036996286)) (node (node (lf 44531361882121) (lf 1062926485121916940) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858475176) (lf 7231970430594467725324) (lf 136351858475176) (lf 136351858475176)) (lf 7181262891) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 134148203995172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173398212746) (lf 972880883537870908) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1153054011597586640) (lf 3539327)) (node (node (lf 7046766631) (lf 1099000917242314812) (lf 7046766631) (lf 7046766631)) (node (lf 1089990970954113170) (lf 936856480001851428) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9445854497302812360920) (lf 138549740404776))) (node (node (node (lf 1138699) (lf 9150593984532266614870) (lf 1138699) (lf 1138699)) (node (lf 7583670289) (lf 1044909887320277000) (lf 7583670289) (lf 7583670289)) (node (lf 7315726437) (lf 8707746009480191049784) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 10134659219) (lf 122608701046852) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 8707836057283482812428) (lf 4094124061) (lf 4094124061)) (lf 13429788191944845590572) (lf 3211601)) (node (node (lf 10537312397) (lf 122610042732582) (lf 10537312397) (lf 10537312397)) (node (lf 15906513037) (lf 1098992668220751952) (lf 15906513037) (lf 15906513037)) (lf 8389599349) (lf 123154966773776)) (node (node (lf 15570641032) (lf 1062972120760156228) (lf 15570641032) (lf 15570641032)) (node (lf 8191327264458147414166) (lf 972892974139195428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846315707) (lf 9298239971626505338924))) (node (node (node (lf 9887652997286160605194) (lf 1004413776705437704) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825623077) (lf 846758103201841164) (lf 3825623077) (lf 3825623077)) (node (lf 1099008067021611204) (lf 8707755018878469062716) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3391773)) (node (node (lf 1237015) (lf 134150351650911) (lf 1237015) (lf 1237015)) (node (lf 138551150084252) (lf 101165002326054) (lf 138551150084252) (lf 138551150084252)) (lf 1957999) (lf 3539297)) (node (node (lf 1269911) (lf 1004406082942500914) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125297806) (lf 127550328455204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130791) (lf 8855193845887406506012)) (node (node (lf 129205167022219) (lf 1044946171204460618) (lf 129205167022219) (lf 129205167022219)) (node (lf 16644776150) (lf 1098981670956531750) (lf 16644776150) (lf 16644776150)) (lf 141304224719085) (lf 136351656640566))))) (node (node (node (node (node (lf 90119) (lf 1523770) (lf 90119) (lf 90119)) (node (lf 1053944579064422538) (lf 945870277333106768) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16846119123) (lf 1044953867785797670) (lf 16846119123) (lf 16846119123)) (lf 17249050813)) (node (node (lf 11610988683) (lf 1004421473286946824) (lf 11610988683) (lf 11610988683)) (node (lf 4094107685) (lf 1062930885316018188) (lf 4094107685) (lf 4094107685)) (node (lf 16040927463) (lf 9002947960054632546364) (lf 16040927463) (lf 16040927463)) (lf 3440927)) (node (node (lf 12282159251) (lf 105015306240036) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 801734202092830762) (lf 1564855) (lf 1564855)) (lf 16175194343) (lf 3228009)) (node (node (lf 1564815) (lf 972882534818578482) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 882798990016725028) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 1062968266563772504) (lf 59927477723173) (lf 59927477723173)) (node (lf 778319) (lf 7969930282029413957674) (lf 778319) (lf 778319)) (lf 2105583)) (node (node (lf 11745239183) (lf 882810539720867852) (lf 11745239183) (lf 11745239183)) (node (lf 3825655849) (lf 7453250294686092181516) (lf 3825655849) (lf 3825655849)) (node (lf 136904835899561) (lf 9002947965552190685254) (lf 136904835899561) (lf 136904835899561)) (lf 3326257)) (node (node (lf 6107144219) (lf 115455096930340) (lf 6107144219) (lf 6107144219)) (node (lf 126458200121478) (lf 909828289731313720) (lf 126458200121478) (lf 126458200121478)) (lf 132507192107217) (lf 3187075)) (node (node (lf 10846928735012546469894) (lf 1098983324787834936) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6107619411) (lf 1044936275599491108) (lf 6107619411) (lf 6107619411)) (lf 136905775456441) (lf 1376296))) (node (node (node (lf 891795199122014343) (lf 136354072559706) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 130854635823274) (lf 1098959682066612232) (lf 130854635823274) (lf 130854635823274)) (node (lf 876645) (lf 9002983983354093436978) (lf 876645) (lf 876645)) (lf 8658034801)) (node (node (lf 88520417976457) (lf 14966489124) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648923) (lf 8707709956493916209164) (lf 103916399648923) (lf 103916399648923)) (lf 16040943819) (lf 3227975)) (node (node (lf 10478020867438799962124) (lf 105015708942374) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663173) (lf 945863683820109892) (lf 1663173) (lf 1663173)) (lf 16846332147) (lf 8855193839290336739344)) (node (node (lf 7046766629) (lf 1004413780731969604) (lf 7046766629) (lf 7046766629)) (node (lf 186924762071122) (lf 1098986069003108388) (lf 186924762071122) (lf 186924762071122)) (lf 9445854496202495295672) (lf 100067101294636))) (node (node (node (lf 11476770955) (lf 860264503768612872) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 7969822176946659196936) (lf 3959873587) (lf 3959873587)) (node (lf 7315693637) (lf 9002920936257845018680) (lf 7315693637) (lf 7315693637)) (lf 3178761)) (node (node (lf 14161207443) (lf 114359142178896) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 97866467393572) (lf 8389107757) (lf 8389107757)) (lf 15906726061) (lf 3391829)) (node (node (lf 270359) (lf 134153237332006) (lf 270359) (lf 270359)) (node (lf 1062963874826322060) (lf 1062968269248233560) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1135043461982863588) (lf 123154966773776)) (node (node (lf 10994736881380318609451) (lf 945864779774967878) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 729175) (lf 1062977062656868388) (lf 729175) (lf 729175)) (lf 2072701) (lf 117659421818926)))) (node (node (node (node (lf 1204357) (lf 1687630) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 1044949469739343952) (lf 3020251149) (lf 3020251149)) (node (lf 1843419) (lf 8707691958588081111082) (lf 1843419) (lf 1843419)) (lf 16980484285)) (node (node (lf 10537279629) (lf 1099000913752653832) (lf 10537279629) (lf 10537279629)) (node (lf 1387172460931514418) (lf 828739301008506892) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 16577781959) (lf 7674737355146901635140) (lf 16577781959) (lf 16577781959)) (lf 3309861)) (node (node (lf 14429905047) (lf 105015977410596) (lf 14429905047) (lf 14429905047)) (node (lf 15302434948) (lf 828760197903614002) (lf 15302434948) (lf 15302434948)) (lf 16040943791) (lf 3195245)) (node (node (lf 270365) (lf 1004406083345154104) (lf 270365) (lf 270365)) (node (lf 15101206735) (lf 1062942977795899428) (lf 15101206735) (lf 15101206735)) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884139) (lf 1099005860212703327) (lf 130304812884139) (lf 130304812884139)) (node (lf 1827023) (lf 7231952437086679138354) (lf 1827023) (lf 1827023)) (lf 2056431)) (node (node (lf 11745222791) (lf 936825694683004940) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 9002812825677532119052) (lf 8120639543) (lf 8120639543)) (node (lf 1117020816129425576) (lf 8707800062571324244042) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359035)) (node (node (lf 12550643867) (lf 122610042732580) (lf 12550643867) (lf 12550643867)) (node (lf 1486246156383641610) (lf 1044936278552674360) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 141303419347153) (lf 3416479)) (node (node (lf 1384489) (lf 936852082962071612) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 891816085010481188) (lf 133605361377491) (lf 133605361377491)) (lf 136905641238745) (lf 136350717116456))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154485265) (lf 936823494652755976) (lf 3154485265) (lf 3154485265)) (node (lf 1925349) (lf 7969840217733447778360) (lf 1925349) (lf 1925349)) (lf 17249050865)) (node (node (lf 720655664502898824) (lf 105015307042866) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 8707754992490189996044) (lf 102816351084699) (lf 102816351084699)) (lf 15772246187) (lf 3195211)) (node (node (lf 10537361557) (lf 107758515421222) (lf 10537361557) (lf 10537361557)) (node (lf 1663117) (lf 972886381096009798) (lf 1663117) (lf 1663117)) (lf 16577880243) (lf 95667175669776)) (node (node (lf 3825541129) (lf 1004418178778546244) (lf 3825541129) (lf 3825541129)) (node (lf 103367511432038939215151126) (lf 936859778536783908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615707) (lf 136350985551916))) (node (node (node (lf 13624500363) (lf 74773166325768) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 9002857859474782650376) (lf 133603213598867) (lf 133603213598867)) (node (lf 6778560549) (lf 8560262128882793775160) (lf 6778560549) (lf 6778560549)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 118760074805336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 108861583835172) (lf 139100906021037) (lf 139100906021037)) (lf 16980517101) (lf 3318163)) (node (node (lf 778263) (lf 1004403883382341674) (lf 778263) (lf 778263)) (node (lf 114912858300615) (lf 1099008061383540844) (lf 114912858300615) (lf 114912858300615)) (lf 138554908754148) (lf 9298086833846011674640)) (node (node (lf 96218878664843) (lf 1099000917913403462) (lf 96218878664843) (lf 96218878664843)) (node (lf 8120967257) (lf 909820588183601190) (lf 8120967257) (lf 8120967257)) (lf 14020088513050675347516) (lf 138550143057966)))) (node (node (node (node (lf 80273610948740) (lf 1966192) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403964941) (lf 1098992666073096272) (lf 59926403964941) (lf 59926403964941)) (node (lf 2072801) (lf 7674692304856976687146) (lf 2072801) (lf 2072801)) (lf 1056863)) (node (node (lf 11611119757) (lf 105012755988492) (lf 11611119757) (lf 11611119757)) (node (lf 101717107957911) (lf 972854491231846412) (lf 101717107957911) (lf 101717107957911)) (node (lf 108807751488355205487820840) (lf 8560226106682844512324) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227943)) (node (node (lf 1261056276323024904) (lf 122608700391460) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1468229558850871302) (lf 936846588960702514) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 8855513644349823500462) (lf 3441009)) (node (node (lf 794657) (lf 909832140437930040) (lf 794657) (lf 794657)) (node (lf 123709085573265) (lf 972875381952888868) (lf 123709085573265) (lf 123709085573265)) (lf 113643749955258445950943288) (lf 94569274638376))) (node (node (node (lf 2617319431) (lf 131955220676686) (lf 2617319431) (lf 2617319431)) (node (lf 129754989961386) (lf 666609719791681544) (lf 129754989961386) (lf 129754989961386)) (node (lf 12987084341976450662432) (lf 7674692309255023198258) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2023615)) (node (node (lf 1140973581) (lf 1004421473555382284) (lf 1140973581) (lf 1140973581)) (node (lf 136901614297257) (lf 7969822179145682452492) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315742795) (lf 8707908152260916215888) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 12550627467) (lf 129749620613156) (lf 12550627467) (lf 12550627467)) (node (lf 13893197963) (lf 891816090245054524) (lf 13893197963) (lf 13893197963)) (lf 1085498367919587536) (lf 3359103)) (node (node (lf 57727112241189) (lf 1044957721713770556) (lf 57727112241189) (lf 57727112241189)) (node (lf 119861130453138) (lf 1044938474622779428) (lf 119861130453138) (lf 119861130453138)) (lf 141303956185273) (lf 123156577386536))) (node (node (node (lf 92368171745412) (lf 9298167932724164952142) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583686673) (lf 828737101985267720) (lf 7583686673) (lf 7583686673)) (node (lf 1990891) (lf 7453367412465659838520) (lf 1990891) (lf 1990891)) (lf 17248952545)) (node (node (lf 936836693155233928) (lf 122608164175932) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150619963546) (lf 8707800028486463782924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 110016824881924623630630956) (lf 3457359)) (node (node (lf 10805813397) (lf 122609103093798) (lf 10805813397) (lf 10805813397)) (node (lf 14027366541) (lf 972891878654148688) (lf 14027366541) (lf 14027366541)) (lf 9224480056519836713138) (lf 113259361976336)) (node (node (lf 128105521160329) (lf 1044957722250641476) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441649815) (lf 1044949469739221028) (lf 119311441649815) (lf 119311441649815)) (lf 16980599019) (lf 131952938975276))) (node (node (node (lf 80999653353768227677749252) (lf 882810539452432392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133053390676114) (lf 8707836055084459556872) (lf 133053390676114) (lf 133053390676114)) (node (lf 16443613413) (lf 7674728343549600366652) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 10000416900) (lf 129752305074271) (lf 10000416900) (lf 10000416900)) (node (lf 138551150198956) (lf 127553281785892) (lf 138551150198956) (lf 138551150198956)) (lf 15906676909) (lf 3473761)) (node (node (lf 1319055) (lf 1098971775352168490) (lf 1319055) (lf 1319055)) (node (lf 131405532684431) (lf 111055640772644) (lf 131405532684431) (lf 131405532684431)) (lf 8121147447) (lf 9298167898639304491024)) (node (node (lf 129204227498123) (lf 1004418179181199434) (lf 129204227498123) (lf 129204227498123)) (node (lf 136904298930391) (lf 972878680487821350) (lf 136904298930391) (lf 136904298930391)) (lf 139105067245757) (lf 1490998)))) (node (node (node (node (lf 4630585349) (lf 131955757547606) (lf 4630585349) (lf 4630585349)) (node (lf 4094009357) (lf 1044957723190165586) (lf 4094009357) (lf 4094009357)) (node (lf 1826911) (lf 7674728333653995716650) (lf 1826911) (lf 1826911)) (lf 974943)) (node (node (lf 5301739535) (lf 122604942049292) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 846753699786440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506789404841) (lf 9002983993249698086980) (lf 132506789404841) (lf 132506789404841)) (lf 3195179)) (node (node (lf 1261056277933719560) (lf 122609103093796) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 118211393151111) (lf 1098976175546335282) (lf 118211393151111) (lf 118211393151111)) (lf 7584194641) (lf 3375481)) (node (node (lf 15100813457) (lf 972882535221231672) (lf 15100813457) (lf 15100813457)) (node (lf 16174948497) (lf 891813885987192868) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072) (lf 6862972514117985091624))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 81372987555848) (lf 1433647) (lf 1433647)) (node (lf 15101272225) (lf 9002893911361545863218) (lf 15101272225) (lf 15101272225)) (lf 2105473)) (node (node (lf 5435957261) (lf 1098955282677751820) (lf 5435957261) (lf 5435957261)) (node (lf 16644513960) (lf 7305757406889440149516) (lf 16644513960) (lf 16644513960)) (lf 16040960235) (lf 3293509)) (node (node (lf 1286173) (lf 134155384815652) (lf 1286173) (lf 1286173)) (node (lf 14027415749) (lf 1044938477575929916) (lf 14027415749) (lf 14027415749)) (lf 1990771) (lf 85771570872336)) (node (node (lf 31338833174537) (lf 891820491177246788) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973368901) (lf 945863679390810148) (lf 5973368901) (lf 5973368901)) (lf 9445854497302812360888) (lf 6715398563727063498796))) (node (node (node (lf 2885787659) (lf 9298167937122211463254) (lf 2885787659) (lf 2885787659)) (node (lf 7583637521) (lf 6936741458422261956616) (lf 7583637521) (lf 7583637521)) (node (lf 7852597349) (lf 9002893914660080746552) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 10403094675) (lf 108861584040006) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 9002983962463372509196) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314358828) (lf 3244369)) (node (node (lf 12684861589) (lf 127556167467046) (lf 12684861589) (lf 12684861589)) (node (lf 1941701) (lf 972892978165776466) (lf 1941701) (lf 1941701)) (lf 991349) (lf 131951059927056)) (node (node (lf 127555698237576) (lf 1098986074036666436) (lf 127555698237576) (lf 127555698237576)) (node (lf 9076798002144061571222) (lf 1098993765584617508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250203) (lf 100067235512366))) (node (node (node (lf 9887652997285959254020) (lf 936823495659749384) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852204083) (lf 882786900220870668) (lf 7852204083) (lf 7852204083)) (node (lf 1892455) (lf 8707773033276978577468) (lf 1892455) (lf 1892455)) (lf 3440925)) (node (node (lf 450583) (lf 134155385077876) (lf 450583) (lf 450583)) (node (lf 516155) (lf 103364025614374) (lf 516155) (lf 516155)) (lf 7584210991) (lf 3162467)) (node (node (lf 1269903) (lf 882810542271004722) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125265038) (lf 129749620146212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712130775) (lf 94568469331996)) (node (node (lf 837765199746654346) (lf 1062960569982378058) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 136354476007638) (lf 936856480001851430) (lf 136354476007638) (lf 136354476007638)) (lf 17249050869) (lf 138550679928886))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131953878499386) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1417261) (lf 1004418179583852624) (lf 1417261) (lf 1417261)) (node (lf 14698569883) (lf 6936804527508742930474) (lf 14698569883) (lf 14698569883)) (lf 16980549869)) (node (node (lf 95117487743109) (lf 1044909887320743944) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852236857) (lf 1098959682335047692) (lf 7852236857) (lf 7852236857)) (node (lf 16577798375) (lf 8707836083671761879100) (lf 16577798375) (lf 16577798375)) (lf 3178789)) (node (node (lf 14429642899) (lf 122607492284452) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 828755799857102890) (lf 1564847) (lf 1564847)) (lf 16175194319) (lf 3309929)) (node (node (lf 1826959) (lf 1004421476105519154) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 909820588183601188) (lf 62128917192721) (lf 62128917192721)) (lf 16577781943) (lf 131951865233436))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1098997069152944216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843423) (lf 8707836073776157229098) (lf 1843423) (lf 1843423)) (lf 2105567)) (node (node (lf 13892722831) (lf 882782499154460684) (lf 13892722831) (lf 13892722831)) (node (lf 466999) (lf 7969759128750899150860) (lf 466999) (lf 466999)) (node (lf 136905372803241) (lf 8560262136579375169606) (lf 136905372803241) (lf 136905372803241)) (lf 3424565)) (node (node (lf 6107389979) (lf 122609640030244) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442438) (lf 936849887495585848) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192074449) (lf 3219847)) (node (node (lf 10847144912193109426215) (lf 1099000916973879352) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7718264915) (lf 1062950674377408548) (lf 7718264915) (lf 7718264915)) (lf 136905775325369) (lf 113260972589096))) (node (node (node (lf 1122313) (lf 138553095848026) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 74769341120520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876647) (lf 9003056040948131495986) (lf 876647) (lf 876647)) (lf 8658034785)) (node (node (lf 114908697043081) (lf 12819005478) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393267) (lf 7674728317161321299980) (lf 138001394393267) (lf 138001394393267)) (lf 16040943787) (lf 3293511)) (node (node (lf 1279055281468424204) (lf 122607894986790) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 15906463941) (lf 972885281584382020) (lf 15906463941) (lf 15906463941)) (lf 16443662547) (lf 94567664025616)) (node (node (lf 31338833158153) (lf 936856487451033668) (lf 31338833158153) (lf 31338833158153)) (node (lf 186924762071108) (lf 936857579513495588) (lf 186924762071108) (lf 186924762071108)) (lf 2056315) (lf 102266124582956))) (node (node (node (lf 13624254603) (lf 1004379691844468744) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 8707691939896383438856) (lf 102816619585683) (lf 102816619585683)) (node (lf 7315693605) (lf 7969930289725995352120) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 12013756563) (lf 122609506353232) (lf 12013756563) (lf 12013756563)) (node (lf 8389107741) (lf 101165002326052) (lf 8389107741) (lf 8389107741)) (lf 139104396091621) (lf 3424597)) (node (node (lf 778273) (lf 134148203995174) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 1098997066267263064) (lf 1695823) (lf 1695823)) (lf 1135043461982863588) (lf 131951059927056)) (node (node (lf 10994736874783114616842) (lf 1004418178912763974) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 66526963769431) (lf 1099005860212703268) (lf 66526963769431) (lf 66526963769431)) (lf 68727329366077) (lf 123156980039726)))) (node (node (node (node (lf 1138823) (lf 1753174) (lf 1138823) (lf 1138823)) (node (lf 7315234859) (lf 1062963868517261392) (lf 7315234859) (lf 7315234859)) (node (lf 15101288605) (lf 7231970447087142141994) (lf 15101288605) (lf 15101288605)) (lf 9445872513900345131196)) (node (node (lf 11611021453) (lf 105013293711372) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 846753699786424332) (lf 1499191) (lf 1499191)) (node (lf 1108016365787996358) (lf 7969885260326791331908) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3326245)) (node (node (lf 963870385950048390) (lf 122608163455012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 846774596413128754) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 3244397)) (node (node (lf 2214830097) (lf 882810542673657912) (lf 2214830097) (lf 2214830097)) (node (lf 16174948559) (lf 828760191729549348) (lf 16174948559) (lf 16174948559)) (lf 70926621122665) (lf 8265123215508996046876))) (node (node (node (lf 13221666949) (lf 117661569302606) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1099005867393450088) (lf 130303739125901) (lf 130303739125901)) (node (lf 1843297) (lf 7674674294856513683506) (lf 1843297) (lf 1843297)) (lf 2056383)) (node (node (lf 13892706439) (lf 945832893937762316) (lf 13892706439) (lf 13892706439)) (node (lf 466985) (lf 6936804511016068513804) (lf 466985) (lf 466985)) (node (lf 1117024664621465768) (lf 8560262142076933308496) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3440955)) (node (node (lf 14698127515) (lf 127550328922148) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188947978) (lf 1062950677062189112) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 141303419314385) (lf 3441021)) (node (node (lf 2751782949) (lf 1004418178241675324) (lf 2751782949) (lf 2751782949)) (node (lf 120410953375891) (lf 909830483788398628) (lf 120410953375891) (lf 120410953375891)) (lf 136905641238713) (lf 138549740404776))) (node (node (node (lf 756683911430455428) (lf 136355548954736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686701) (lf 972852292208590856) (lf 7583686701) (lf 7583686701)) (node (lf 1990885) (lf 8707709980683172020280) (lf 1990885) (lf 1990885)) (lf 17249050849)) (node (node (lf 7674566190327676371080) (lf 122607493087282) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001260109995) (lf 7674755338759085572108) (lf 138001260109995) (lf 138001260109995)) (lf 1941613) (lf 3244363)) (node (node (lf 103914386186381) (lf 122608700391462) (lf 103914386186381) (lf 103914386186381)) (node (lf 15906463885) (lf 1098987170662613062) (lf 15906463885) (lf 15906463885)) (lf 16846315731) (lf 100065222246416)) (node (node (lf 7046897705) (lf 972885278027612228) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748167) (lf 972888576092618788) (lf 119311441748167) (lf 119311441748167)) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 7453250302387237781643) (lf 122604673597448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266796662930) (lf 7674728314962298044424) (lf 102266796662930) (lf 102266796662930)) (node (lf 15906709733) (lf 8707836081472738623544) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 85771907383428) (lf 122610043224152) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 114359142055972) (lf 139100906021021) (lf 139100906021021)) (lf 139104396091565) (lf 3375457)) (node (node (lf 86441664369572614215221262) (lf 882810541734133802) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967751) (lf 101158828163108) (lf 131405666967751) (lf 131405666967751)) (lf 138555110105316) (lf 8855401004873196158992)) (node (node (lf 129204361732267) (lf 936859779543466058) (lf 129204361732267) (lf 129204361732267)) (node (lf 794713) (lf 1098976173398310950) (lf 794713) (lf 794713)) (lf 14020102025498824900668) (lf 123156980039726)))) (node (node (node (node (lf 1089541) (lf 2031736) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 1099000918584492112) (lf 4094009381) (lf 4094009381)) (node (lf 1843357) (lf 8560136020396645777450) (lf 1843357) (lf 1843357)) (lf 1007735)) (node (node (lf 6346382602072256233604) (lf 76972189581324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669491) (lf 1044912086343516172) (lf 135802102669491) (lf 135802102669491)) (node (lf 13282160193960349040680) (lf 8707800059272789360708) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309863)) (node (node (lf 1261056277933719574) (lf 108858027065380) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 1468229559387742214) (lf 972875385979732018) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1974385) (lf 3457393)) (node (node (lf 6509830161) (lf 936849883938816056) (lf 6509830161) (lf 6509830161)) (node (lf 132505178595473) (lf 1098976173398310948) (lf 132505178595473) (lf 132505178595473)) (lf 113643749955258445950812216) (lf 7600833269868454576168))) (node (node (node (lf 4764803079) (lf 136353267253326) (lf 4764803079) (lf 4764803079)) (node (lf 129753983303820) (lf 630578717038575624) (lf 129753983303820) (lf 129753983303820)) (node (lf 12987084341976450596896) (lf 7969840214434912895026) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1958111)) (node (node (lf 1140973577) (lf 1044912086343999500) (lf 1140973577) (lf 1140973577)) (node (lf 12416630952) (lf 8707691942095406694412) (lf 12416630952) (lf 12416630952)) (node (lf 7315742763) (lf 8707908156658962727000) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 14698111115) (lf 129757338239012) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 909830488754569276) (lf 129207314800843) (lf 129207314800843)) (lf 1153054011731837136) (lf 3383707)) (node (node (lf 3825541159) (lf 1062954528037240892) (lf 3825541159) (lf 3825541159)) (node (lf 133055269986450) (lf 1062952873400696868) (lf 133055269986450) (lf 133055269986450)) (lf 141303956054201) (lf 131952670539816))) (node (node (node (lf 92368641532038) (lf 9298239990318203011150) (lf 92368641532038) (lf 92368641532038)) (node (lf 3020234769) (lf 936823494652772360) (lf 3020234769) (lf 3020234769)) (node (lf 133056612319460) (lf 7674728341350577111096) (lf 133056612319460) (lf 133056612319460)) (lf 1157563659344281824)) (node (node (lf 936836693155217544) (lf 107764958527556) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227823600260169882) (lf 7969939272735994298380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13429734148749317144620) (lf 3490127)) (node (node (lf 103914654638221) (lf 122609505796134) (lf 103914654638221) (lf 103914654638221)) (node (lf 1941713) (lf 1044949472692207696) (lf 1941713) (lf 1941713)) (lf 2007157) (lf 117657408552976)) (node (node (lf 12349415560) (lf 1062957277017636932) (lf 12349415560) (lf 12349415560)) (node (lf 135804116164807) (lf 1062963868517138468) (lf 135804116164807) (lf 135804116164807)) (lf 16980598971) (lf 8855401020266358947884))) (node (node (node (lf 9887580933094851559428) (lf 882780300131205128) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 81373255991308) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15906676933) (lf 8707746011679214305340) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 85771907383428) (lf 129757338566764) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551150198940) (lf 129752305074212) (lf 138551150198940) (lf 138551150198940)) (lf 16980484269) (lf 3490145)) (node (node (lf 1564833) (lf 1099000916034355242) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125297862) (lf 114354578309156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986667575) (lf 9298239956233342550032)) (node (node (lf 102816082649227) (lf 972888576562495562) (lf 102816082649227) (lf 102816082649227)) (node (lf 15034163414) (lf 1044936275599491110) (lf 15034163414) (lf 15034163414)) (lf 16980599021) (lf 123157516910646)))) (node (node (node (node (lf 2483134469) (lf 136353804124246) (lf 2483134469) (lf 2483134469)) (node (lf 7315365933) (lf 1062964968028889170) (lf 7315365933) (lf 7315365933)) (node (lf 794719) (lf 7674755355251759988778) (lf 794719) (lf 794719)) (lf 115457138689183988937637950)) (node (node (lf 5301985295) (lf 1004400582834143244) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974287310998) (lf 1062926485121449996) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 136904835915945) (lf 8707908145663846449220) (lf 136904835915945) (lf 136904835915945)) (lf 3359023)) (node (node (lf 1269787) (lf 114355585286180) (lf 1269787) (lf 1269787)) (node (lf 126458200178887) (lf 846777894948012088) (lf 126458200178887) (lf 126458200178887)) (lf 7584161873) (lf 3424633)) (node (node (lf 123156108116112) (lf 1004421476508172344) (lf 123156108116112) (lf 123156108116112)) (node (lf 132506252353681) (lf 909828284765110308) (lf 132506252353681) (lf 132506252353681)) (lf 136905775554793) (lf 95668786282536))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 801722106659618824) (lf 3154468903) (lf 3154468903)) (node (lf 17248821409) (lf 9002902918560800620594) (lf 17248821409) (lf 17248821409)) (lf 8658067577)) (node (node (lf 5435957257) (lf 1099000914021089292) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 7453331359479384997900) (lf 1531963) (lf 1531963)) (lf 16846266603) (lf 3342661)) (node (node (lf 10478020867438799962124) (lf 105014769303590) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1712331) (lf 1062952876085444668) (lf 1712331) (lf 1712331)) (lf 7852679251) (lf 6420223621556246741008)) (node (node (lf 57727112241161) (lf 891820484734795844) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852466259) (lf 972885277557686308) (lf 7852466259) (lf 7852466259)) (lf 9445854497302812229816) (lf 6862972516317008347180))) (node (node (node (lf 5033271307) (lf 9298240000213807661152) (lf 5033271307) (lf 5033271307)) (node (lf 1369155862459154472) (lf 7453250292487068925960) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 7047258181) (lf 7969885253729721565240) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 12013707411) (lf 122608835264582) (lf 12013707411) (lf 12013707411)) (node (lf 33539064438813) (lf 8707908114877520871436) (lf 33539064438813) (lf 33539064438813)) (lf 139104396091627) (lf 3293521)) (node (node (lf 12684861581) (lf 127558314950694) (lf 12684861581) (lf 12684861581)) (node (lf 1613965) (lf 1044950572203835474) (lf 1613965) (lf 1613965)) (lf 1024117) (lf 136349106503696)) (node (node (lf 127555698237576) (lf 1098986069003329604) (lf 127555698237576) (lf 127555698237576)) (node (lf 9076798002144061472918) (lf 1044953867785797668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846250171) (lf 8855256906177794457646))) (node (node (node (lf 9887652997286160605188) (lf 1004417075240370184) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094058533) (lf 936830095749414924) (lf 4094058533) (lf 4094058533)) (node (lf 7047274567) (lf 7969930291925018607676) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 712727) (lf 12818104356) (lf 712727) (lf 712727)) (node (lf 516151) (lf 107762072191014) (lf 516151) (lf 516151)) (lf 7449960495) (lf 3309923)) (node (node (lf 1237135) (lf 882803389875388466) (lf 1237135) (lf 1237135)) (node (lf 1712209) (lf 134148203528228) (lf 1712209) (lf 1712209)) (lf 16712130743) (lf 95667980976156)) (node (node (lf 1053944579064430763) (lf 1062972121162809418) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16644833497) (lf 972886377069330470) (lf 16644833497) (lf 16644833497)) (lf 141304224719037) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p23444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb526aec3030bae0b526adc4cd00da080a6acc63f0ab617aa6abc1990116034a124c3070491355622f84989aa709146a8c5110a1a115a6a7c3eb07d2212a6a6c3030a8a152416b46bd8dda1af26a5c4750c12159a6a4c60b0561351e22884530bc535161f684349a8702940694d4188ca0c2a66bc46319ad34fe2e9864b0c750c9e216842b064d34a60ce8d289a7b16942da863a81af01840f340d181ae05d40684d3b814e033a650cd3b08d6119c6504d3b9786118c5e24d3981d60eea149c2ff052534de33086b89a6b00741854d33802a1fec135829c9a6310ac66180150252062234fc7370d3d34be378867b8e5a19ea2e9c5d50ba6115a694c0a501a93476262851486f710b4058837a8def1be437b4d198056339c00a4d178ba2049c1604d158606177c686c5030c75342621483030bc218ea638c55301d609ca32dc4490cb6136a626c48300720c5a618c1b30ccf068402486890cc31c9c333465f8a1214da0f4c1e918da11cc62c847108de31bc68a8ab5174631c414582831656313461885c581be34320f4c1e914ca2e8c0e58d0908b2171423b8c6f04360684345865f0cde1984630899d00be01e405d8cf68b8b07a45328ba303963474638844f18b2171414582831656313461880df04ea0b0c6058d05156a34360158d0b82b203ba2e2c1e914ca316468484591a3d17062e286230b81342600d8ba28cc319841a28c589a031c0c34546619a021af4330868d061207a45328d1d18e212442278ba308f6072c1a7828b05062ad45958c4d1862341406f82750586302a680c45906151a6e0e581a08cbb006405d807884471b0435b41e983d231bc23b8c59174634a432e84591a021af4330868d04462ad40328c0b038a08240d0422388b23474638865d08ee316468086bd0cc21a345d18d290026113c34d8c0b038a06841118283189a3444618469b8d7a19843468ba308ee316468b8d0483d307a45d142bf88960c8a0f4c4cf0cba3474248847b057e07a232dc70b0e4a1bf215fc4b51a1107a624884cf1a3a11ec32e8d0b18c2019c55a801f03d21a6c32d86871a3107a632e8c6100da302c25b8491099e347423d8d0b00b607a415f8d0c9a5b146c26b499d86be2ad232ecba31a3a31c432e899c9a57089c66cc519133f12d426b499d85062cac61880270d23037c00a465d8cba1a44626844d133a267c5d1801f156a3364605822b1a4e080a66cc65d17462fd40da8d2918de00fc62f847f006608fc6658cd89a5311dc5d1802318b11a4668e8c7105162e8a32ec65d0d222e8a693c03d007600240ab8d2585920622691c30b09b61c3e35d87038e361c3a0abc157018a025a348cbf5002234746388459089e06d40d0828b05063134618827505860824605465d974600cc01f8c5f0d0e196c3488bf508fe06d40d4865d047e302a32ec03f18be11fc5fa86870cb61a4401981b5035208f422682010cba13d4637465d97ea06d422c86890cba1c0c01f8c5f08fe348628d84969a3b116423c8ba318b2008c68e8d1f8d1a198435e830a9a3b2e8c23c8c590046116468d8ba308ea086c6374d1b838a068268cc47318da11640d08d17836a2fd268acba3044e133c6388459089e0c2423d8d1518622cac14580df04ea313415f82c31816017425b81e90d36196c385855f09b534562388ba3050631c2689c589021a0a72688c2c304e91b2e36587250d6d343e05c8a649a1b113c009847918e22e8c14182751861342623b8c6f1746342c2398c6d08b2112c02d835118ce146468484d7199a0cb2685c213044e302c0328ab49a13003c1b383690646317a683c00f00160142682c0210422340e23681a09a032cac009800b0616008455a8cff82b603c267ec5290a4618ea67dc5510bc209d267cc589021a0f7267bc35118cd33d62cf85a90c7533ce07f85730236166c678c6770df21c8a677c38f19db141c29b4a3b82ea05cc1248631053d03e6284824881e703e400680f2946f28dc10d8219147528de51b822114a50166032809680af016400480568883109c22044dd8b4616cc31d44d989ba111426c453b99ce03ba29ac5350c4a14ea675c4b509b533a622b85150a8a18ea673c0dd01b6062266cc20f19b1337624c8cdd0d210dee289837a848f0c1c1234ce58006334234cc42d06f5198e33186988d8f1bb43634ce38e4a1b2a360c65b0d8133860008cdf890206a266ec7250e01336e392869a8d871b0c3664cd9800612dc0f34cd78bce136a66ac00108fe0c52669c65d0e051b0e32e86c299a312d41964ccf89b6333636587250e15332e66581a88d271c9c3494243860e090a665c6930e4e1a72664c7250d21331e2408498998b038407b4cc3820e042c00a47fb8212041400a47ad8a6e11bc29c456f81be09ca2b4c04b009a0052158c56f089e15a2152c2b10ff60a943d642b185520ac43d04cc185660a9c3fd4aa9843608641048aa8997b2f841108a949857037c5d4c54904e52e465d48b91185530e665e8c3904f20a145c94c39986a09ec5d84b9197222ee413d8c3898a318a431081f105a92ea65d4828704f20a145cb4c338c52188409682d2972309f41448b90985730ac5d4cba905020a2c5c74ba9975209fc6194c2b973230ac1418c50997f147428f8c8a997b30bc5d0827f189532ee01580f6946b28d400c801b14ed28d651e801f1469) (q (ReplayFast.packedGroup 6 0x396630482f49caf11cc6bd4e558a8e35b2729c8ff1ca22504182827b056e2512728c303060a37fc4634737872e1cda701c17502fa380a727c2dd100939367268e4f10660e143b24e4f870e0e043b14e4d8ece20d41c188489c97114c1918e4987620f82723c651094e14ca2a6c5510a9939160ce839f0caa1102721c17b0815390631186310a6537e63218df89c7f028405180149abb0bb46ae473b8e7617ba71ec0e5002934660328d18906f20dc4274145832204940a2843481d30ab40744e3b8442086c54b4e398442086c5464e37956e08645d34cbd97ca086456f4adb997a086c10c8ada9c6b134c2f74e33821a0f826d7c1951b5d38c60ca811a9c5f15cc2cb40e981fa38a2072c0e901ca0622716c02900a938ae005800f00a938a6323819507e636ba713c4a30a693896181812d0311388e09682d49c4318842ed85df0f5a115a6eac2010a16375241bc381106d387e28980b106f935160558d449c3b054c6734e1b80ca358a6f0cde10615358e26182008ed30804034806501a519e63b48383106d196617884f7012a08ea258c12d1ac512be2a4856a85fb04940a1416f895e112c2584113815a092205bc025012d02d609182fd031e02dc09f80b5017205bc33a8112816f19f433c86750cb202dc0894e1988ea159a70bc035035537d62898df49c2b05fc1504e138996080a708c14302d2044a707c18d028536766ce81489c1b009c0284e0b820a0a62704c24303ee1fea703c73900a138161338c508dab1b5437a4e03812a0582700c2651a2d37ee0ca8dfa9bff037c1374dfd821a0f7a6fdc3ef1bf310d4355c73b0bd5187e14986ab0c3d1fc604e809b0fe137de62882489beb02c41244725804e1c940284df3815a01426f6c6230c4a37b2358c67f0d6137c633a816e9bdf117c1854deb848a090c3188dea9bdb09246f5c17f053d28ee0588a3a9bd30c2c6f3c0791bcb19cc35f4de386ae08ea6f0c4991bbf334c35c4ddd808e12440ee4d3b811a34ea6edc5df03e60b526e1c3031b85376639d84349baf05f406a4dd5899a1a626e9c4ef0a6d37260c883ef1b9235d26e8c0df01e904ae0f88267002904a6094812b0ad1373e094812b00293736047823a9b9710e46e4cd8b0239371e33987129b8b160431d4dc38bb60b4c2a6c54d0c75370624c8dbf99a61a226dec03f00a136ee26582049b73177c16a4db78a8615aa6dac643060136ce26181fe9b6311e418646fd853e05fc07c46b38d661bf26d7c4391b16046a6d6c243049214341014dab8d1e1afa6d4c3990cbd369e3fd829e9b4b027c1b545e18bc2102a043c4eb08ad020604380810029367e6cf83e09b4713c429a4d53873219540ce840d1aa536862ed813104da0b5a123c1eb048d367e63882d69b3b19f46cdc675022d354e6a984f1011e14dc29a80d101a6140c25180a11af61cce19d83648ba317443994d9984ce0a626cbc205046d36560528d569aa7141c0538cef01a60d3c34c4d45866a01ba699c63107bd349e0528246828b34bc0a24c31814a30c2686c471095933ce20683b2986314241234a3b8a26091a39dc6ff0de11ce601d803d03111cde283837c8e6b190c21a472d8a120912395c6ad05811c9e075855304e900260048725802203da390c3051a651c6e0078d268e330c1c6a946f9803630c2376c3eb19e51b5e5808b4a8d6b191c6a24401884210022eac5d51a19035e25d80d6886f05dc51d4157804a055a180c41f086d090618082408d571ad4355467f8df219fa359c6f90dad19de37c86768d4b1acc352468f8d661a3a339c6b30ce519a635986688dbf1bb436f46718dda19c238bc7190e2d1b5638c86d48dcf1c8437346a78e421a9a37fc72d0e551bae39686ea8dcb1cb437246858e6e1a1232cc7370cb11b4e39b86d28d5b1cdc35646a98e6e1aa236ec71b0db91b3e38d86ce8d471c6c351466f8e3619ba36dc7270db51a8639386a088931c9422440078e4a001a371c7250dc5187e39d861e8dfb1ce430f46858e6a187a224c6fd08911a0e37f844882df1a140b746598d0605ba003c659000d0b0617e82c0879b108c1e6436b884a0daa21ac41f086910c620f84308867107c2194d638606358a69cc5531a710afe01f82be9a2f0bf468b40f9860e03e26c9c47306190916183824486f310b41bc4377885a0dda1bec42d06f90a6e182829a853f0c1414f42a1860a0a8216bc30305ad0b4618182d087c310ac1f043df88560f7a1eec42b07b90a661828298853b0c1414e43d988560f621edc42b07b5102e214840a99f310ac67c4d13860a344a6c8c4710acd363e0468d429b1b045c6c5c6f30ceb1c8433a4d8988a6159a6c3c5090a653616096816095ff2bfc5814d8389be139c22b4c51815a02a400a4b5d826a31425a2c25704b21d72580cb01077e0f0c5a24b0196ba0f045a342ab8fea0aac3d24aff96020f0457f4d81860e029407c4d7f814206226bec46f09591bee6ba868183221bec0a185d18d6a1a02200c1270ba20e942004439883e10e26bdc029061935e6282850308ad35de379871f8e421c7a6bac41f032210d26b8c5531ae135ce32684ef0c1d35c607583b69adf133422b42d386060b4a6b6c0e1077135ae215842707f135a6214842b0765359e12a87ea9acb03841db4d638bae0b4a686c64d1a19358601380549abf122419142d58606) (ReplayFast.packedGroup 6 0x136c09e85e508351a6e4798cc713ea1a6c43d80270ed636c44e2476b877a1ace76889f88d371a24669868d0d7a288c22d81cb1d4e27c41a88d351389163e2408035037e06a227fc773074a1dba27ec05f08b633646e3865c8973116c213842b10f6220c43f805f096a146466c870b0e22338c3388cd1065e3abc1c183a510b1124e230869a88bb11840d043a982ba109c2148ed6864f130c1014317884e10a4303841b027a01f402f891c8203152467f40779bca0c2a003c8e3000e01dc473836911ce01c44798637030e189c0bc842d0ed501de03b88db004223cc22f830b0d761c0c1ab88f7096a3a7a03bc35100ed033e385870d0d82334c18b83e7092501de47986370c4e10b4473836906ba23dc29885191069001e47188f311be033c03b88db000e0d7447b400791923b7c4358035037e006419388eb00be28bc22d84b5000e1c04753835111cd001e00383a9089101de47180cf11be017c4798a2f08be008418586bd00ee23dc25a86830a7a35a41d388ea80ef008422f830b0d7e19cc213842908ba106c09e835700ee0404473445d88be008418586b919a628bc46484fd0932163430388fd0b2235ac477410181761172067c8df019e236c479810108bb3b7c43541018042117c464805f145e218420e81bf006a117418588fd0d6e1ae47628cc919c6001c66988eb03560cbc08080d90932125c6aa84b90c8a13fa067cedf10d601c44798637030e189c0bc842906a20d7447380cf11ee14c405d85190ee513f60da88c488bb117401a81bf0032017c18586b70d7e1ae46648ce30cd2334c0d581a9065e0cac0248499092e15d404f84fd097202ec2c786b306d528be24088c8944712044aa4a1d9be204524eac481129d26d623b830c9343130c27c498981be09d2498cc2b131123ce51788f313aa11e476e48f3945e109c21488f3126226d43058ebe926324c45178ec5143a0ef4511842708560fe42d8828513410ed601c848306290c9e2158429076a35a40088453064d28be4798a2f01e605747674ee582ba03ca771cd8d08693b862d88d6a9dbf10ac2168ebc9dbb39744794edb885210b476cc06d099a0cea76bc60b08353b562a482749da720dc4254ed1884e10ac1fb4ecf936a0a2c4984ecd85860bca765c2a105713b2601780f49d8f13b429948b9873a14e2458c8b9116a22c44494ec3847e06a2458c3bd1162331e21584291d8522e666388b89d8b151c6b44ec381c20ed2663ccc7038a2262760c60d1d7f057420d4cc79d7e117c18586b919a6331c213842b0b1a0ff275fc02311313af601f8320998f117c663889c9d77190c2f746b5883e156435a8eb99aee165a75bc6510b853ad66ef84969a4307446904a3f807206a230fc0bd00f113fe0d481ab09fe15d430f4a3d947e0a0c51e4eb39b7e0682757c05f00f13aae1ff8e650ca218ea097c12f081539961ff857d07ed334602f8cd09c67120470b4ccf8b1238ca196c05f096a333c1964e59835e0682482c6930d1123e6181815d1209234e2018d6c919b0c0c72c488f91a62254474888f119a0a0c73288f89ce308ac4a24e658606057c482c60b05ed234e48288d299ff181c49cc4750ad9241644a88e91209248e474827f12f9241613f88cc918311d47324895918223a444a8eab124624244828911121a0a0449c8e71125200ac1de8cfe924723a44888eab12122254757892302be2304758c0e119753abe1de83c1125239c449c4eab912a3ac475783031d553ac675889049d5f24147578eb184f22432757c9050c1609f449c4cff9246038467f4ead8cc61afa755c15f05ed3a3666481a8933311bc746496187822662474c303060a37fc755896106060c1447483c1118e23e2755c303060a37fc46b4ea9844e0682680cd0109ad3a9e28c84969d4b2294108896e9d47147c24b494992920682672c1c30341335605c80788d870da467286c319a92196432801d00322292432c87500422192750c24d0fd13a7e28d822109ad3a7623f84969d3719ac671832c8ed714e4069851f017a1daa74cc6c306593a5e12a87e29d2b0c0c1838e8e9d2716b42544e9180ba017c4b78e7713813a3e11d82330986081268fcd1f03413a3629584a89aab074c35c8cd3055a3552745c2ad0f893a2607f8e2f1d0f33c408b4e8588aa159a03ac05d00e93a0e10d81a09d030a0c4be4e7f8d12334c7304e7d86060c144ee88c712f939ee02e80789cf3334c24b4e7786060c1c73ac4cd00da0812188c47f062139be28c84d69cc70f3c729c03f0649394602f807c9b2710ec1fb49658a8e15924b0c303060a03ac2a9827692bb00bc6c944d58e0613524a4c95300f1251618183071cc5250618183071b6523fe1ce80d282b3056447f493f88b634b2463c54904e1226e0ad80f282b3394c0d68e51128209ec13f8283118e25144a4896512c239bc2d7895d08c203cc0ac889b003e068449f89538cde1a2a49fc303060e04f40ac889b00fa016c02e805f127e254c26682049cdf39444a0827b1cde25124b0ce5112820a0c4b2827f1292231c181820705e60bd40ac860912c139ce0178db09ce30c142d882b89cdf0c1415c4e6d88e215aa735c0271cbd39a60ad8cba9ccf181c1584e658a8e181c2b64e6380ca07f2730c47f1aa935961e78d649cbf038407a496192c2089c44d4e5d805e0c3272dc4791af5))) (q (ReplayFast.packedGroup 6 0xc8a3ccc48119c11dee2f3877b0f32087c66cc51f0f951e6628f844d08b21e643ca820f170601945b88201090206ec11e8cd91756338624b87010e0e332435e8ce1061533661af87948f33147c3cc87db83762dc23bdc51f176e1f6c3ca8b7d037628e4171877a8fb71e640dd8b7c8bcf33643ed85e696eb0b9441545e78bce32f45ba4bd180422dfe75a830a96eb0d640d6849108b22a6419f835117a22f0c02f802116fa076c24082bf179600e418586b70d7e1ae4664867319a6337c60a807896e70e4428a436f86de240a501c481092d179e2f387db86b21e563ca821f043a2a623caca8f04422eda15fc36f057d1c463d782e90ef1179e316862506b233ac3ca81bb15122df42f385e50c1e11e419f8b7316ea008425a8a028bcf146c22c87db0bce2dfc23c833f16e62dd425a893f0e221af44fc4cff83320332675cbb716e2146c0dd879899b32ec466c821f17ad33665eb8cbd8a361f2a60ac255092d2d3e5eb821f17612c4e0dd8b76947302343d5874104b61e4a517c45f1bc1288e1f58e88942335441244a0b832a372a503c62d1c41280e2328d2293ff119c69549f980420c2a35ac63f0d6927d622d8d2093e338ec65e49e78c8238d24edc6431bf52466242891890b70fc442d49d5803e3aa24e6c46519d5272e22d8cd889fb11b427e49c582120a7a3b9c3910ee5124e00d849292c706fc719495f8b0239224adc1911b6925661178e1a8e6f029c39b41d383a6257a4abc17102fa034a4aac2170412305238dc065045600ec38d89519b5a07f24a7c33501560de24a5c02701e9251e2c48dfc92871214243863a8d6b0fb435a42938aea0a4a36ac3010daa0daa49bc6310c5a15546bc49218022041c725491d898a0cea48cc4bd08de115a481c48b064523de0208188915322a4458c0bf017a28e2454ca7301722b4244ec19901460622449c25b0f9121fe5ad8283162921ee5898283169d21be58c828316d5218621680a703111be61f386f890b70fbc1f2885a851b099414648598a16115a41ac62d0d3120be03282028fb3192c2dd46fb82460b6c32386fa8faf06741cf80d28ee7066469d476f873a14da3b5c19102851be63238e2e8d8715242b341458c8e05120e9c49103a6256c0038215113a240401586c312d20a0c14589431296037c68546c3830618cc77086c3128d074e0e984910df2253c215842d000e085444e8cc7069225644aa83cb105e0da41aa89568df3124410a83bd198e2562359c6c70d19074e480846109220854663895903a625a41df8ed112b5074e2488215198e2564003889d00561acc438847d1b62253c1de853112b6258c770894706b2074c4ab46b39dbe254223ec47f090211f435946c384f60a7c61589428d672544215842d063d1a6e06f8e688c3f019410045918b2209ec142897a8b23263413f89788a63085423a80070a620d8c72e88a88a63001c1b188b0842b001c4798893145e2314230821511ee0d8446d802306161ae4669835b11ce13fe23081c51d4513f6011830a842b2314003889311e608541af88da842b1184011830b0d7e1a3c0e28e8283a7074c69a8ddf1d4d01de04a80f2800f001c76d8077042a0d1c27f84fd120513fe010891489fb0d04490834711e624546f786bf0ce602f41068e7a842b13f403b800711e63b6c48184b7042a116c1a2891500420c2c35d8703067e39bc49044fd80ee24da26dc01301ed125601a86f8830f1afc3398e7a82f313b417d4077803e23cc2308007085210b410c832f0d1a19c435e807709820d041a3833b0616016c30f89ca80ef23cc197868b0e06086423080071db601dc46588f7096e34b203bc6370c4e14cc4798cc7068a0cbc34686bd003e118419f830b02f22732003c8f3000e01dc230801f030e0864197868d0ce21af424a89ff00be01e405e8a1106a20c2c4ed407d827a01f224ac8f308c2007c10c832f0d12334c0e2851b09b6288c34d8a03092a164435944db896a017c3b544b9884e10a4760418786ba007c4798461198e0cbc34686bd09fa0c2c0c389cc874f037c077432f803e118410c8d1a819f37040d04077800e01dc01084db019d061e1ab817980e2061c0bc89cb01a6147c25c40cf91e618dc31385331da200640108cc7126e033c4fa89cd11063b7c1a889e70d86281a067c071030e05e419780cf06a2034c27f8a0a865f116c0108003138a275425a82211a5a1c2c6718449074e0cba067c45b00320004213842b123a21bc25a851b04423b7c696891908fe0f2c067885889ff146425cc0bd085610a427f4077897224dc003835d00ee245466383c1124d0ed61b483b489fb189c31b831786ae14e203bc007097224dc27e88f309b60c5c03b8a0289fb087449e83a9121d0c5e18b84db86ba245218bc05f11e6117c03b8357142e0c2c05e8de680ef117c03b83168973001c47986370c4e133c29984b9198e247427e851b09b513f625a845b084e10b41108d2d0e2219c475780b3017a0e8450344db899e01c42158429127a08841d4823b0fae0e943ec44b9800e088448e88f308b6331c26d84fd099e331c1a884b889fb12d4479845b061627344ea853f1a5a112438544db896a017c21384290d7e1aec33984da897323cc22d86370c4e24842988cd909fa12e43858ce319a20da476f89188ed7109c214868d0d1619c426dc70300fa) (q (ReplayFast.packedGroup 6 0x3b9c3f48e1103b2113431c863708e2075c02580630e3602946aa8cc1156e313c0628d190de91c6e226844b0a2a1f9c3f587dd014e0e540ce82ad01a6187c6064063809a18c414f817b0e361134225851500c61f9a5b4c44d089614545b487e69c23086c27d819509a62a6424881d889a70e04269851310192a663248d3b0871018e0ce804d089618e431b86250c62029c1ca84411532018c2b487fb05423826073818880c7029c031467d833a18942208a9906be19f2702cccf021a0a84075872703ee15a26fdc4a503b1018e031806710c238241bc4d3789060c62697c13902620ee2678c3f30c8e046c678859697972f2c66487011d39347e086829e96e72b7c28f8ad4968b3a343434b0980220142449cecd11252b860118d1e89ab13543454a3f890628fa555c19d0736034a51ec01f12a639ea03dc01f00f6254e4a981a08cfb16e47454595947a29120b1c41505f5051e0a38163029105962ad86410cfa19fc38f87311ab217bc30b8594823b16743918677023304740b281188f57063c4ad86970de61bc405c86750cf638423a2c16902851c5e10d8aa904321c5c1618ae105062aaa38bc44f089a086c554821904062b84009828304ea2aaa37acb6d16120a0c41782c316351a5e4ad8d2f0291165628d85948bcf1bd469b87ca857f0c8c0568242828b1fa46fd81450f92113422585e71dce012c3d58b730f9237ec2f381450fd23b9c02587ab07361f240a28dfb0fd2179c773804b03b21c5c3d582bf0e8a00e40d68483047a06a434b86c7094a2d1462647ab8e2e0764252847313e206b4226844b153206745a287ab047a144c19187451a9f120c01c8e6f03512d161e483fd1a9e2b6a54cc44d08962a266a18a888f57080403683648e37113c3188437053e3814741829a8bcf1fa46fd81450f92179c01287ab0182031477784a50e362a647248b449ddf1fa40a281d88f57179c3d58dfa9db7096c3af4ed7841e2e02750c1310ad1381e0af82fa968b33042268b451bd51c6e31c8637174e083c5c0871b1a322b9a6efc1cf1bbd1d4615982a70ea1200e15982a7100537ee0a281d70fd13486750825b049e1d2a54ccd2d05663482523c1cd036e291a4f8ced7153105160a289f10f9207547784b459c0a20ba544cdfb01a527c640a87c90a42179c0a287c9168a27c43f4871715120afc3a28039035a093c66f8cc90e023b9c06180cb0902011c15184590c7218dc724818901f60dfc24c8e291b970e6c4094bcb8072337a5a2c1451dce2a460638a899cba205204bc063012d1eae6838025012e341c31c8637004a055c7034745952208845e5471796fa088454446f58e8a2d1476d41458f920514290c81509a7093c3f141458bce1f247738eef0f563bc4252881509220b6440b839b10260fcc322837f09f6372c4098781032210e437a87170a42088426981451032104440847ab9de2129422686311be2034212cc7ab049e09643cf4ef19dd62052777c1db0fd33bb440a47ab8fd21eaa528ca4703762942776c7c91dd709643d24ee987e2213a773cecd0f913b765f0820f17152a665c6820d15313b6e12d87429c7702a471d4ed78442083c5454ecd9d9a2052767c03516e93b3612d87529d8315741f88b669d7f392415c8e0505e93ae62ad8eb908713ad62ba86b49c9305f472482429d53156c31f81931d0f3a1c2cb4e0980860f541924e059c0a05fc7044e058c7218dc31881891c0a0a826d8c1951b613a86750875c9b630fcc07e86471c691fa612587e88e8b36c45a2874496b3146c64b4b5796b22d5a753ccaf0a3632c25b4c3951bf92d6628f851d16d12d5e5ac851b16ad372e0cc808d1b953a8e31f855b0b2d3a7e5ef81bb16f13a2e2d8847a9d13191c0ca83f308713a0e0828274829f3a2c3e64097829e025a737c6970d8e313272ece6f0a3a3972737cbe50a3e2f5a449c8930e91397628d8bd49c970e6c6fec19d089a112c6948dfc8e2b191438a4e49859201ac6d64e3b80ca090a71acd8d087138ce3c982530f8138be08b8e2182d204fa6e5cdcb1c3705fc0664dfd81aa37ee05385149be302946aa80d5105e0b0c0b98eca9bdf00dc5ba4de588760e826f0c013012d36766aa80a5019a0ae40b981991d9a0a82388c18d1b391a5604682fa877703941dd45e78bce1a543884ddf836e2dea6b4c6711d5d1a5634a8d689b97113422586390ef6033443080a50a291a562388dcb176919be33786949ad3372c6b4407f8aea166a03dc07f000601ea6e5c21f0f9135a631686250c1e2ee46b48dcb10292dd600e8b749b97134c40c4db5807e357a6d8c2570f5535a62af87ce9a6f1d1c12e879296eb012469b8d348f1735dc21c47118bce1e2c3884a39850e2fa23c5c47117c91c4631686250c1e1c445db8b75176e1e5412d878a8e23179c31686250c1e1c445f48be5094a28e238ac5750a42166c38f87149aab02941214a398f9e156c3e6478b85ca1d84171808d0f151c4631686250c1e2edc3e48b750f2a096451c87109a771bd438b85209a5b0acc4144d2b85ca2062691c2e50fd9348612787ea9a1702940cc80d48ef705c40be80cc8bcf113422c85e70a3e1dec0d68d0b19b21e5410f820f17060194100823d16e21e6468dc35f1755342e0d6851f089a11645db8cd904161e545c68065040208f45be879919d70d7c5e14ce1807e) (ReplayFast.packedGroup 6 0x377608b808f1aed375e2378d8a9a4b18e431686370c4a250c6c58c29889a145257ac781103238cc4094a9988ca2dd2269c6390c6e134c5b98d2480830104191474d8e9a093454c49e7898e0802172c1711bad045e17287c9022e14824aac55f10a10b961728816905f36846bc472f87de212a172c2e508321cba3cfc10d1bb20a823b4c9551762082c5c4472f81e61f241728503022e10541f883ff15ea2bcc306821716750b9640c87c90e5e105c172882e8e5f1f24172879f105e06641f88503022e0e743b4855b0e5d20be17d82b101e6156c5a0482182e63afa3cfc11716f61f223a3c3ef0e8d1d363a682570f3d1f2e0c6863f1bb91cbe3e482b107fe30a41048be28b2f156c32385968237011c08d46e787e638ca269c4c703fd045e08b87ca878b03fc2b9812587e20acc7024117822e10542698812822f134c08b84171025045e03187c909a63b6c08b80a50a123a0c6c58e111dd5045e286862d0c6220943c28827031a354417483f10ab2279c39787310cea1b9c33f83c502860e8c0b4811f024a045c08a8821055a011c20587f7067e20ba76dc7c904b6134c76d875b0ec21cf40c682e90ab2279c398867f0286049420687589dd70e6c5ab4dfd8c7e37f2542c21b04322a126fec18d07e237762ac8eec89a7205c26987cb8a122052269c0630f923bac2848d8b0f961f242698dfd1bba1fd26fec0630f92134c77585091b16143428885130c62076c6fe80471c523bde07f880e9deb151c1ff810a9c73083c5c14e379c7238da6eec19507e619246ee482f814a03540688173105d03a615680e89b3703f46cd4e9d8c863a7252bca5703862dda779c48509553bbe0cb83830871356622984550a29174609285cd028617446ac4eed81fa15d47434ee38c861d1276ec17f01a93afe0bf80d29d1b18b431882691d1a0a8275dc3ff07bd35de1ce80d081d306544ad8d7707e6191c0744e338c7e06447194e11833a38440158aaa9d3f048c16d81429d3b06541f78ee29d1b05ec16b4e8b8332029c046839101a53a0e25e84f89c97131c30f4e3385ce38ca3a2c18d086a1bcc37886750cf61d1408b4e338ab6165e2cb84348e531ca42f54e31882e03ca6c5c485095121662878858886710cc6c581149c2318e431b853a8efb0b9c3be4e058aba3a1a6fec1db021a33841508dd9199d37ee2a385be9be30ad468f482f85423554134882e82170f741ec810b0645377607e8e349bb3154c22b4d9d84de1552074c0e91bba01fa6c6c02500a9337663681c51745309e23381a08b3b167474f4c038aba0472309ccc307bd16760e281af180916662ce86130b312dee3f1824d0ea5165e37986f10e3e1bfc2cb86171ab12dce034820096d30e7429a4b138f9e1fb412587ae95eb2b7c30f8ada95bf2b7c76e4acd8b9a04943c9c5eb0ba2050a031cacd0f92018c3c980630a122bb63d2824b0fc52b7e104821b184d1e4e251879294b707140d78a5a95532aa456f4acd959a0e740314adf97aa06bc6014aa9838a2c4a4f8c1d10372070c5bd474b89461d2a4edcaa913e11ad60ca86b50ab2185c4ed4acd8ea6018c28487c9049a1f8a54fc2c303fd256e1f987c38c8e10e23c9c4e90a691d2e27483990a691d1e6c684328e831e4c3a0874704961d2a3a0c7410f271e4c12b87c28f27256c3c94a998e9a092c3a1495b849a1e7a3e1c2510f851dae173895b0de61bc433a867b022a05a43b5469785ce1a5a1e6cdd91d75040e08183cc8e77256c173873a941738ec6d6413f832a10e4378867b1c6a282c0b480b9027d1a06340830090ff21fc577489391262a341048aa0912708641068b8090f700fc1bc486f81fa19140748e310a3e19dc391807e80c7018c40a414583322182031ceed11260514031844d08961c5c28a80a50fd30d8c5554717833a029c1ca836301a505163e48ecd0f9205142698812828b204c0a287c9008e018c23784750c4a18c432487170b7a16ec15183e314151c5e29087e90896144c6708649008e18c438d8daf01fa03fc40787170fe91fa623787cb8546076238bce051aa905160a287e88deb21bc57a467d90f62bb2166c18d0f010516031846f03b5032612c8e330f95018e40a81450f92086410d87e9035a3b9c22c844b049e018c37a80c90b1a129416685130e2e338433e8a9f15be2b342408cdd147d19f63f48ee70e2e031c33e88128e2f12940ed42cd889a112c28a87e7072a19f2064c6f500c61f2412781450432086c10b87e91dce032454c82b91aaa02940ed804d089a1c5c0628e3b105e1fec166471783b6013410c821b042e2dcc56280cb0e2e182c75f4a998a421f22064c0c90e2b0fc440b40c983aa2da46ce8491054613ec0648e4b104a1c543fb40c98c62032454c4d9d86fe37f44094a999b3a2b12064c0a51aaa11343188e3b105e2a6406482cd1a3302243fd42cd8c7218dc31882a1059a062254ccdf119051bd603182a30f921fa432486f5094a134c0ed804707de282a37ac0630f923b9c3f486f5032a1924151844b0c62134c38d84390a421bcc289867503b635540238ce11c6203f407f880f1c0a1fd237ac1450f92086c248819509f6134c38d8a9880c71fa46fd8ee70f92093c0a2821904361fa437a86250e360f8c0eb806319822adc06380c50882204a38dc3f3102d1bd63e4824f028a0864104821b042e)))) (q (q (ReplayFast.packedGroup 6 0x1d6237dccb70a0e33042488d3700ff1bec3fa807f10251bee65b85070a4e33040a480fb104a19e437d8c669a6f330407d81170ebe025439e874f0f961d82613cc270ea51fb641582550fd9046e0c987f5103215d407e863f0b361c8c0eb8677023534b62368ae090df00e469b484f804a014237dc3fd090a141c0eb8d07004a338437d47e984aa1f7237bc6430da9052608b8095029101fe323807f101a1c8c37b8eee8293052408b886f0fd208ac2518d79082a213a3f4c1490946148c08b87e904691d763a787611bfa1cf20a4c117012a21bc613814882cb06347174149854601c407d8a75082a1d7439e8761031a0b9c0b2814890df0ffc08b809510dd066e0cd844090df21bc65b84a30a46045c15c87e9046a34b420a82f69a5b3a346bc4cb7984e30a2651c72719f130a607d87529163148c6eb47e58fca1d5a40ec8b10eb51f963f28255103922c64588822984f3a5c40a4a758ebe359c41448b184aa1f9a397c3f10e5d21be43788b1090a075425185030a0e0ae40868eea916321bc07d8117033e021404986310c7218dc6928cc30c260f7418e83751c7921be0ea87108fd30ae431286390c6e18b44a18631098e0194785845704d23bb40bd8eca8e231c443f484f1022d1fa63f481df10de0b6438887e90a6a0dfc07d82a3116121be08b886f047522c642d87531026205c3c08647027d21be38887e9107b0d6429a47e98e22141c70d80fb022e149c3f4883d10b60ff43a988b110dd20f60d6820710b60ff43a982b911620a3c41e47e98e22128c07d81ad022e149c42d83fd040e1d4c3f48905805a0c32437c85b07fa3c8c633483d95a232c45398bd31946300400c8467090606844828e168fd329d405f8ef88e23045c388885b184d1c4643787110fd2216c1fe80fb196e20f2427c2f71d1a0ae241ec85b07fa1d9c427883d1092064c458864701fe0acc71a486f8e221fa442d81170c7218b431b8625128634946eb823b046e30a4176886e985339d4785800f00d23c6a388c85b022e1c44613c4f710dd1c4661382d900e2216c3c08f231dee1c42613c7e9184e216c1fe8cb71029309e42d862d0c4a3c04307886f9e462bd440b47e99e461fa41fe8efb0c1603cc71947e986b2378c08b424187f6391207dc0fb022e354c6ee80fb022e18c443787e8813f027c120486f873a023c6d1882103aa0a7a275c4a309d614d23f4c0fb022e13c466081171bba03ec40b808f0a2e02cc0d6820704c21a843448b690096141c48181ad0a4e075441083f11dba2ad45d18c6f003e309a38bc39d06c91bee6618eba81f721bc07d86fb1bba013402586250c621c5c48187e9073605fc71f8f0507f60a840758cce8e570b6c40240fb90de377439581171c5234b40458ee9008e20a47878c2901f6204a614c8290116013402586311afe0a8411982f105d61c9c74589031ab230a41f0856713120ff4760486f8df6375c15c81d88e571bec08b84f71b5e38a479188171e42204c322811701163774026804b008e18c443780fb0fea0a741318f1f1e2e029c16c82eb1aae0dfc3954e299e4638a26d7cddd009a012c0238117054638a40cc808b0572205c7908daf05e208cc6bf817b020a3cc26bfc1990c620a840958d7e9b5f204c322808b0c6203ec15082631e2e0b64175872b0a3e300a395c1951b5e256c0b48819100a1bbc2e7872a9e2f022c0cc862d04663c5c6bf40fb81f620841bf8dae9e2f04b409582d29c531bec08b88171e4213dc57a48378c7218dc0718e088df71bec20b8ddd022e3c5c37d8199106e3a2c79648379bba20dc78b8d2d008e03ec410837f1c52213a41bc1171e2e1bec0cc8ddd106e0a8c0948f2f10423c7c1ca8f289e6303d40b04f2990420dfc660810d008e216c1598f289e5f18e44308f2c9e532094324819508721bcc33a80fb022920de37d84171e5e377408b8f170df606647968ddd1e2e20dc02380fb10420dfc71448379e5e045c78b86fb033237740268047104a1cbc41b86491b5e03ec7944f2f9d161bea796c04d1e5308dc11d8f291afd01be0f8806e8df73cb420a86fa9aff18e431b8f0b1e4e35fa796cf170df63cac6ee8117009a08ec79482f69d4304d47504f298c6208dc0f882c31e523c7a795c19d014e0e540694f2985721fec1504f2585b208ea37dc6fb1e470acc40b46fb902e3c8478b81171e463c9417688130f021bec4024f2780d63c2a792c23b022d3c8e40b8f2115e938a671488129e430fcc4094f1f9a4a0762678c19519e13c7607385689e370c941bc4f19988609fc5ec4c35976230d41418c849e2f023c08b4f1581e603b2640cc830a363202789ccc912c53c4605383789e1f191c4114b1b85062c6a051c46d0929011605180449ddb18b411582d31e153a9e23f89f48ccf006c3334def88ca37ba53aca4f14ea3bb45384cb79d4e147c28e8cb69e1b33040f44efb8f023c2477d4f0b898e0812784c78105ce206277dc85b10263bec40a4f0784ea3b2a782c19d08813c0e4a3885a9e0311c46c54eff88e6362a77ec01304e93bee32487449c37122c18f4e1182e6386a614c44b1851377608b808f1bba03441c88e109df32f4c6588c931ddb119c5704eeb8c62042c6ec8ecb03ad3b7675d83fc9db705cc76e4ebb8c623aea5ffc48117fd3afe0c687849c673b0440b4e119a4a076a702c08f01a1) (q (ReplayFast.packedGroup 6 0x100c4fd8d350d6e338c47d832b1456017c1b188b68003096c000803f0066013c21284230782019c35b86c1062623744f2406789fa350446189250042296c44b40018002383403348638786286446989f680cf019c46146bb8a3a0e22033c04f0a3a38ba027c0010d760f0427e86b70d7e338c34786c110c611bc50f89e911ea1094210802701c2005402d832b13fa019c03688bb12e634140d6804e93d310942118033007e0c4c4f548638d7613f435b86c1084a108c4788863006600fc18989e890c70f0450d84fd0d6e338c22784250842009c0708d6d002a100c02d832b13f51aee735892e800302cc0008033007e1094211841f15c20e2c36c86c10626245a000c0b3089e1094211841f07860f0435d8ae107161b6436d86c10d7235040008313122e230c4928d6512551aee0598459084a107c43186bb06153b7645d834d13f9218e01188631cd711bc49a48638042005c20e8863116e23c406280c119ce020c00a48dd9cd6237247dc425084212d4194425b84b623ea75fc0bf07150c46212842306213aee19788bc9d63017c195425b84b6277c758895d14593ae628c83889d63096c4ef8eb114023ae436c8425083e147c1c44eb9884a10846718329065612d402f8a3106c222f2758c25b068a277a754c0e100293a8e212841f10653a5e01b831295c3109420f84fd0d771aec1c5425b927611b4212841f09fa38bc35c86db0716096c12e8ae09c5f109420f8e2e9cb311b472c44e3860a15fc31d408789c6021a749c4a10936115a727c0630f592c465758283162138f62c283de9c270b2c70940a98a1203e405482449c67114422684ac8a97153c2a5863a84bf160431d854f07c1080e10c832f038a1a2c351825e815302a41014e2f89fa1aec1c44e298912010407c423984ca08e235dc6dd0d75386e2a285430c751aae2d78d488cbf194432f44318c86157c2e786ab0861385e23784a89be315ec2bc84569bc713bc7234d838ca2360c2bc85610b7937762b087d89baf15f41ef4daf88a211541dc8011064536ae260833a9b4b123431d4d7f928612a26b9c1d702dd359e727881892ab15744aa4d538492144c70d4bf7835e07045fb456b88a615aa69dc547076534de22984a89a3f114c0204d1d8c5a18842994d198c5a188429b4d178942126c2e94cb7893a128c2e94c298ca61102605c4a717cf194429c4be5891212aa5eec1c313a92d8625a821b127d2bd62428e9290571924321882a8eb31d643d449f988ca27e23d5c46d0f55296e0ad8eb08e47133c3914a518afe37c251ec5011b4924862c0892093ab119c4ea4a238b12347a4afc10712bd12c617784b08ebb148c3ae41878042061c18549f1818e14d24adc00d0022015241fc0c704751e7e3cf8cf8906f00fc4814395872a3c1236bc6d716020ef45b0482d8f4a205412987e29047122c1b88ce0903f2be41e08af09037029406648078c9234ec180474783221d1a3f8c9f114b629423f4c3bd17b91f9e2348be68f972c8459883c116511ee66d584fc8f57119422f8be48ebf1184233846d193d1d76242875b88de12aa3acc82304a61f9a3abca65174606cc5fa475587ca20ea1f6c7b907da1ed23a5c3711a391a162a986848e7b11b4108472388ca328216fc7810f920b7c4024711832a3afa37cc3f107ca20fa33cc8130cf22052373c46d1d9d1ac623082108d4f0f7c42d46798702203231bc33106f117466368c0b156a31645d1845f0421103e0418d188423084451e43e7811e0d921b5c28316610bf60f582ed04690b063168131106e0b5a149c08f15550a3623a86c284730b6c68b86b105f90596353828c827f191c75c411d8c8e0f9c3c586f881f718e431b84c7040a3c9c0348188813b0a4c0b482c080ff01fc20b807f0832204c6148cb70a0e03ec40b8c29032632dc28384fb12b61bcc377871f0da60acc6d888190ab61be4406809d06d60c3c3fa8677101d01fe207881705661e0465b811d022e13bc61488170ba2059403f82d907e2141c4098647027e03ee1c1880c80ff045c03f8cb7023a13bc28385050a0603ec31686311ae608e47858d0708ae3bd4388467787fe251a2e8ccb7022e047427782ed0ba1103e20a811c82cb32dc03f80fb022e128c11b8f0b1a0e076a08ec781196e045c2788f230ba20b6465b8679081e205c1f88117103218fc1cc8da30922156c2cc811d0e4602e433f867702c9174608b807f0475103e40b818d196e141428180fb081e1cf43aa863f0e96115c2ad85d114461d643ab83ad0eba0ac4373893704d20bda3a5c6790e9632da3aac0fb0ec11b9e2ae86e68e7b0b9c3b047219a0e08121f5c2b307d615cc07f8ea88dcf03cc1588b408dab0acc37346798cf2204a0d5c039035519e627d80fb196e141c38e867907e60acc57a4679832a1e2441687f105ce190c40d86790d2e1b543d580b9061e33043b583e307d2251c40f471d8eb6103c39e87610dce1d7a08dc11b0e9d01fe08b8cb700fe0d646d1471585ba201a37dc6ff0bd1052641b801480ff32dc318814900fe27142518631022e35e404280930e411a1607583b8881f0acc3af411b8fd21fe203fc715023610546148cb70a0e3304248807e82370524660840f102e124408d440f8df632dc2838cc101f613ec3af874f0ec21d5417f85750c7e1f2c2128ea30e7a1c7420786850b9a) (ReplayFast.packedGroup 6 0xa4600f82779ad21a320d3c9111ce2248c4d440d780fa275c0d38945114a088418287c506061f1c18381ff08aa07f4009827701ad069e03e89d706060c14183896f083a083c3df87bd11ae37fc06bc26512f901f603e8923122101f60ac89a90baa25bc20e807d10ea00d40dc85dd040e08c4452886506e6244203ec9a90baa10744b7830700fa035c48882090f81035e2ea841d12de056431c8185040e08c44528911085a3a4400f81af13820cdc06b80390d3a336c4de86930d0e36d424481a10d32110c2358999034e277473e85af0522263a03ec9a913a217741038231114a244400f832f0d1a19c427b88a51d220c0c03e82f68bbb26a448888cd13ba235c18183051bfe3a022eac22d128110b673b807112223a9400f8e9102b206140bb8307083a06bc19b8039137a36d4216836d131e271c06981d5017a1cfa19bc96f02b210740d78336885b39dc20e8159060a0c1c3ee829111d225f220ec159047e25ba1ebc5ad1a190f361e58c4c800710ac2168002875b379c69a43898c860f321b9c05d066f0cdc222844306e3332c0f3433783420cac343844719b6079a195cb450341027615482650b9e18fc2ad87290d521ab404e416582ca1aba18dc1911bf10b862be83d884b71bac37441419af214e2001c489063d00060008425084220c42068002826f10444294133826e04ca033c5ad07fd000e751800180020dfc12d847508e214d4170833104b60c6c1bf8003083e2124000847508f20b842ab861b02d6059c30a85fd00ce213420983650bd21e3403887310cfe050212dc00304b600042fe856c86371034170c421083e210400186550842210c001864f05c2163412d80010aca11d4238851d0a3e28aa170c8690006194c210884484b7000c12d864f0ca60ac4000425b90d200042a380030c4a18841bf833106ee0dcc34c412f85ee0cc409c4003800604bc41d4003881a000a0b6c4891ca5000e001812f88420dfc097817504b605b4434844107ea21120b6c25b0842107c420812f02ea0dfc22083e30b1a096c0b64067800211c423c851900ce274a12dc25b066204bc208840d030a10740008e1b05c21cbc2b283ff08f211d423889cf00ce2892170c25b0822000430d816b02ce185420f857d1a1210342ab841305c1096e097817f0002155c30d816b02ce185420f863106ea0f7c12d83f5082610443c6884d05ce1e4a12dc631025e05fc1ba83df081a0ffa097c31b06fe222418d862d04b60cac19b83cf06e204e409780010aae186c0b581670c2a107c20882e1909a1e341708808866f0dfc31b432b881a0c6a170c2e10f250c6e12d83e3084221b4422816d8566108442280010aae18740b3816d0c2a3a1a12dc25b0842204212dc37f1112096c198831a84b700041bf825b0a8e216218dc00108f211c418d806713860e244e9406780ce23ec4fd891b0a3238ba033cce30d6e1b3436d806709fa24ba18dc00108e211d44fe832b1455096e318888707ba0dc441a4001908e1034000413382660052000c425083e20cc42385dd0002096c20e841f06fe217441d83ad10b223741eb831b0bb2115c19b837b0d321fbc0c280a70c761d942ea82551091175620e841f0baa194442685591095237642c837706fa0cdc0bf88d39c7a115a41dc423083e20ea42ec8d3108e096c2af885c906b05ec0bf88350815234e42385dd06fe221c46986310c5a0dc472183dc91a70dfc42388d302fe2222469c37f0bba221c42383dd0c560dcc444c3310d310dce0be83730815221e1ed83d902fe18c41be48638a0e345c31d484790d2105412d84210abe211a2eec5dd0842107c42085dd10c6107c208884c90bb108c20f841110b9218e2af825a8bc312241f04139827217822eec40d0006096c1fa84150842103443145d98bb2177422b4881814e0df2436c421083e0fd442048698842107c4204863908e15644224839814e355a26dc00b09b51606243858108ad0e2628c83888dc300a46de46d9871627da195c32b12690e2e010804f0d960c2a1c4c425083e23ec1c486db0d99000600086d907151b762be85ba8db311dc239837f0a6a147c210841f10921034421438b800211cc1c58421083e1aee209841710810e2e07988f0800300041c586bb0696270a35dc91308de0cac4e9438b8002109420f89d907161b7436c86ba8dbf089466b46dd99c623ec1a689c2871700044ec825b114e2364489844f017a007c1138425083e0e2c37086731cf60a2c4b88283135625fc06f8d1088b3157c196432b884a108420f851f07121b6436f8ce30e0e0ca422384fe80cf109420f8eb88007108421188388003000412d844f08b2019c001802107860f0418586b70d82338c188804f124a245c48d892b08060f3c1d9400384b60f04033889706c6096c0008067112e000c18883c310c5000e22c84250842107c36286c10dba1b3c35b838906161464001832b1db9218e2278425083e218c1c48519143e23d45128d6513d5218e2278459084a108436c86db19c61ae41858003065621b4431834d13e635944f140678002147c717404f884a1084758400184b6113c000804f08de019c35b8ce3110e222447d83c110f222042018d6d10d1221e35c86db084a107c75f486d869a2382033c4591a6a222443680231a81013e44384590782286c227804f1ada23c2027c4250842))) (q (ReplayFast.packedGroup 6 0x38e45db49f7951e08345c149eb8412086455149e98bd22112308c4f7046917be5fd8bb9036629b22f6c5ef0c2217b24f2c26705ad0b4616982d113bb132c30f422384460c2a4ebc48108c206d424c49d18c6218942dd49cf8af6123a36bcb010dae2d9a029c02900a5271e2ed85df1d2527063288d86937b08ac70949b187363812200c1991b1d096e2bf829e8207040c12d8400935718c41f043a5832235d4378867b1d3d040e1d281029353065471a4999908a14ca4c7c1990116206a4c2cae3160a0a0c585497f8caa0e7c29b46fb8df61bc24bec20904322a9a1b9c373159125ce0e081b716f10eae2118421075525c61458b6692df1af427e49038036119c68081a0834f15fc0d348278c5618842df41ab890606aa412ca3f1d5a13f23fec5bd0f3718ac30746d787c61b5a3b7c79b0edd1fde1568db08f27157c3c947db85162e523cbc53508761f6206bc44b08a6126c06b47918afe0a6a3c4cc6b17b20a1464247659bea3af231ec63d05161dba31ecaf905022b92300cdf5120609222fbc6010bee18ea2e8c391091b0d2c34c4135826a00fc6fa89030492029402b43958fb62ed209ac13500ad0c3e2a583b8854b0bac6c2418b8f520a7a09ac18b026a13c4416418b8f120e5409a818b054a20b41cb8534854b00fc6c68055046e38ac11d8853085e3b7c191890308a212343b2830305da18ec5b48656826b1e24217803f1c5636340c58395061e045c09a83ed1246065415285350a660dfc1cb863d064610e422886ef04021b4c4ed8791147a1e5a152c2a5072a248c1a587e6854b38ac6b18395026a1e2401f8055005236340c58ebd085e0fb405982bd14460a941ff85d08f5312342c48e528f1300fc6c6818b026a1e24191844b08a61ea4416839f0caa05023c4cf2b0f5104d60c58395057a211a037c13500dd1a060c886808f0b029c1494435814e0e5c069418b872a00fc0b784891b6a38cc6be892f095a0e5c3d6863d0c4619543268d8d014e0154715818b1baa276c3e4418b814e034c410823b046e1d9416c82c305420a940cc818b0fee209c4128dfd0f09062e0cc818b0f121c6c3a2418b87e6062c21a85970de6366c3fe4395872a20b249ac39119c124ae246857d1ca5214e26582cb0409211e4238ddf10a51f8601f8e2c872b0e7476f803f125620b4328892f0a7214dc2d185b90b5a12246da8e53014e1f9c1ca84c11b1a3a4c069817703323aac3f0854d140e0bdc5c8492b905a00fc328892f0a7214dc2448db51ca6029c3f384c1125524be2838836925719446c6882101a63a4c43281770a9e1ba2494c19d18511e8615387a0924b12f425f863a924703242f38917822e1fba3cfc5890f3d212628488489223157c1f7838891ff2d9c5798283162d23e627a84e508ad23c625e84c31a4d23b62268e848f571abc0758cf88337194c0cd4107820e21922e1c6310c4a170a19cc0ab06711d7e3af87ab1786116c5e048e98ac2158c22b48dd8d12111c73c48d791ae147c5ac48d7992a147464f48cd833a034a452cb3b16660f0c5a04889997e3202443cb6507862db21b9c37315ae0f0456e487599a6280a0f3c20f03cd21b627f8dbf065d079e11f84b719be00140f348658afa0f72431c24901f2018c741483b898620ea42ec22d1ac51efe22a87be8f33117c3cc4853908e2dbc0dd8ba49093193429c4847838a2fda422c50900fd210e11d8065046920ee19381ff00d2092219cc3390d3119ae010805d00f219ac3398cdb0d7e079c222830a906b2f4c28f8bde839f073c0e08bde8ff32f4c0e28cae8fdf029412447e7814e141c1cb86988fc3192c43143958ca60fd41ca47c3832e1f0a3efc4ed0c9a361a3e3c2d9042e1e523e2c4030d091f060f985df05ad1efe0f787188f7b3704197479d88a6113c254479b85060a2c587476f968209fc58e4765801600946cb473f995e075463346eb86060c143758a270e7e231c4c2474f8806395239fc73f136209fc494473f91da1bac47c8a268e5311541dc46eb92520c0c182828311da37fc4c246e988563712372c0a50db7066404688fe8d9b195427883990a6d1abe086858905411ab667380f4896312c416985db0ad91aa645882488d3b009c75443c7886a0f1c37286f08d27112c229856c813b0b7404e464f880a0eca30ec631053d17a625385348bbb127c252845681c30f740c480e11c7d17565888b4a883b117c3f34373877a0f0c56c41e588a2113425441a7894e194415a85c2834b0c140828e090afe0a720d1cdcf02c1035e6bc853280fb05641b981a710ea06e401a88e912fa01f44eb81a312de12dc20e80d7040e2444233801b03421a1c66d8cc903ca09940d2437391d225f40d1841d00fa275c18186390c520c1418389d10a66146c3f082650fbd069e2ea81a3083a0c0c183837303aa069c3ce4373922223a44be827b131d069e0d188e912fa1074182830704ca1e6a0d1c911034e22941b980b910ea17540d18307060639d44e0807d13ae12d406b820702b2275421686870a36332467189d1147e33444de83671b690dce1b985d582b206bc48841a380fa056431c8629060a1754128825303461fe43b7874e8bab0c1c1818e75138201f44eb81a7114a12d406b820706e60954488842d88ce34044ea4373834e229418383031cea270406b820700fa275c488833793aa) (q (ReplayFast.packedGroup 6 0x2f445fc01f12a6226245ac0bd00be3a6c44c48a385122d6a44fccc307b5227607181889133007c757488d8afa042a441c227096a10b2003c503000d21ce5d181af17e921c65d081af17e521ae0db81c116ed219e29d82728eab0c0c4e383ba8e732c9c13d8b148dbb034c4ab80ed1c7d1b1e04788208d5b006466a46ab872e33b234dc34f0fcd1a0e3b78ae885ff0bfc07e8a1c8cc70b0c393456587be375c6db4507890221b21e6c02707990dee283838f0d320dec5b945278aca196c2a185450a4e14bc1dd465b9a6e1592001c00311ed18ee0018aa28c67000c492430f80060c3a2fbc0030bed189e00186ac89bb000c26e40e1800603820d2c0030349097e001825e8b23000c6bf454b8006152a2bdc0031c35138e00184e28a9b000c44e453f8006250a29ec0031d5514ee001854c8a63000c70e44b980063892072c00301c912be0018dc28933000c39c447d800634f223cc0031a7d10ae0018cf48853000c67e4427800634521f8c00319d10f36001853a8797000c67343bb800618ea0c4c00303110ea6001854b07750e8e6f885be84c7000c47b8322842b147448141e38ca60fd436e41d3803e2b9a0d4c453089e12aa07bc3ef0ea9001e270853680073b440e9800701ee000c46f40f784c603dc3138427085618cc2dd885a800f03dc00381a91dca23aa0d4c0071dca06a413183a3042a0ef41e588db06a2239c0f18369062600dc1e641e3868a238a0d4c0071dca0ea410a80f70af623f4003846b0a7e21ac464803700361b2434786630d8e120c0d9868303520684259823d03c6081c54f88ca8753098c1d180f7127a0efc493426383a623ba10ac00704c608544c388ef01be0a3e0ae8884842b03dc0e988eb077e23f20e9cee5000d060e1138d2c81ef001c30583a90306098c10a8b01119d001e13180f708520854003894b01be03cc0ad889e837f152449c40f781ee060c13181bf10e6152443580df1cd2219c5708006837f10a40df80f70306098c00382151dc2261c34d88b4837f10a42c8842911e603dc0e981bf08fa098c23082150a7a14c41f884990e021c24664868f12c6124c1478225126110a6214818310e203da214c0f708e2060c2d78263095e3b844c340f784c610a423c893d131626ec47e80df097228a410b8e69117e252c446865b0d5603dc09e83bd13c20d741a88a33142e119c05d807a8d5700bc1de89e08cb711e40e1893c8973098c4c588fd01be060c7348d6b117e16e400344798306109c21584790a7a12e45a289b289730efc214447988520a2c48a828b118a098c48380df1d9110a61d1892714420a2c4d743a387463b1466388ea830712e40c189a708522634145890a885312e4131897911a2037c0ae84291636264a214c4b90306269c214842b04c625e469c83c11335060e25c826312f2060c31985490cb623cc0e9829f185609c45ac890b0c160b0c0da896d12ee11e423a89931346084c696465b8972098c4bc865b08e215242b6860b16b1196e25c826312f2060c319829f1855098e25c8263050209fc49e890b0b2216bc6b585910b5e109c215885b1259164610a800711362262131c2630972164477288d1042a1aac2bd45918b22220c487459189722634213842b1dc226cc29e85af10b514f646a80071136228a25cc53d0972240229ec53d09720a244b4453d854618cc0c1829f0972164446444b9854612e45ac853d0c16196c13d8215119e11c44bbc5490ad9196e25c88c48a7b231414488fc89730a8c3198183053e189c21384290b2225ec5b385bd000625745bc8289050a262c4f689e11376037c6ff848308da057425c82730586106c519853d12ee179425b82130cb52de62c88cc7124e24f448ac3c112292d9e6b582a30c66060c14f85910c4e16fc151863303060a7c6604591854630ac1d48591120e09e44874b59918a234414288d492f709f413d893c9207086c0e18902855f0abc3d24885804e03ba441c97b137609fc4c548718b5e109c215885a879b221443883cd110525ee141828b12f523ae214842b0af634e44754b458b720ff258dc02f01ed2c5e2dc82bc962303fc4d4457b91fa231414188ce810f15ec2bc8631010e391a0a0c4eb1af2050429b849d010d2c3e3268dd296172c6c57b44e989c213a422b473f8e7e29ca582c1d900ad2c0623885af0d852bd60ed85af03ad2b8e2af8acc95c316bc73649e9873213c44f486cc95b311c42b64ad788de13e247bc04311ed140603684cd040105960b28e00815f02bc00a4053807e014a1a6c21b1a5909de10c80b9003609dc5ee409f8a02027a09cc34d02712a9e31886250b7906ae73781aa9547122c6d245eb8abe17aa50dca1b06c910ce1f7843294570fc45154045809601122e8c0a70ba118f616c863c94db008c72c49e588e22bd24dec13113c9193e0118d028a9f153c327441d88da1072472c5791bb9142e03289bc8673142c19c4001800223924e4c001139121f6000887c941b000450649838002260a4cbc001132d247e000891e915b00044564a0f8002283a4f7c00113dd28160008a04942b000450a4a0980022822219c18d08651dae0c8876a94570acc60144d3898e134a513c2e71dc51a5e0c686968e77190c39d4a1b88260cea50cc0a70d3126b600089ac837b06f45bc4a078d5e0fea2bbc40d0675040e2bb810293f7) (ReplayFast.packedGroup 6 0x2a60d28151005a1e5433484c3040e3b9c28480f9049a02a20d2c02d16e22ed42408395151e1e541038217034a0b4210bca8f16e20e545da84810d35069601082e8805b054410382170412086c10c81a5158a306412c83c917f206bc01640d58c5a0094062804b1d420524169402d814a0924316806512a20f9463b802d06aa395c17280d505a606641d38b3e87cb2fe46fa80b3047a11b42738ecf14d50f2612c821b042e06940a8823d040e37d45fc81af1dce14247148c7b1a9e088c1e48e4707ca0fec64346e7817e2dd2273cdb5104a31ea12cc21b042e06940a8823d040e322c0e28df517f209640528249022e16342738cc90e02275a273c58f147e29ac41b8c7a85d31b9c28b8ee684b3086c10b81a504322b1441e8ecc84af043c0c4424d82fa1d44111c7a504ae1d4a0d2c36302a2093428481a50986086410b8207015203e46fa8a9d03ee05f40d7822308de14a42958751095e115c24384891a1236ac17487a6849b0d8c0d284c30432085c103822308de13e420c80f314f5088e0a88219042e08f456181c5153a0d5c1ae8ac11576147c3cc420f84da115a105c0ad109d07ee2fd857a834b054439681511aaa3b320a8c521044606940a8820703f61e54107820b043e2e344998e4b0c3e132c23e8b7b19d6114422684ad03aa294c5be8035035a11541ce8a53049a2f5a107c1a503f61e541118151040e24345db820f1706392c30f8451089a132c23e84ad035a07545b88a4b006a2dec0598a991a3507ee1b185210446069410386691ac607ec005800f04b21d02126c0bf16ea11a47368be88447088c1268b7a8447139c11144fd8416087c5c644e783fa139c5bd84fd011a0b8a27ec4e712b22dec0638769034a0d8427e8bb51706147c57681ad16e208fc3cc46bd975e0da45d644e796f6069427386bd049a034235ec24d034a081c33486bd1ac601a4069819905c70b8c3c046bd840e06943348d630d7a0d4c5d58e2b035a2dc42408521151e008428b86e788be2dfa35ec1a5040e19a45478d631c5606b45b88481034a1a6e5d8851f036e0d745d5466993ee082c10e8a8a89fb2eac1058b8489cf2ed410e8a96836f117c5e841a582a2081c10b8209043608640db8b7b034a30644db8ac51c96187c228844d099611f42568bf9035a075410b821b14d600d400d8219158a02cc02486690d7e13f41af8c76834b2dec05981b70412085c0a884e712b20d846078aed03aa29740d28bea89cf085c10389eb1ac6002c007825903f6148212cc05504b214ac06841fb8a46358c261883b00d61d420dbc1fb06b206da0fdc217043206dc0fd8ac283fb076c57641fb842e086c10c8ac50a42145c1a98abb038a2a74240846103f6125a0dbc1b703fa2564111c5350a4107f60db821b0412085c60c8769182e0d846078beb090213fc0fdc96f0e0d06de10b821915862b0454e8481042e086c10c8ac509fe1c1c35e84fd06ba2aea0d2c1c30dcd05460fe8207044614040a881a5175e2dec0db88f309ce2564725861f018e2edc50c84511762338428e8bad06d21e9c0fd8e471029139e1038223034a1e546b184c30016003c03581ff0d36139a3a6cd591231139e0ec8223040e06943ca8e2b1ac50b461a98baa834b06940fec1d715d9069610d8b7b040e088c2808151036e23cc273894512b2392c30f8065018a031c0608c7d1432114426581fd1906338463d83690f4e012c0ec81fb0ad23a8426e81a501ca0b440c4810711bd139e10c821b044605441038ac51ac6130c005800f00d607fc273869b80aa1484291875089cf081c111821b02a208645628d63001e002c0ec805485d32afc55e83691581088e111815117062dc411f87e284472bb40eb8b7b02a208244f5821b18320ba406387690a422fac1b08c0f004611b42738c11069e304c11183b485d307645764151842e082c10f821d02a22e345458b7b15da0ba429084a703be031c60585051b0634aa273c69b1b690ba679188f2849700fc4274151840e05446b18941098601a40ff874d0a420ba4273824b0db7129c0ec44e78ca2175c2738df1077610a42828d8285d3081c2908151098607fc6b1806b022e2bb43a881d88497081c58982e90db61dfc12587788f8f1fac12788288e9b081c0a88d630e9a348447b84a70f8d23de3a68d21040e054426181ff1ac601ac08b87510f8f341c0ef4751893a11bc29484af08ad054657682070f8e187c2658e4b11e623dc0a881fb03ad09361ce852083f701940fe861f004a012c75081fb05a1054610387c71c96019430f84cb03fa23dc10f8217126623cc0eb80b7004a04b4168824d02a22bda0fdc1fb1981093610381fd025a12640fd8751049a106469148f79c8e3484723821f042e24cc3e388f311ee10ac51c48f79522077a479c8f3042e082c10f821d17022e9c4ac8a8c836f23cc0e081b716e123ce5cc8209043608646038c4f12b22aba43dc03b10f507ee13381fb0029233e467874891df239c14f48eb99860f82363c177030a034a01ec03d0d8e014246ac7fb053e2354473c6230c6214da471c06b1e39237e071810e91ab235401e805091b715242ee828c91ab096c14f848709510b2611b82c90475233e46787d091a3081c6b18892919f0e0c3e948cb86be29e245ac2191169231610c88c4916b231422288b49193119c2358b6c918b))))) (q (q (q (ReplayFast.packedGroup 6 0x127c3638365048201b46b7882312be15a2193c219021e0a64127c2190afa043c24f821d029200b41038327009a276c1ca839119c2184c1278520872b043c4108dd71b6a37d429043278432043c10e80d11c220e446eb8d5f00120882054c207022e052408781d514461fbc0548e36843b052408780710112020c661821d03aa012c06280c10ad2288c10484a50afa0c3417a83e10c02148217ac69d111e0392104c149021e081c08b81e50fde187c0548208843b087410c810f053316e40eb4241894a168c24f847909ba0be42ed85df0bb9087610c83591252020c0448cc30432219452d8409102508661038117041b05243f7852083fb122471e417986060eec2138768829305240468207005a05e40a4808d073a062e103810f094e045c01685bd0a6d055e2ed82d6829335dc0878149040e129c08b87ef13b6140472b87168293081c08784a7022e1fbc0ea81490fae02844688cc1144609020a4c10f0a5620843638207094e045c3f781d50946055c4498149031633020abc10f005a081c3a084c31b660b0c21482990b02330442d83fd043105264498cc114461e541fe820c821f043c0a48aec812f009404b8d0702ad043e3e38207005a07f4298821d021e045c1ca421d8a62081c0878117043a1934763421d8a622da401683270a620bd4722810f029200b40cc821d0a5a034c050885d0e5e083221ac63503021a9c3754395818e14e4326869485eb043c298821d0caa0ffa10ec531040e043c08b88b8821f07f4298802d040e194410e810f13e2031c29c860913a1043e103821d0a62043c47284ed1c8e018c6bc410f829214c40fe804b043a081c01681a705f6066421a82f513b6391c31880630a0a274426989e71af2004c2a3810b021d0bd6298802d029207f4025821d040e0bec0cc82f50606069c32887eb0e82358c00980a101a612e42928395021d08762988b690a6213b40ec85a70b620ad4298865103fa012c0a4802d040e0bd417d8199043a02343f5421d884e0c0c3a0820105862dcc1dd80130972018c10e47eb805a081c17d819905ea14c432881fd009a1fac29c8e4f01a620bc71f47eb873a14c23efc39b12511f7631984f88c13182434a474189961d0210dcea119860622104c21b181a08245d3421b84363b5a3e3c14916f5087608783d1126d003e007821c8e830b2c0ff46e58a960eda34cc3350d3107f60a481fc8c07156c40b418590121d043ff417782ee061406645bd8c9a0bea298c1490a410a9e31582c7054104e640a82a702710bbe2fc853082930bbc0a485bd1862088a18bc50b0775000e001832085df05242de82ef062e14d22f3c64b09c516f60a48ef089e7333c1fb4327840e0bea177c6e509da00b410381490bce029427982ef011a0c9c7158cfe89e7081c01682f305861b9427681490bce13cc304860309861f1c6f885bd056e0a84207831710411f1e10384ed12451e9e1fe88fe8f33142418386511be20eea372c149005a081c17d87990dca088a3ccc2590bcd1e561f18f02862f088c1ce8ef08293052418b872c897f12fc3b4c5db08ad0c5e0a487df062d1d8e426876310a11616374858508ad1d8e3fb8800855315d4154813e862f00b410382f50586052428480f903b205fc3b183171b0d1d8e31186511d951d460ca8910861f399418786d68e830274425470190b60ff456d46bd91d22a9a34dcda105ae177c22b466988063b62302c0e5076d161e53e8a8707822a02298c605077501660af80588a1b204c40a880f0c922c42285c5870b06115a27ec4c90775139e2b082fa82af055c24c884e88130fbc5b2821b15e50526766814903b1093e0fb82f2843f238c44e4149849e10240ed821f1aaa012c0528307005a081c15a8e490fde18c431680630a2214346a8814903320624273801303ee043c17a826f11d21f641e8855489cf02941838569079608820a4c2070fde018c6a8850d0a2218b43188df51aaa00b417d82f311d21f640fb824d087a0522204cd5503b6031c10f8401018a00b4285806502930c1c052856901ca012c026802d040e1fbc17d863100c614442868d51029223a42aa43e5910e326a110ca8514ee088457b43c98b4216ac1dd43958afa0eea174c7ef1be60922172c35718510b4641d8244849f081c1278ee684b30d5c200424f814a00b4103860d10c509360fb856912420fda10fc207122d08665d1821915690876009810e841b25f454a820d1715085e05c8a94841714c40a9814b04ad06962d385b70775054615387f48273093c3ee40a990061f1c12780a8816f192c30740a9855a1f72016c0a906b202a410b81a500ca05441038259005a37d409c80b7082e393410580f88273054401680a9042e06940328207014a3604505824901aa3bc2016c2590152085c0d28065005a05441038df5049a3b3429a8d19044638a4713849d043e04e410e8a4a84b3085c0168b4e849b05446fa8d811a52342c01682e30cf22ec210fc21f14a62f5c05f8752843b1af405f8762842f0d8c0544139899a0cec09c8409099a356c09c8dd905a5069601684fd13f504e603284cd1ab604e419d40a9805a1e541ab80a902a236040d280a902a202944668df50cf106960168bb1043a2a4a054c02d01521e5433484c302a2081c77385090492093441d40a9805a1e541ab80a902a2081c77388491a55) (q (ReplayFast.packedGroup 6 0x14c632887548a5b190c2f5452b83aa2c5a1cac2e30729016611580588a53148c3a64525889a1efa290c02d127d0986016826085a3154416841638c8a058a0c8c1910e69140e0828d9889a700b453643ad803a0eb2266c2e70f2512c67208796886304b4258442d80c62a221cfc22708590b7616e8430873b0a2c59843978d8634ec076420f8262083a128cb21077a2ca2104c873081d01160228b2680db1d4c12887e280c7018c1cf825f1b46097c27884d304be395c047825f00c60e7c32a86ab12fe1f5c05083e7081a2472031c39d00da0824182839702f605cc76d806310410e5e1cb806d0afe133415044ed8ff60a72266c39d099913a611b84270409133612f806d072e194425d85370a6a12846bc82690a06197c104808f01a208dc7158204872f097c047839d072d109e11b82c304750e5e1cb84bb00da2084477439784120af216ac5531a5e1c9a104c25f09e208245b4429f803e2522104c4e904be13c412f808f00da0a7c5b440978022357a036c25f011e134c213809709760ffc12f8209046e12740368ce11cae0e7404b8209035a13b401688e710420b54660840e80db013402584a3093a1f9c39b83971ade01b419288e70ad20ec427c42d587c61a9a04bc0970411083e10782d481cf039c0c4420984120fa6047825e8413134c12f8209097608ea136ceaf1b8e267a104c2ab084e395c12f84bb046e109c276839d0e2e239c41082090a4236d476c840307fe0f843d2885b04d9082612f84bb046e109c6c087171cea0b0c266806d073a2084473865109420824355892f123a100c1f089370b5a13b401685250f6a1ecc1f4840e8a4b13b407b826c8a4304d439b450d81420812282c26f124209c2276c4ed056d140675084e0830b061442640d7894e035a107c1f3041e0b4a27cccc307b9025e25d809689db109c274c1d509a5139e0268569198603941f040d78c9a035c299850311d22742270c06b0409134e1ce8428897713c412f4427873a109a25cc853046d0c0632186fb060110a6702825e884f368c12f42f9996e0eea14fc39d10420a7c3118631090e239c3d682f8881f31646968ba28813032c061818887b316141dd43b59a2e11f2087c4910a5632dc0878598872b1df43e74075804201d2193c2f3149206e45b742f9860a14a427084e90a1614ec15042f3835e070c0e08a5485a30b1c138429990d621c2136c97310e5097e01687c884af0fbc3e941c78af639b2087c557021d06c60e381b114b1093e6b886d6849b0c143fd80150312039c150400f801e0622120c8210db9088e3dd87a30f6a088607e8e9c843f126412b421d84be234a10dc36301a108266f8875483ff19dc1fe41f988963622030c4bb00c20da474c83b483ef1abc42d415f890e162a087c64d0c1d025e2538b68808b228c577402d82be011411181f70e5a043c2538097005a07dc291846f040e07e40878045012e07dc0ff852303ae044c70641ff83fe0d7404b41f9843607e416841ff808a088c0fb872d021e12740fb8307012e11bc01682070986115c0ff810f012e07dc24e846f0986115c29483070a46152c2bd86d683ff129c29185290412105c0ff86e907f5086e0bf82488433385407c4097812e0114111420d881a1cca105c365081a3b620fcc2b903f20b0c0c5c50b0541057e0228ecc812f081c04b80451dcd025e0fb818b0416043c0af81f71bea129c24e81d5012e38dc07c804115b61e54660420b821e082625383fe812f00b41038045060e025a0afc1f702be062e32a8da882bf043c25383ff02be07dc087849d094e062c56d80f91bea216c02089470571062e0af8adb041228da0afc02d02be0d640c54209822238da0ffc4a3093a18ac65b817905f107de0228b7a80c712646c6404583ee02940228207021e09246c080631de507de0228aec82c7191c31f885e829311a4236872317d1045e23885f50b2102a62bd856681130d5c0684045808a081c0a48163021e11bc01688f10c1a13e2022c149021e02a40228089094a045c0ea804b0a420c1c05287ef155618c43128d5107ee00b410385bf0ac2152417d87910416088208bc089021e0a6402280a901a20e6c07b8ada811301140548149021e081c08b81e513b61fbc5b98aab0e010116087802d040e0234041804503aa03140608569011208242528163060e1fbc6aa80e5043e18c43168d5109ce15520b1c1490a410226041856901820314182840f1c163c740c44045808a043c14c8045015200b4103808d02c60ff2022c0a9029201141bf839b01ee075c151850c808b02a40878219029214840528d53094a020c0468089005a081c4948edb008a005410686310c5a0bcc6a8826d03ae16bc2aa8cc5030303dc47f41778fde04e631886250b7d02a60a4810f030206640468e8b02ee07dc0ea80a9025236d44ed8a23094a15f41fa85ad02720c1c05287ef1aa20624316895f049a0f446ce4139827238da0fbc181011a05240cc80cd014a14820bbc181011a3a2c0a4810f02ee07540548db5094a15f41ec85210fde35443128dfa82ef06040468e8b0332043c708877b02ee08640fe82631bad06060a4810f005a081c10e8219093e093c193804d13b60e5406580c3072233840c0863905e6131c10d81f70a2906062be824104920c0c0c082f912a207fc1f0841100261ca21cac4a51af6) (ReplayFast.packedGroup 6 0x5340c445e392aa178a31ac27106d518a65dc8d2d18f118761fa83208bc72f8c6968c9c89d30ecc6ac84e88aaf178c2ab46098c7e19a457545e395fa2ba459981b51a59177e0108a928ba71cb478c42818ba6177c14087da8bbf311413f8be28ba7322461b828317650f6631586310c6a0f621c3cb39070e2bba295c52b09ad170e5b58b5f07822d222c2c5d908151306323878b0c8e164a0f9c4af03e613022bbc5d30c1d130625784c08acf00346f0454d9a1e2ad2265ca2307ed0b3e16784ca8a7329c405c8ac88a571c3c1854061973a2e045d08b6f00c22e7a179c1d705e501b603687a489d3152c1d941f383e6115a179c2f30f49135626a81a08997132c2f141bd837a30ba193c4c506c90bce19382f3148d132629f8456836306c43ab44c19b72115a14dc50b053511ce26384cb08550a2e1458c4a837b31ac1418ba0836306c40de441d8b52167c23c857b15b110262a285f315b10fb62398be4837b06f452743db8c6238521bbc85906ed0a461488324870f0a2c5ad4381903e2baa073c0e707021dd41c2885487030e041c3876c877f32641418c3a87072f145df83bf17790dae31e868285ab155c5da42919a8e18ea139c17b0a71015602b83e900a906062bf824c826304c434d41778c6a18a42dd410d81ca227a07ac30501c6382a073c77710be0e0c42b40e381c6039a02ac055004e256c07a405580aa0d4402a80570736015c09a80550ace05dc1fb895b07fe060429585ad0352043413982ab04472b9c1b58b0c821b043468941818ace20b40bb83ff00ae06042d883f71446355412f81ef108e1fbc28886bd055e088a0c0c567030220b2086c305021a0a44667418182ee0ffc02b8181056e2a9c3f74181860e05dc02a83f700ae04d40868ccf08120b54357417780aa015c061856702ee06040d4847107d906060c0841d0b1a015c09a83db056e170c2b387ef0d5506060bb841d0ace15fc0c086950b5206a42d7847112b62b6477983170536175c76a4181883a04d44a380f70b1a0f6a0bbc1810ace107402b81771059060609a8947049e060220ec72f057a0abc59543ed942220b21edcb4715062d345b18af3061b0cbc0e28e7e819f11840674299846e1c5c11d429185aa102202ac4c900a9032601680c884a70fb45e94055855e0152064c1c11a59015612985670522015402b852b02de1b1c4ab88210b5a15340224055805a094c14c82bd00ae24a44108055056e0c1414885a50b6a131409a8947061a159c12980c91c56286c1ed40c9826a387c19a84e901910f6e07b80f316a90c360168253061a0a6662b8ba1053234b2186c05509820a44237856702de37c415b805710420c14715895b0eba177c23e830d1b550a4609a82530e6e0af42c682910b620f6c5dd8bd515262f1c20e802106161ae46698aa91cc10f6e09a825307b632546468ac708c2071423f87bc87b700b45548d2c8523094c09a8737056e0af44a38057125203dc3fc87a484a7132402a856704a638ac34a81350aee0cec206867884a70f6c1f1829100aa159c02b86c712ae208409a85851e56218470f888103321d64129861d0192211c30487af0f42289a304c4f7046e08ec1768e748b0b015c2b3874c87b7159c2c283da8bbf11bc3ae8be511010f6e02b85df1042159c2ce856702de0f6c37c86fa87b704d41ed89230c1208da2efc34b00a913f66ac857a898b131427e459d925219e2148c055057a0adc18280571c560a442b386790b0b04d42bbce1f105913261a28054861b33ec150429192523cac2bb84c50992069202ac56700aa015c72b859d06c90156157829100aa16140148e5b12b60c3412f8ec9089e1b7443f458585220d9202ac2910ace0d94014805500ae00ec43d874085230d7409a856700ae1d5439b856700ae161414882bd0b620adc2b3813500ae1b1c4ab88210a9a1d54023872915520fdc667887f0d0a1c9c20985df04be07ac6aa42a583320a923aacf110e9b20b40528741919a19e22a6c95b0a9a015a39bc02d18ae31a45d08733838a34b2396c28105162e4a394c4f704bd1c8e4eb870188c23aca2a6cd610a9a2212287cebd1ca6143c50c429180ae0a442b38585919a029441642918b0a0a443808e570e46097c11d87290c1617044e885e7056d1c8e2c2805704be159c11b823b0e4620b2286c2eb0a191ca62fa86388e47365438bc1eb05ed1c062c2836482ef0adc0bb45858b0a015c2b3859d8eba1fbc4164585826a015c41082911bae03dc2ce87a485772304432412b82563bf4747429180ae02cc09a8f110576395c2c282910ace19e2148c02d195e2f4c5688ca905220cba2c2c5850577159c02b81351e2205bc01682bb0b3a1edc3d887b5106a0e041f6cd2d19250aee1f6879505751bee01682bd055e073c20746e986f20ddc70f817502fe03ea274c4e905411b7621382748b0b395c2c283ed05770aec423421d9a66087231fc0230c7d0c5e18283168d570fbc3ac425384a61e1a353c3b70dad1a56228844d095519de1dd87ef10a519a60108a768c7f007c53e436f807e0dba31cc62b0c4216ea304c66906c910fe21f81888bd70bbc32b45df8ef21d644158dc88b7b11dc6bd45a791f218b44e74599939e23e20e7c1cf19b9094e3bc82530efd162e2858da68b0b1f843ca456780c6015a2abcb3d04fe2c6229cc17302c1))) (q (ReplayFast.packedGroup 6 0xae409580eb199e07fe1fd86d682570ae4357812b0df223fa0a9c4f702520bdc06e822d046200c41ba804d06ae07fc001826b0b1a0ad40a9829598e220642e18381057e161c2af8b43061a32920a9c95702a509ae17b882112ae1b1c15c82a7137a0b5c71f8297119a195c03f83ba8257281c15c40dd81ba057409440dd86ea0d5c094823112ae08b4018804d000613dc17b80ef074e0b5c6d080dd0c5a166415c412980620dd4026835703fe000c095808b1aae04a40508e3f02c23a3c06f82d30c5618b42ed82c6825700c41ba804b009a0d5c0ff84f706fa0c1415a807f01e60dac14a831706de04ac135853b1c7e10fc32b437d809603cc1b5831701e60dac63882bf070d0dd60ff8c2686df08cc261850080eb261437a867d0baa398438387090ce21a3c327807514ed0cc62be861282a70b5c0ab85a68297054c0a58498858f123c47c41ff86ae00c4198822d1aaa090c01d8e0d02fe09143188003058e0bac0ff82b5064209bc6fa887f082e39320ffc2b9054207fc1ef824e858f0d5c0188331045a3554121803b1c1a05f4122862d046206b427b820705ee0b5c1b782b518e20b1a1b7c331045a091427b82f70a220ae474688f8866300c41988025045e1cdc6aa8320866300c427b8207046607ac1ab836f1b2a0cc415a832104de252c1b541ff882e07fa1b7cdf506de029446680f30cf20e1a1b7c72506620ad41b74331835a0cc21b7c32104de0daa198cd6712aa18a2190c00d16110c5e03880c50182020444780e2858f0e0415f8d2d16850afe2c3838115fe141c2e142bb88fe28ba08dc0ab06f9037644282f701ba036c15382d6816300e416340038062046c1b78003106e02c441c83750916398c411862d09ee023c14989570816106a08dc00309ee02c415d80310b62046c1ea84750d86062a15dc0b10062000c01f82bb057e1e1430e42bf8062000c02a82bb125602c402684f7011e0d5c36381a50ba2338422982bf011e104c6a382a505d6374433c85d2857f16dc07982bf1a12106a15fc2b505ee18d215dc0310006015405887ef009a13dc08d83d307aa0aec1498e3f0142023c15c82a104ce3a3c20b82f685770ffc0014291877e2eea08dc3fd0f0a3af2058c0310006015401f84f705460144013835705220ad405883f50576207415f822102350aee0518df503d608b47268d67167102c60588c26852300c4001803f00a200341fd83d307aa309c0518df503d633842298f0682ef0c0c1374003800600c40bb831706de18c402a804d007a0f744608003097a00c424584f5062e1e7c4e882b882ef000c01888370a26309a070c1ed0e6d000e018832109ee0154026800306ae00f415882bb0696143a001c321006201541ab804d00060ad40478957007a139427a892902ee0384148886518e2174433c887e8523143c75e8e530662114c1d986d680070c84018805506ae013427b808f007a255c3638291033a233415c800301421eac2b44291811e1b1c02a804d007a013415c86570f520a841dd829119f210143424291807e143c75e8331064a099c14840e181e6397c0cc800301c2188c341432b89b6331427c4325802a02ac34c4321806213dc02a81ad06420c9461385ab060e15ec49c4325925616ec3298c27014608b43a6432186ae00c401f84f7064238640fc85430a8e0c8c19283dd02fe1232190c031007e014401382b906421d9405181eb19461aba190cec114e904ae119812b06d50c5e2458e5285cb009442780110e6d0936052804d0096355415c81ed0499000e4308002858f08fc19542bf8fda1d82051ca3b014502c66a980ad01620c82057c7191b421cda051c6ab08960afa018c0a313621c3c01885b9015e08b418b40af81461c3c01885b909ee11bc10384a90d7a07e405740318146105c05189b109ee028c38782c7046208b418b865309ca00c43ae82f7056e138c153817305c900c618b85dd05ee368461387371dca00c218bc8b1048a309a163c0a30e1e13dc16385af0d7a1bea163c70f09ee11bc25484531c32309c38784f71162081c12281eb1ace02be4aa80ae858b0bdc16282b881470d8c05141b9837206bc52642c5897e0b1413482d6843b39d437440a38e1e028c2dc83fe814702240514217838634b2051c25d09ee1c3c05185af0e81028e044872d045a1c3c2378207058e16d42728c27035a0c1c51d82430d5639341d0817f043a03dc10b80a2858f081c38784f70e5a08b427287550cae11bc15c82c705d60ae432b83170e4e0a54341881d14ea1f94415819507890c5e0ae8694858f11bc17b871d058e09a448c83168e3b06b4357885b042e1c723aac46f1b160912396c0890e1e13dc11981ad0e5a16bc613874d840e07ac6fa8d67074239343148c7f078631d2396c72d0e1e13dc3a0c46f0cb51cb66138df509ee0e84726872c8bf717c42fd8590814730045e98a730146324a10bc5391a5a085c527473798a2090a396c9550e5e32ca38bc5470a923c52387c1db0fe21e9237dc0f311491af620b8f0884bb1e9412e87528d7308bc044463b8c76002212ec25d10291aae51d87191a3e090a146c28d031723b40c582b882c305f40ba81608d3703dc7268b548d2b20741f788fe858b05ec16282a08bdf017c1d640af8bde18a2055c0ab015d1a0e1ec83dc8c7b2f6c1e08be28ba7174c61a463b82aa) (q (ReplayFast.packedGroup 6 0x12c02681d50132216c1fe84350206004c035821f021a057426d410d8dba0a6c23888fe82070ff421a885b046e018c3ce801501ea057c0768d250bd619da076c0630f3a3c34508409980aa0e446da80cb01860184025804d013200541ff84350219026602a81d514460e4472b8357018e097c11b8dcd1b6a018403181ed1a4a0ffc21a872f00c6081c0f281ad01320bbc0cd85e281333c340b9406187360182007c62d0c5e0b2c2a887ef0f22003a032c483058d018602a81d5009a011c03281f71e5623343638e570142018449486530b460264193820c8133018c32986c712520fd47958d55119a127c25285a3081a13a420b83e31042096c04c8957033a18cc21680ed074e03c409887f510222014210812702060bfc0c6878281db38fc075c0ed0a761772030c1f7119a02847958db51cae019402a81d5009601340d680150416018c3ce81e5119a02844108f2b082a08342378ad71c2e162c103848703fe0f841d780eb033636ac66085d51a5a01820ffc4151042255c679840d072e07fa105c1f700c601940f28e570416083e7728232841723340508f2b00c6105456b820c83ef020c02a8569005a023c0fb89290b5a105c02a80c100960674038835f05ea1054079888f0702038c703876e83ef0154060804b033a01c41af82f5011e10540ea80f500c6053c20b819b01e61f2a0cdc4710cb501960ce805500ca066c06080130096018c0fb83070fde180407180e50c62189431684c709ce3c144f285550bba0fea0fbc19b00aa0194009808f00c6187c4f3894513ba079426e892883370154032804d03aa07dc363819d1a863cac009846f1ac6217426185290b163a3c10584870bee066a105c4c3002621746b184bf041d066e229849f03f2066a0fbcf2b1cae082a032c04d1c7e15a403288cc8317007c0d04177845a1834261837b134104ae2d681a281bf0b145ff8ca6815705f405540338062086c1ab803180660ad40188063031608e40fb81990ee6206c0ed85b90b6a373401687df04ae04ac1408d5901be05da11cc03102ba07de0798030806700cc068818b80620234079403386ae00ca07dc18b00f60dca019c03103b6097c03181e5011e373411b803301e6143467f4033931e03ca018c03106c60222018c031005a37343e4403184be076c04780631c0a09ac11b839106fe38443bd89b1092206b40598031093e12942dc82b50b4a16d40fb80fb05e211e4208871109f6131c1a88515014a0afc11c881501ee201c6eb85050c0217542ca8033153108e6388878d0ffe202411c8840857f23fc63886d683ef08dc031842703e207ac3e085150ced03ee11b8e1105ee066467f898f01f60afc23e403180c6381413581db011e26c40f282b905860c0c17682e307c600c439381f685c7023c4d8806303ca0b0c18182ed0f3a08dc187820500261b74171430f811e26c47088063046e1fbc3188eff0542198c186c3ff0dad0c0e17b842703ee0b8a161ccff131e028416142e589161d2a0dfc631037d0b8e35787a680eb08ac03a42d587a21812167c53b059e0eea163c23f00720dc2162c47f09063012161c08b1b2d0b06312862d0c1d054e16181528317062c31e8382837306e452b425184a22caa0c5c18b07050afe05084b8816f175c05b42bb96162db20a4c14919410ace4b089a4854f16b40b742a5889615aa14bc72b0f010a5617187c885271ce4577428d81023842055c17f01da02aa145c643087109ce01687cc82570a042b7812a82ef05dc433426b86a6000a126c4f10005083e009820f040901a61de8af0801f08142708069001d072e5218b3d03962ba2094c267025108c615986b483cf06ec0f3408b81160a920dfc623061d045e2ff811681ab030406a41a388e2149a0cdc1570ade2e420c5c3c30fd1055e0c5815715d20a1c57c418b963e0e7457341738c460f620b0c1610f120a1c1448bb082c31e241458ba082af0a141448b4082a7038c137412b967625c4579412996ba005206ecaef003e29fa06dc35d000501d66d082f680630ae467c885a800700c4001806f83aa0152001c03100aa000c06e84f700ea022c0378e8b09ca08b46aa812b0b560d5c36384fd127101be0cc808b0062012c02684750346252c08080db0026062c1ab89391d2a16ac745840109f9000e06e807509ee04a4118822d05ee000c4ab8d4d1271000e27b807502520bdc27280dd006208b46aa82310006032c0618341072201bc17b830308ea054c2b485ab0b420b044e783f0825303740478128825711d401882b9051a3864182850b02e605fc410824d05260e4432b84fc825301d427b81ad0006081c784812b0b1a03cc0df8128825713dc03a847501ba0a341ab882081bb13dc03a80dd06ae11d40d68003040e04ac11682b10b621684613819b1bea1c641218e4d0a8e05fc12983e101ed04ae06e809500620c8406e835700ea000c27b82b10b62066c4a5827302c20d2c6eb83790d35037601880dd045e0b9461340dd806201d423a84f7064204ac11682f702a60ad45d480dd184d054e23a8d4b03f2150c162412b80620c8427b8f090e4a01d40d68003040e0ac42c682b5175204a616a85570c122eac15d8bac81bb1c64121817d02ad01d60188375009a0d5c00184f7040e04a4118822d01ba054c6ab813d016606b471f812b0b1a0ad414a80748257) (ReplayFast.packedGroup 6 0x4360a7800f184212040868c1f001e21b4610414f801e30840318353018e308c4ed8237197904361af8aa481f72e5c0c08023003e30f455680fb06c2312207dc181172e053c623846117de12040da810d1886146424b87050e062e5c00f8aad004630f40a78c47021a310c01689cb01f506065f7814f188e12045cb81b5021a310c0bbc02d0e0213fa0a7cbef029e298401a8b97036604346218177187a11b4373417792ba2c720a7c14f1cae30f20b1c3210235058601680bf0ccd057e24084d30d12334c3438cc908da06bc016858f182a1252086c10d06ae31220a9c0271989043619f8351187a054c6238359172e2fbc269868b0e0600b42368c41133e1a34338868719c633240d78aad021a09dc668825514c20d9c51f8db5187d054e5f78b97035e053c61e835306aa0cf46248aad1882146c441414f97de2e5c075c1af01d504fe11780a2821b2ab40868b96826300b410b41278ce21972086c8991881015e0078056820f119429540fb86923102078c727199e141206ac4710b5a029c6c840c18c96127c2528576816315842ee40a98c461e6a053c5fd0be615ec26440999a2e3472046c46709a9020e0ec805480d301a4575407d8c9a11c42f884df0a4607ec264407988e20eec65b80a880eb0e4c676407187e606542b9813e80d700b466c406180aa034202dc00f1e56078c75e403d8c7e19a2007ce5700b6015403a81d5007a1e4403580c3009601340658181018e097c11b81f50bba15240a48a23107e003c24f84a51bb207b4103806101ee15fc18281ad00c602cc1c88d5908f21374041813d01f5019611689a080b70544035839100aa075401e849f094a01ac03880cb0186031c030804b009a06b403180b31b6a016c2d6859f0b52019403c8909174611cc12f85dd07e203dc2a381ed014101e62d4859f0b5a129424f81ad00c634b403e847304be17741f8854703da00541e5825080cb01e40328d2d18110196058844508da2ac45f88c5300ba019203cca8d16de2e6c5c0823f0cd5016e0358db500aa075403880c7035a02cc03c809900b602345468b6f173a2e6c5c08021014d023604680b1053e2a8204cc0b300aa06b406380990196030c06a808d016225ac06040b184222ac454d8ab30046120c05840d58196030c02a890901830f2c2b4409981322a345b78b9d1702074c053ce7b090600e43378ec281332c1c046821114f10236235846d18b901e6035805503aa00f403880cb0186012c02681ad016601d404680790302005404c80c115ce0264327868d0f9619c405340c180fa054c2ea40a781ca0bd473b8899132902661e5869d056601f203cc0c700b6004c147814901662b9c31f81a10d1a19c403c8a78811b01540ea804d02ae37445c8407586ae01aa038c0c706ae38da035c03d00aa0754038882104b601ac6da84a500c201d42d6856502a201540d680f7174603ac62c407580aa0754030803d00d601c4410825b009a018c0a88679008a37440de407180aa01c401e808d014e03cc44785a900d6129424f841d00ea1584474891908e6026411a825e80eb01c444780c100aa012c02680630ada13f471d801500ea03540478dac80eb01d417d40a7811a01ac02a806103aa018c33c80a681db2b9c075c02d1a59029e05380c5018201c402285c5079a225450982831301029e031867902c102862be88ea8133023c30582fa80d70fa40538055007a129424f806103aa255c41086c701a606640358099014204e442c80a701a606644ab83f712be0ec4411858506ca1ca420d40a180aa00f44ab88210d8e029c069819900d622040b680a108aa0ec408385b301e603aa050ca190666177204cc4a50b3e16a404c8a190af613142ee40998e2e2162041c237108607c417b406b80aa01340258015014e034c0cc882112ae015401e84a5009601340ea8339129e0cd46a283251be205b41b2806b0b5a03c40bb815680d718942df88c107b900f602a804b009a018c3ce806b1cae00f4009808301320c9419a891906c9026601e80a100d6020c069819900aa0134009806101e20ffc397810316a900f672b806107fe026401e80ed021a2b6c3e4410d8dd6018c0f28e1711622b5c24385f681db026401e806300aa0134025801503ca075406080c501ea03b4100836301ea2b7c0a7820881330184397403d80c21cbc035808f0d8e015402680630096005403081d50132140c01e810d1b9a0bb41658657198216441ff81e8821b02640318055009a012c00a803d03d601ac04786c700c2075470b88b110ba13dc24384891102195c68482cf1872040e0318678807b01540ea850300d6023c4ab804d007a0184248804700c608dc6ae8e171162049c244888107fa3304081873e813301ac04786c700c607940308099021a081411b8e17116213dc6a384870cae0eea093c0631c2e0ffc0fe410d80d6018c0f28df5014a395c19d86a906c9026602a804d00d600f40478063009600540f28099075e043411b8205014a1fbc30089aa821b07942378e170b02178204cc08f00d6018c0f2806100aa06b4248804701660ff40b68099040a08dc45884f71102395c0818c9317a62b4439e8c248207018c769816314550266047806b00c61e7402a81d5014a28446a181e9086e3302035c055018e0d5c12f82371b9a0e446da80cb0186018c3ce81e500c2)))) (q (q (ReplayFast.packedGroup 6 0x3245998a7b0246395c521412395d2048c59f8bdd0d1a19c40918b3f028e2ce457482270cba001423380bb0cce070c574405382822ce424880530396048c59f8519025905060918b3f0a36124402981cb15d2048c59f8143166e12d40a0839f14f5050e064833d166504b657480c91666048c59f834506be2cdc4418a7a80a72ba40648b33025a048c59f8147167214641a2835f166e29ec25a89ff073e1c2c0d68ce300a6050c668414781920d44599414181920d5459940c995fa048c59f846501922cf40dd851b15d2134c43a86888263336c66481e6819304c4521806f019104c60988ae8825b04b40478071025b04b4599802d15d2050459e800f042e290a0a0cae9005a04b43998b32825b018c01687d5025a2ce40918b3f0a362cf40078355148629ec19e8b3704ee2ba2096c06302462cfc016851d0fa9048e0a083571672051c0318363025a048a0a3c36314f60d5c59c80bd005a05043a4414386d22cd20a0c35d16660934064c0c9163d04b600780d08253350c03640c981922ba2091c06b167902be0f580ae82431a4c49a411f860e01b208ec06309e21d2208cc2b505a2069208acd7b0896398a087c465133d01d632a807481af0ad402a403d861200f2069c06301a5026e00788d4810f11c420e406d80da021c048c02d0f92023c038408780da018c01687c9010e0bc41758819100a3a2c20b88130cf202261f782dc810f00b43e48781010e2064176880500da018c40a8415102619240c0408780da018c40a86410f02063416c8087081a2b8c408408780da00b403182d90f02021c1f188150c82063405988130e6a1bcc37886750cf6383c0a381690242157c08a838909a20eb41e3408780da018c40a86410f02063416c8087102e0224409840d0ab22b34408408985b208c2043c06d00c620543208781031a0b6401680b30fbe204c2af808702d2048404486970e7613441f783c7075a10ca044c8150a3a1d42043c6411c1e1a0433f851d0e6217b2038c06304760224119406d84be309c278808707c6024440b8c2700da21143f18753035a097c366881303ee065c03888190c9a2c3c32c853319de0dfc3c084910946127465b880d0f86043c37986ef0de21c7c369867b147a026c2b885730aea0eec0d581588137166c2608287028501c6613806d04be02444228817010e0f8c3a986cd1026065c3f181f70136035c3c0807119823ad43fa40d78ab60644173831b07121bcc30b86190b96172438f85930922148422d85350e160dfc1c78449101a11fc37b409f897614da048c087184e097c27880d70826309c12f806d0bd20dfc1f187530122204c0cb809f10320a2c37886ff01ae025440885cd10263c9429640d7984e01b412f8119013e309c03687530f0217a41bf83e310321dac05c8696813f309c03684a704be13bc36d8de30bd2035c15182b50b620b041bf87f509620bc407e88130e8e1e02043c25f00da309c04f8087103213bc06b409f84be01b4613809f023327a4409410f823e048c40282ed03e5027e40b86470ea6065c217811d184e01b4422825f09e23c8c397809f1d12206437986f10c9a2c3c32c86750e3e19ec29987810232043c4d480b905b2388208ecc2700da211412f837f161e206404fc5e5010e255440b87530122204c0cb8f230e5e1b543c080710fea15d415480fd017e33c2043c0911026097c0368c27010e129c0d38eb70fea0a8c110409184be01b44f48c2680e3179412f8c270c06024416c809f00e2359a048c25f184e02442e7880505d6027c038c4f100e10246409871b0ea6065c6fc40719866099c134825f00e20244094409f860a179440b8c2700da211412f8753102625540cb8f23013e0b646b3812d095e05041bf811d101e16241dd85c70602133c29984a3093a05e204fc7531026065c40b871b0b2d01c661386230caa27141518813184e194440b864d0c4201b41f98819144e1e0409682eb1c46376c0f0809f06fe0e3c038409f8a6a13ac24e84568123024436e407180c601b40d68f230fee3a24377869f0da6203440c87e300e2027c0d58a3c82af00cc15b40d384be02261058089045a0d7400180f302ad022e0b98df107f9022612c89590112034c261800b004e358c045820481a726d41ab800f12b2066426180d304022dca08ac2cd0229082e23a86071342082c007835d0401082e23a86b90c0e2682100c003010507fe0528a1083f7136c34841f7902e191c40941f183e22f5422f8bba83e311842368c9483bb2c140ee41c5838a07c457c41c595f2070c0e281f683e300b40fd835115f20d7446481fd03e229145ad8b03006a02fc08641fd83fa0d7c54341fd95f22dac0fe81b5160507f61a88b5b03fa2d4c5b58af908c223120fec34716da2dac57c81c516d60d445ad851915f211844ea88dd073d07ee6968b4a83ef29140f88b6a83eb06b402a41f195f2015472b8b4b03aa032459841bd8caa26620d7c00f010501f623a807d0bf501a60348af2806300c415e419582660ee20c0c3ef074903ae0758b86829f00dc086c02d0386199a075cbed029e04340758c1a829f053c52f81b3003600d405980490cc21a240ca81811835065600d8035016606cc02486610d12134a0c0c355154a27541a98c22829f297c0d9801b006a02cc02486610d12034401684d30342306c23383611845) (q (ReplayFast.packedGroup 6 0x129c1cc83fe821f19541cc809e820f159c65d401d820200746968a711936323c4818467006e12d40b0810f192100765278bbf17c22f2400e8107006e12d454c8bcf017e043e1a1825282032b6c0808a95149e2efc5f08bc9017237ba080cd2d14e2326c29c814f191d019e2d68067054a0f5a033c067082a129c15840eb838e0ac206ac5ad13ca07943ce80d481b3182c03840b588e206ec2554001800202d204cc5ff0bea0622039c32104e9016604c84e2809f3a2c081403988e2072c22b4001809e000444d803880af006c0d981a0809f0d6401cc07300ae036401c805911c2013c67183570d6e27e447a40d981b221a402b838d07360e640bc4073867e015e01c80eb141e119400080590042015c6a0838b0d6e27bc371810f130601cc080410f80b200e40758a0f08ca0e2c4f7810f00ae00046158549025615fc50685a9044216a456c8409037623a2095c0eb141e016401c802104b23502087c059007203ac50780571a9226b4114810f1306152448f8e6d0e662832087c0571a9226b413f891e82031d3c50240eb81d6040450240eb80ae181c23a80010a8e39540878965080a03ac5064101825626b402b8101130600e41de8a091cce015c2d88279132d04ae7728000821f00e422f805906960e2c4f740eb9232064201cc0eb00722362075c351000200e602b80391ce6272201cc05900ae39cc0758039122503ae2128421083e20c420688328073043c1038057007239cc1b689c301d6007c30d842502d6059c30a846711f60cb43688673099a3942087c425083e00b43e9838d0fa103ae1ab89d88073015c01c8e73137d00e601c89c9021e28340758310821f395c43e822501d71b14367804f029900e6075803902561b24347810f04c62762095c1451299043e075810f10ee01bc4c8891308ce00b412a410f81d62f74489403981d6274c18886c50d9e013c4e180390682276201cc9d308b6244c00f822700722532075ce7300ad016602b889100b239cc453405980b2224402b83bd115e395406cc41301e501ce2a080d90755016645688b3005a084c45d805700e604ac45b851b00b20cfc4554073915a108420f843b0822210202bc0eb00e6095c1ac833f117622ac25a88fb19c61c2c4488073112e01cc12b88bb00ae1b7c77288a081d701cc02b88ad01d6281452d800081d70f041af89c880e701cc02b8257141e03ac502891f026e043c4f74137884a04da087c283021d03ae1e089c901d605361a289ee81d7109409b891e80e701cc134805701d60d440a6833f138505362128913026f118c113845881d7118c1e1833f0db101ce02b826908c60d441408073084a0cfc4e1802d065901ce140805704d2118c21283c100e60cfc075826a80e710ec09b814d08321094210841f067e0e4420889f30ee21e3c039832c829b10ec20f884c828b1094211886e81d70a0421d81371b260f3c1e880eb02a6009c0aa814d028a069c02840eb84d20cfc02b8463084a00b4196887913c603ac48d4137884a108420f813710a90a062af805684d7230c4708227065909a612b826906a22762134c25700ae09a41e18a2484d3015c23482570842107c1c583c113fa287c21d84031081098e36286cf0682013c4e1425786ba095c131805708d20e2c1b1821284c70d2c1ab89ee84b31afc347832f123d095e1ab89c884ab07040c5421386ae22b2087c7c51305015e49d8057146228541a989df06b60d0445e8a0108da0e2a02cc8fb199a043a02bc93b042622f402c89df00ae060c0d98966844b10942118e9684272854112868719c623ec109422580ae006c23381b5805a339202cc059117a0d5450a405980ae285419e82771401015e4458059145a06d44ef8255035a015a0dac3511429016650a805906a2277a02cc7b900b23aea01cc47f084a108c0da803903421acc18c4059942a01641aa89de80b3285402c82138686280202cc025142a031c02c8425084212d419486d10d1e07d43274059842608944ba8059137109560118465142a060c45e834314020c2c36588fa81d700b401184250846070c01b81a10d660c4a02ec05d00be03aa128c03702c1053e233814e8007000c11d409f908a027a030c08f00c105be031800f006605ba0e3c64d038d055e17681eb0c21047e08f81568233047c08c4145823e0512018c11f006101f608f807c8297047c0a540a7823e029a06ac11f01a901e608f80788067047c019412b823e04aa11fc11f05a908e608f82ce846b047c31d41c7823e071a118c11f0dc9021e08f808681c7047c071422f823e1f72110c11f0989087e08f83b48437047c10f4211823e0bba08bc11f022d06fe08f81be8417047c1e441a5823e0692102c11f0799068e08f81a28403047c1d441f7823e098a0f9c11f0c65079e08f862683c3047c2a541cb823e15ea0ddc11f0a7d06ae08f853c81cb047c07241a7823e12620ccc11f08f9065e08f8d308323047c215418d823e0f2a0c4c11f0775060608f818882f338c41d041738016004c6fb40e1801603820b4c5630ac207fa07ac0a51bd603d40f6856903ad0566427823281c3004c0704147808a231c1494143805a1d5c207414189de390408f84ef0c9a0be4299400d801a099c276412d8a123c2a091c1ad00aa1fc2064c11f08de16a42cf849f0c6623a43ee405381922ccc1af8053167a) (ReplayFast.packedGroup 6 0x32c06180e5047e06540c040bd946a016c01e80ab1af6113422581150176037405e842d033a19e41a28f10817b069406683f50a9d016e51a80bb007a02ac00b80bd1cb602fc01f805100b60d4406e8679068a2862073c39505f600a205fc03d015628d472b80bd1cb618e4073857d017d039e01e80ab146a395c05e8e5b0c7203ac05fc18906a2194c05f8a35007a02ac05e8e5b0176395c00b80dd019a058c07680e681d702f405d8a35002e188c11880eb01ba03d4440859c81eb28d405e8623064208c2076c55f03f903ae19080d70196030c02a804b01ca086c0998200819b220408140bf946a00f40558e571cb61f642be88e508220eca05ec03d015628d472b8e5b13a102ee01e80ab146a395c6bd847706a214d2055c63f15d501d6397833101ed019e2bf8da680bb063444d85690199015e00381bc80930ddc1bc85470a9202aa014c0291cae26d41a8835f111214d4016823b0fa900de03382a6806b03cc02f40198562027a002c25f0032001462c40198032073c5d182071a5900160028a6503d235ea00cc00514ca006472b8c58803300b41848208800b0124002835518ce0d241b08c6118de12d410a8ba2800b00145d1801908da0d7462c4019808e00142a6802d17462ad400c81b50d1a19c45d1889906963182002c02d17462ad401a8c6d008e31bc0248037035a0d440028c668093011c0a1403597ea1204016803518de116c4fa87090d1e015c5d140359746011c01a8461021a057c03a854c806f33dc53280bb07da317c01b8ba3003606c405f82510092110c233866518de1b0402e40bb933a12ec6378a65017602f463040bb867a319c0318a65017606c43a140bd84ee2e8a05ac451089a021204dc43701e9021e082828c810b12b400384a880ef387c10e40118b720042035c00700aa0bca008c06b010a001c15b825f010a01ac24d84a10a1206642ec85a50a62087c328807703da004203bc4bb00ee197a042c06b0942126c2848245010e209c3cc81ef04bd01ae2848be70ca2026a02fc05f164e02141a88b2080bf021459088cb010a2c841bf806b00be29040428e571641017e573805f165a011c0428b21038602d42338b2f068e2c9445a83691646075c25d83ec816b070c0168085164223145928347000a2cba02fc08516420dfc248805e810b021459780b514822b9c0fa834c810b00b405e8a41010a03aa05ac309016a2b9a05ec055035a02f40768b2081d734b457340bd86a6395c035c05f148207d45968b270a3e01ac075853502020d2405e8a7882032cbc22d8b270a3e00b459289cb0e1a334c5018afa817b02f43b340eb965a2c9c28f802d06c229e405e811d0ecd01ae59680b300d62cbc1b080d314f22c1c3588ae680d7018c593806b011e29e428f8ae703a605dc223839e80bf2cb4593851f008e02fc02f853500d638143b3405f965a2c9c05f81d10a3e00b41b0834714f22c9402f86ad0cda1a8413040b5805a085c590409f8abe071204dc3571b0d02662d080990ac2158c6a840858386073457340058176119c0c586670d1a0014093407786b208da03ac36118b1017618a8369068e3182019c00703b500861ac8075001e018c010816f1ae500860078e11006616e4010825b02a1008603b80330b7201d41a8800f016600b40108c5d14d22ae4232833f0bde3192010c25f006616e4010806d001e263c0798a78804301dc01985b906a2008419f800f14c6315413b8b9a804300b403b80b30042017475786730e26157c4e6405d804201dc231802d016637a412f8391006616e4242800f00c60cfc02e84c70a2a263c0798b2480ef0d5c01985b900ea0d4400780b318b631cc55b846900ee017c19f8c6280ef00b45338ab7075a316a019c063001e01d409c8033035212143ad8e1106a218c408f80770542093c3d586dd04bd01de03a800f090a018c019811f03521d6c70886310542262401684270f9101d600780630c5a189405a8af51e0100466dd82390431001e04d84a70e5e01dc04284bb0caa01d4008800b0732001c10640118136004404f84bb094e0e6420b88e706561be204dc4a7013e004425d8077010a06b407984190275007611b801d047502164ae801080ef021403b8010810b0044031815b020d01e619086e10235007617b81eb00d90046253810f108a128c24e809f097606b400e852f00f232dc0c4835100f21cbc075838f00c60d6420881bf00220c84191810080f314bc397802d0a2e068c1ac835102921b5c0f0845709660f9426b87130d1e01e43278af280f32b244ea8bbe803b00746fa806c803b129c08780630e5e127404f8079063e021400e8e5711521d4a00ec49d00f20c7c253810f0e5e00b404f84bb0a2e06b400e84bb094e239c087872f005a027c037820900da1bf46604085894e043c397802d0946027c25d80630a2e06b4482801d1a0e01bc012809b1982082203cc4a70976239c087872f108a00b4251849d013e018c0d6810b00f205140a5845716aa233c04a80850126067c3098daf080e07da0a2c8e702161cbc0a2814b8aa623fa0a2c02d00c6145c22b84b3028a233c11b81ef00d905166588bd3073e2b4209dc2b1026e09cc2ae8c9d15ba32e40c18be2826f057411d412b859204ea03cc4a3094e01e43268964813f129c1ff812b094e195404f40ef804e38340a580ee8257))) (q (ReplayFast.packedGroup 6 0x540eb400d80560a8c1ab8017001a330401c82aa801b0d5c00b80a900560a8c1cd800d0c96132c2df400d86ae005c054802b083203cc151825f06a20e6c00a8037053a0c340068726802f00ac00b825f19820a8c157809b083203cc1a8839b003a160c2c483f90d4e093c705401d80fe084200bc5f900560a8c1cd80210bce08441558e650af217042528016801b2714006801c8057372c20c8357002a00bc16c80350062018c40a8649023e15fc108802b07c61d143c0402f883200d412f801506ae1064018802f01e6016201bc109010d00be17680b6800b216c002402180422a9a015c02113a100961a28cac803f3b940088e73009e174a00ec08100e1006e0088aa91cae06e2009c0030d210046009806d002212246fa80410646010c11a8b428027097c6d1801104be007c00988d7007a315c051822d0039004e00f8c9500262b1c11e82031775004e008802b0496097c017822b18ea2eec00f81eb192a004409f88d7004a06b464b845b005a29bc00d80130d12334c24b81ad088e1c54046402f8022028c00f4025802204d43db81d114dd007e5a1825f003e009411d8c7502b6000c5dd827f074e30ea012cbbb003e004412f802506ca08dc1728e75084e0b2c61d827b0522315c1058d48804b007c64b825f0456307464a802f17f9007e01e801f002200ac0ef803f1c1a2d0a00fcc95002200b409a8a6f17fa048c3db88d7007a315c01d8bba803b31d41428bba802301b4008801d177608f4015825f0096315c00f802506421cdc115828518e9007e62b8a6f0222324c62b81df006e007c64c404b835a323401e8c9708ce0144537804b0025014601e8c8d00de325446b8bcb17f9007e1448bba80232eec0088c5703821e92008c05514de00f464b8c8d1776119c009868919a63a9c64a802b057a004412e401d97762b1c00e801f035a070c02a8a6e803f00f464b823d191a012c4ea401d803a2eec62b81c1158e00ac00f8a6f01721d0a00fc055003b2eec62b801f191a07640e0823d005a00740d0804b8d0e332451f8bfc803b119c235801c805700ac214800f03b2012c21480c5003e00b45dd802b035a003c64a845d0d161a8c059803d11ae0982025c3e9025100ae030825e803b32640158c96802b005400e401783fe01b200ac35104be01b402a801701a6003c23d839b0096013406180cb03de07b40ff801500ba038c07280510aaa022c36b4051818618b4124401780a20ac400b8055001e16c40ec401780aa007402d804d0186032c0f380c7002e003c028835106ae1d7c2c6804b035a02cc1cd802d00da097c14c81ed027a104c0cb80751a76037c03480cf1a5a01ec565405b80a2048202cc29700a5014606580c3018e106410280d90c160a5402940278b5e02d42388085090a009c0fc4037806e001c06a4049902a0e143a9403d897600f406d8ee6807b034c00e40198bca006201cc64b01821ff2015c02b08e2001c028819b0b3e16a42d681f311b600e402485dd0a8a016c1ab800700ca016401e800700da37d4726829280b700ac0eb4059882e110417b817105ad012600380510336003c57a4039800e11c4028819b0b3e16a411781f3093e00e4024800f00423812024c05b000e01440cd85a90b3e07cc01588db00920e847268c388093001c028819b0b52167c0f9847111b6012421880f300b10126015800708e201440cd859f0b5208bc0f988db00f201f4024823306ae01da024c35b012a0d3c04980f3009101f60b681d680f317742a385450b52127c01c85ad08e20b844468683063a144c0bd81d705a61c840ac405b80a2105c71880599e12014a028c00700fa13dc064402b800e16bc03e802a809f000c6e8403d864203ba01dc1c90036124c3918687055a3c4a019c24307b60912002c3fd0009008e11181c50512008a017c4b70a4204c4385402b8b5e066a009c01b03690036009800c804f11c4053402384fa2b92004c009000607ea00ecd5500d9000e017825f005604dc001400b80222702001c00304be00ac00e400384be00ac11b823b0006008c005864d05da009c0968058804f000c0138033057a00ea017c03b005e093412f4023807a008c0038003800603ca011c023007b0adc01dc02705e5000e001825f004e0974014c98f00d9000e12f8027005e00ac014800303ad00a60158029026e097a014c25f045a097c015820e8047009c0ed401f8052008c00f8ac68053177c5dd4017946a00f405580171cae020a00bc017007a0d440554017805200ec05d803d015628d472b801701ba396c6bd89d10896013c03c89291432033419a892b09f2394a027c9d10cf230a40ba824900d900a601e80ab146a16f401d8017007a02ac51a80291a0e1b84050805106420fdc20b8415081a10f4073812b034d00a601e80ab06a2037451a803d015601542db85b1007602ec06b80171af616f4225844d00b600a420a819d082e039c2168241023208ea014ca35007a02ac6bd844f0b7a037405981f5009e106c05e860f005237342eb82de817b037451a803d0156097c2f28e57040e0bb413886f50576147c26c87130d4a098202dc411082610340738679025e08ea01dca3500aa28d402d803d015635ec22781150b6202ec72b8017017a0c8402883b7077200ec0f1835101ba18dc72640bd946a00f4055805b1af6113c00b804b017a) (q (ReplayFast.packedGroup 5 0x4002806d00060af401e800a80070004002800302461e92001c06b000300043fa8003102e15d440a86450ea6064c07e812480073b9c12e806d0006001c01e800903d6090c00882368013000412e806d1bea001c1518805003e20643fa880d003a1e046b380490abe02240b286ba800f09740ec800380da3b9c12e84a500021fd40038003015e20146ff82650012054412e81ad005a25746168d2d171d002600087f504ca0974013801f01f6157c40c400784ba00040038027003e027c40c40078002054402f40019dce09740368df501c2149440680490002294415a879100ce37b400181dd0bba12942a483a31b260112000c0010832206440b875307d6203c357804f003100060368ee704ba14946fa87530f02001c4028013052e3c8c00080ff101e1abc00480170036076a009c79d09221e040038753031e205440b864504ba004c511880f03ae011c79186ec802720140368df50ea60a8c00a80ff101e1abc078809704e9001e773806d04ba03840f58243048a00cc6f580ad1d1a099c01e82fd00261b744aa80071e02071200fc419007a0014773806d05fa0a8c3c0801d8ea6201400a80fd0fe9006e0028ee700da006c00e81570c96076425280b11b6a0e8c01184150e4e379433c84f3028d007600284191dce01b401e82b506420bf40ea826f052e014c04c86f50576146c40a401b800a00740ea801a803b10640028ee700da07643ce84f705fa0a5c00e811700a5007627b82fd00e6008a00dc8151dce13dc20a83a116ad00460568007909e076a002c25f09e201b42848173000e05044e0853500ae390468e800501f2044c10c8245002607ac39380171c060d446a481ab0dad00160368509000e05044e080571c82347429a837f198201b415c8005003600440c2401b848e07ac0be817f0146367a008c2b90ec600443fa809d102d005616d80008023202c07487f2801f023c00680d1001a0054008835d001e003400a8011003602cc103801d15aa2f5c65a8461117e009200ec00f001a0054008801b0166081c1a2801d15a62f5419b8caa803b003400a8011068a007c06e800f0166081c22d801d15262f3472e826c803b003400a8011068a007c06e801b040e11743458703003a2d84567401d840e003400a801b003e004422d8345016622fc5a84015802a07d400a800d00aa0134047800f0612081c00e81af007a0f9c41182e900d90076006830903e202cc6968a9317aa2f1c0c3847f171206dc0698e5c802b023c068800d801a0054014825e802f0bdc6b38052801b01b41ab825f07d20a64036800d02d2003400b82bd004e00540ed401784be1964079805f055e) (ReplayFast.packedGroup 0 0x4048800100da097c052800d1bea090c001822b1199000e081800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23444 : (runProg 6 (evenMask 217) (s23444,get4 s23444 0) p23444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h76 h82 h83 h88 h90 h96 h100 h102 h106 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4513 u32 32) u36 36) u96 96) u100 100)
  have u81 := (R (R (R (R Z4514 u32 32) u36 36) u96 96) u100 100)
  have u33 := (R (R (R (R Z4515 u32 32) u36 36) u96 96) u100 100)
  have u97 := (R (R (R (R Z4516 u32 32) u36 36) u96 96) u100 100)
  have u12 := (R (R (R (R (R Z5002 u32 32) u36 36) u76 76) u96 96) u100 100)
  have u42 := (R (R (R (R (R Z5710 u32 32) u36 36) u96 96) u100 100) u106 106)
  have u10 := (R u42 (R u26 (R u12 Z475 12) 26) 42)
  have good : Claims4 f s23444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5616 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u81 81),Z6627,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2318 u46 46),(R Z7378 u83 83),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u110 Z3217 110)⟩,⟨⟨Z276,Z6007,Z276,Z276⟩,⟨(R u26 Z1295 26),(R Z6895 u10 10),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2598 49),Z7715,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨(R u15 Z524 15),(R (R Z6172 u82 82) u83 83),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7062 u10 10) u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2826 63),Z3793⟩,⟨⟨(R u79 Z752 79),Z6422,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2038,(R Z7190 u82 82),Z2038,Z2038⟩,(R u127 Z3056 127),(R (R (R (R Z5138 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5743 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1092 24),Z6672,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7465,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),Z6059,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1393 u83 83),Z6934,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2684,Z7768,Z2684,Z2684⟩,Z3546⟩,⟨⟨(R u15 Z620 15),(R Z6208 u82 82),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7108 u10 10),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2880,Z3861⟩,⟨⟨(R Z887 u17 17),Z6484,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R Z2081 u100 100),(R Z7231 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3101,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5779 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R Z6736 u10 10),Z1155,Z1155⟩,⟨Z2505,Z7611,Z2505,Z2505⟩,(R u63 Z3266 63)⟩,⟨⟨Z380,(R (R Z6102 u10 10) u82 82),Z380,Z380⟩,⟨Z1470,Z6985,Z1470,Z1470⟩,(R u113 Z2732 113),Z3642⟩,⟨⟨(R (R Z693 u10 10) u46 46),(R Z6242 u83 83),(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨(R u102 Z1953 102),(R Z7127 u10 10),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u49 Z2932 49),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u24 Z981 24),Z6538,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u42 Z2144 42),(R Z7254 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3121,(R (R Z5316 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5882 u10 10),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u24 Z1208 24) u32 32),Z6817,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u49 Z2545 49),Z7662,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3326⟩,⟨⟨(R u65 Z441 65),(R Z6139 u10 10),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z7036,Z1510,Z1510⟩,(R u102 Z2782 102),Z3696⟩,⟨⟨Z718,(R Z6286 u83 83),Z718,Z718⟩,⟨(R u102 Z1969 102),(R Z7162 u10 10),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2992,(R (R Z4858 u32 32) u96 96)⟩,⟨⟨Z1023,Z6568,Z1023,Z1023⟩,⟨Z2241,(R Z7285 u82 82),Z2241,Z2241⟩,(R u127 Z3166 127),Z5451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5668 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1077 24),Z6635,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2339,Z7424,Z2339,Z2339⟩,Z3221⟩,⟨⟨(R u102 Z286 102),Z6023,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1303 26),(R (R Z6901 u82 82) u83 83),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2623 113),Z7726,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3489⟩,⟨⟨(R u79 Z555 79),(R Z6186 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,(R Z7080 u10 10),Z1712,Z1712⟩,(R u127 Z2841 127),Z3800⟩,⟨⟨(R u79 Z757 79),Z6444,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7195 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3063 127),(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5750 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,Z6688,Z1096,Z1096⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7482,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z340 79),Z6064,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1398 26),Z6944,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2694 u100 100),Z7798,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3572⟩,⟨⟨(R u79 Z645 79),(R Z6214 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7112 u10 10),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2896,Z3873⟩,⟨⟨(R Z940 u17 17),Z6494,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2102,(R Z7237 u82 82),Z2102,Z2102⟩,Z3108,(R (R Z5264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5783 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z6752 u82 82),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7632,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z394,(R (R Z6108 u10 10) u83 83),Z394,Z394⟩,⟨Z1481,Z6996,Z1481,Z1481⟩,(R u113 Z2743 113),Z3651⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R Z6250 u83 83),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R u102 Z1957 102),(R Z7134 u10 10),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u113 Z2947 113),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨Z985,Z6543,Z985,Z985⟩,⟨Z2189,(R Z7260 u82 82),Z2189,Z2189⟩,(R u63 Z3125 63),(R (R (R (R Z5363 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5959 u10 10),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,Z6828,Z1274,Z1274⟩,⟨(R u49 Z2549 49),Z7670,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R u65 Z450 65),(R Z6146 u10 10),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1520,(R (R Z7042 u10 10) u82 82),Z1520,Z1520⟩,(R u102 Z2791 102),Z3718⟩,⟨⟨(R u15 Z731 15),(R Z6292 u83 83),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,(R Z7170 u10 10),Z1978,Z1978⟩,(R (R Z3014 u90 90) u106 106),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R Z1048 u17 17),Z6591,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u12 Z2249 12),(R Z7292 u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3198 u46 46),(R (R Z5461 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5712 u32 32) u36 36) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z6648,Z1082,Z1082⟩,⟨(R u110 (R u102 Z2382 102) 110),Z7435,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,(R u63 Z3232 63)⟩,⟨⟨Z290,(R Z6031 u10 10),Z290,Z290⟩,⟨Z1343,(R Z6908 u82 82),Z1343,Z1343⟩,⟨Z2647,Z7743,Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u12 Z585 12),(R Z6194 u82 82),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7097 u10 10),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u127 Z2850 127),Z3816⟩,⟨⟨(R u15 Z762 15),Z6455,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z2060 102),(R Z7216 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3085,Z5193⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5763 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1122,Z6711,Z1122,Z1122⟩,⟨(R Z2475 u46 46),Z7573,(R Z2475 u46 46),(R Z2475 u46 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z346 79),Z6080,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1409 26),Z6972,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2699 u100 100),Z7825,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3595⟩,⟨⟨(R u79 Z656 79),(R Z6224 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1899 102),(R Z7117 u10 10),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2906,Z3878⟩,⟨⟨Z972,Z6514,Z972,Z972⟩,⟨Z2125,(R Z7241 u82 82),Z2125,Z2125⟩,Z3113,(R (R Z5269 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5788 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1188 24),(R Z6761 u82 82),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u113 Z2530 113),Z7642,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z402 u88 88),(R Z6124 u10 10),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1494,Z7017,Z1494,Z1494⟩,Z2764,Z3670⟩,⟨⟨Z708,(R Z6260 u83 83),Z708,Z708⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z7145 u10 10),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u113 Z2956 113),Z4836⟩,⟨⟨(R u24 Z989 24),Z6558,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2219,(R Z7270 u82 82),Z2219,Z2219⟩,(R u63 Z3140 63),(R (R Z5374 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5968 u83 83),Z247,Z247⟩,⟨(R (R Z1283 u81 81) u90 90),Z6843,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2569 113),Z7681,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3378⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6159 u10 10),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1546,(R (R Z7047 u10 10) u82 82),Z1546,Z1546⟩,(R u102 Z2795 102),Z3759⟩,⟨⟨(R u79 Z742 79),Z6311,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R (R Z7177 u82 82) u83 83),Z2015,Z2015⟩,Z3018,Z4894⟩,⟨⟨Z1057,Z6604,Z1057,Z1057⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z7333 u83 83),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3208,Z5486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5716 u32 32) u36 36) u96 96) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1088 24),Z6655,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z7442,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u63 Z3238 63)⟩,⟨⟨Z300,(R Z6036 u82 82),Z300,Z300⟩,⟨(R Z1388 u83 83),(R Z6915 u82 82),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R Z2671 u36 36),Z7753,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3506⟩,⟨⟨(R u12 (R Z589 u10 10) 12),(R Z6200 u82 82),(R u12 (R Z589 u10 10) 12),(R u12 (R Z589 u10 10) 12)⟩,⟨(R Z1791 u33 33),(R Z7104 u10 10),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2871,Z3830⟩,⟨⟨(R u79 Z786 79),Z6470,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2070 102),(R Z7227 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3095,Z5205⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5774 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1126 u88 88),Z6726,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2479,Z7587,Z2479,Z2479⟩,(R u127 Z3261 127)⟩,⟨⟨(R u24 Z365 24),Z6092,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6981,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2717 49),Z7848,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3633⟩,⟨⟨(R u79 Z660 79),(R Z6230 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1913,(R Z7121 u10 10),Z1913,Z1913⟩,(R Z2910 u88 88),Z3885⟩,⟨⟨(R u24 Z976 24),Z6531,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7247 u82 82),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3117,(R (R Z5275 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5857,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1195 24),(R Z6774 u83 83),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2541,Z7647,Z2541,Z2541⟩,Z3317⟩,⟨⟨(R u1 Z426 1),(R Z6131 u10 10),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,Z7026,Z1500,Z1500⟩,(R Z2777 u38 38),Z3689⟩,⟨⟨Z714,(R Z6272 u83 83),Z714,Z714⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z7156 u10 10),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u42 Z2977 42),(R (R Z4854 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1018 u82 82) u83 83) u88 88),Z6563,(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2236,(R Z7277 u82 82),Z2236,Z2236⟩,(R u127 Z3162 127),Z5409⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5999,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1289 26),(R Z6889 u10 10),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2575 113),Z7696,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3451⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z6166 u10 10),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1550 u96 96),(R (R Z7052 u10 10) u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z2801,Z3763⟩,⟨⟨(R u79 Z746 79),Z6404,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2025,(R (R Z7183 u82 82) u83 83),Z2025,Z2025⟩,(R u127 Z3045 127),(R (R Z5062 u32 32) u96 96)⟩,⟨⟨Z1064,Z6612,Z1064,Z1064⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z7351 u83 83),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u110 Z3213 110),(R (R Z5605 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5650,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u81 81),Z6628,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u110 Z2326 110),(R Z7380 u83 83),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3218⟩,⟨⟨(R u102 Z277 102),Z6008,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1297 26),(R Z6896 u10 10),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2610 49),Z7716,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3460⟩,⟨⟨(R u15 Z531 15),(R Z6176 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7067 u10 10) u83 83),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2834 127),Z3794⟩,⟨⟨(R u79 Z753 79),Z6423,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,(R Z7191 u82 82),Z2039,Z2039⟩,(R u127 Z3057 127),(R (R Z5142 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5747 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z6680,Z1093,Z1093⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7466,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z331 79),Z6060,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,Z6935,Z1394,Z1394⟩,⟨Z2686,Z7777,Z2686,Z2686⟩,Z3547⟩,⟨⟨(R u15 Z621 15),(R Z6210 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7109 u10 10),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2886,Z3863⟩,⟨⟨Z922,Z6488,Z922,Z922⟩,⟨Z2083,(R Z7233 u82 82),Z2083,Z2083⟩,Z3105,(R (R Z5237 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5780 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z6737 u10 10),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u49 Z2509 49),Z7617,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z386,(R (R Z6103 u10 10) u82 82),Z386,Z386⟩,⟨Z1478,Z6989,Z1478,Z1478⟩,(R u113 Z2733 113),Z3644⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z6244 u83 83),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u102 Z1954 102),(R Z7130 u10 10),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u113 Z2940 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u24 Z982 24),Z6539,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u42 Z2150 42),(R Z7255 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3122,(R (R Z5317 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5943,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,Z6819,Z1235,Z1235⟩,⟨(R u49 Z2546 49),Z7665,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3328⟩,⟨⟨(R u65 Z446 65),(R Z6140 u10 10),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1517 26),(R (R Z7038 u10 10) u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2783,Z3697⟩,⟨⟨(R u15 Z726 15),(R Z6288 u83 83),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z7164 u10 10),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,Z3002,(R (R Z4860 u36 36) u100 100)⟩,⟨⟨Z1027,Z6571,Z1027,Z1027⟩,⟨Z2242,(R Z7286 u82 82),Z2242,Z2242⟩,Z3175,(R (R (R (R Z5454 u32 32) u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5670 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1078 24),Z6636,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2347,Z7429,Z2347,Z2347⟩,(R u110 Z3222 110)⟩,⟨⟨Z287,Z6027,Z287,Z287⟩,⟨(R u26 Z1306 26),(R Z6902 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2632 113),Z7730,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3491⟩,⟨⟨(R u79 Z556 79),(R Z6188 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z7081 u10 10),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u127 Z2846 127),Z3810⟩,⟨⟨Z758,Z6448,Z758,Z758⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7197 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3068,(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5751 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z6703,Z1110,Z1110⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7567,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z341 79),Z6071,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1402 12),Z6969,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2696 u100 100),Z7800,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3579⟩,⟨⟨(R u79 Z646 79),(R Z6215 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7113 u10 10),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2897,Z3874⟩,⟨⟨(R Z941 u17 17),Z6495,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2109 u33 33),(R Z7238 u82 82),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3110,(R (R Z5265 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R Z5784 u36 36) u100 100),Z173,Z173⟩,⟨(R u24 Z1183 24),(R Z6753 u82 82),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u113 Z2525 113),Z7636,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z397,(R Z6112 u10 10),Z397,Z397⟩,⟨Z1482,Z6998,Z1482,Z1482⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨Z703,(R Z6252 u83 83),Z703,Z703⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z7136 u10 10),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u113 Z2952 113),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨Z986,Z6544,Z986,Z986⟩,⟨Z2191,(R Z7263 u82 82),Z2191,Z2191⟩,(R u63 Z3126 63),(R (R Z5370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5960 u10 10),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,Z6837,Z1277,Z1277⟩,⟨(R u49 Z2550 49),Z7672,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3372⟩,⟨⟨(R u65 Z452 65),(R Z6148 u10 10),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1534,(R (R Z7043 u10 10) u82 82),Z1534,Z1534⟩,Z2792,Z3735⟩,⟨⟨(R u15 Z734 15),Z6302,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2002,(R Z7171 u10 10),Z2002,Z2002⟩,(R (R Z3015 u90 90) u106 106),Z4880⟩,⟨⟨Z1051,Z6595,Z1051,Z1051⟩,⟨(R u12 Z2252 12),(R Z7296 u83 83),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R Z3200 u46 46),(R (R Z5462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5713 u32 32) u36 36) u96 96) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,Z6650,Z1083,Z1083⟩,⟨(R u110 (R u102 Z2383 102) 110),Z7436,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u102 Z292 102),(R Z6032 u10 10),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1364,(R Z6910 u82 82),Z1364,Z1364⟩,⟨(R Z2668 u36 36),Z7749,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3500⟩,⟨⟨(R u12 (R Z586 u10 10) 12),(R Z6195 u82 82),(R u12 (R Z586 u10 10) 12),(R u12 (R Z586 u10 10) 12)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7098 u10 10),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u127 Z2852 127),Z3817⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6456,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2064,(R Z7220 u82 82),Z2064,Z2064⟩,Z3092,(R (R Z5197 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5764 u36 36) u100 100),Z88,Z88⟩,⟨(R (R Z1123 u82 82) u88 88),Z6712,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2476 u46 46),Z7577,(R Z2476 u46 46),(R Z2476 u46 46)⟩,(R u127 Z3258 127)⟩,⟨⟨Z353,Z6083,Z353,Z353⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6973,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨Z2700,Z7826,Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u79 Z657 79),(R Z6226 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1900 102),(R Z7118 u10 10),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2907 u88 88),Z3879⟩,⟨⟨Z973,Z6516,Z973,Z973⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7243 u82 82),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3114,(R (R Z5271 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5828,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1189 24),(R Z6762 u82 82),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2531 113),Z7643,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z403 u88 88),(R Z6126 u10 10),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1496,Z7019,Z1496,Z1496⟩,Z2768,Z3680⟩,⟨⟨Z709,(R Z6262 u83 83),Z709,Z709⟩,⟨(R u102 Z1962 102),(R Z7151 u10 10),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2958 113),(R (R (R (R Z4849 u32 32) u36 36) u96 96) u100 100)⟩,⟨⟨Z990,Z6559,Z990,Z990⟩,⟨Z2223,(R Z7273 u82 82),Z2223,Z2223⟩,(R u127 Z3151 127),(R (R Z5378 u36 36) u100 100)⟩⟩,⟨⟨⟨Z261,Z5980,Z261,Z261⟩,⟨(R (R Z1285 u81 81) u90 90),Z6864,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2570 113),Z7687,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3380⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z6160 u10 10),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7048 u10 10) u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u102 Z2796 102),Z3760⟩,⟨⟨(R u79 Z743 79),Z6343,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,(R (R Z7178 u82 82) u83 83),Z2016,Z2016⟩,(R u63 Z3024 63),Z4895⟩,⟨⟨Z1058,Z6607,Z1058,Z1058⟩,⟨(R u12 Z2261 12),(R Z7336 u83 83),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u110 Z3209 110),(R (R Z5588 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5730 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1089 24),Z6663,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u110 (R Z2397 u106 106) 110),Z7445,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z308 15),(R Z6038 u83 83),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u83 83),(R Z6920 u83 83),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2678,Z7761,Z2678,Z2678⟩,Z3517⟩,⟨⟨(R u12 Z590 12),(R Z6203 u82 82),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1808,(R Z7105 u10 10),Z1808,Z1808⟩,(R u24 Z2872 24),Z3854⟩,⟨⟨(R u79 Z788 79),Z6472,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z2071 102),(R Z7228 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3096,Z5209⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5775 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6729,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u110 Z2491 110),Z7590,(R u110 Z2491 110),(R u110 Z2491 110)⟩,(R u127 Z3263 127)⟩,⟨⟨Z366,Z6095,Z366,Z366⟩,⟨(R (R Z1444 u76 76) u90 90),Z6982,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2719 49),Z3635⟩,⟨⟨Z669,(R Z6231 u82 82),Z669,Z669⟩,⟨(R Z1923 u97 97),(R Z7123 u10 10),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2911 u88 88),Z3886⟩,⟨⟨(R u24 Z977 24),Z6532,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2135 u97 97),(R Z7250 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3118,(R (R Z5276 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z5858,Z194,Z194⟩,⟨(R u24 Z1198 24),(R Z6776 u83 83),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u49 Z2542 49),Z7650,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3318⟩,⟨⟨(R u65 Z434 65),(R Z6132 u10 10),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1506 26),Z7029,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R Z2778 u38 38),Z3690⟩,⟨⟨(R u110 Z715 110),(R Z6276 u83 83),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u102 Z1966 102),(R Z7157 u10 10),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u26 Z2978 26),(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z6564,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2237,(R Z7278 u82 82),Z2237,Z2237⟩,(R u127 Z3163 127),Z5416⟩⟩,⟨⟨⟨(R Z271 u38 38),Z6000,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1290 26),(R Z6890 u10 10),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2593 u82 82),Z7703,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3452⟩,⟨⟨Z512,(R Z6167 u10 10),Z512,Z512⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7056 u10 10) u83 83),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z2806,Z3764⟩,⟨⟨(R u79 Z747 79),Z6408,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2027,(R (R Z7185 u82 82) u83 83),Z2027,Z2027⟩,(R u127 Z3049 127),Z5070⟩,⟨⟨Z1069,Z6619,Z1069,Z1069⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z7352 u83 83),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3214,(R (R Z5606 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5653 u32 32) u36 36) u96 96) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1075 u81 81),Z6631,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 Z2327 110),(R Z7389 u83 83),(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u110 Z3219 110)⟩,⟨⟨(R u102 Z283 102),Z6012,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1299 26),(R Z6899 u10 10),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2621 113),Z7717,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3463⟩,⟨⟨(R u79 Z550 79),(R Z6182 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7069 u10 10),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2837 127),Z3795⟩,⟨⟨(R u79 Z754 79),Z6430,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,(R Z7192 u82 82),Z2040,Z2040⟩,(R u127 Z3061 127),(R (R Z5144 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5748 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1094,Z6683,Z1094,Z1094⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7469,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z334 79),Z6062,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1396 26),Z6938,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2688,Z7781,Z2688,Z2688⟩,Z3551⟩,⟨⟨(R u15 Z622 15),(R Z6211 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7110 u10 10),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2888,Z3866⟩,⟨⟨(R Z938 u17 17),Z6490,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u42 Z2084 42),(R Z7235 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3106,(R (R (R (R Z5258 u32 32) u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z5781 u36 36) u100 100),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z6747 u10 10),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u49 Z2510 49),Z7626,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z390,(R (R Z6104 u10 10) u82 82),Z390,Z390⟩,⟨Z1479,Z6990,Z1479,Z1479⟩,(R u113 Z2738 113),Z3645⟩,⟨⟨(R Z695 u46 46),(R Z6246 u83 83),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z7131 u10 10),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u113 Z2943 113),Z4781⟩,⟨⟨(R u24 Z983 24),Z6540,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),(R Z7256 u82 82),(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,Z3123,(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5954,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1236 26),Z6824,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2547 49),Z7666,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3351⟩,⟨⟨(R u65 Z447 65),(R Z6143 u10 10),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1518 26),(R (R Z7040 u10 10) u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u102 Z2789 102),Z3708⟩,⟨⟨(R u15 Z727 15),(R Z6290 u83 83),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1973 102),(R Z7165 u10 10),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z3012 u106 106),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R Z1045 u17 17),Z6579,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z7290 u82 82),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3177,(R (R Z5458 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5709 u32 32) u36 36) u96 96) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1079 24),Z6643,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z7432,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u102 Z288 102),Z6028,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z6905 u82 82),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u113 Z2634 113),Z7734,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3495⟩,⟨⟨(R u79 Z557 79),(R Z6190 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R Z7095 u10 10),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,(R u127 Z2847 127),Z3811⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6452,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u102 Z2058 102),(R Z7200 u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3071,(R (R Z5153 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5752 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,Z6707,Z1111,Z1111⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7568,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z343 79),Z6075,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1404 12),Z6970,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2697 u100 100),Z7801,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3589⟩,⟨⟨(R u79 Z647 79),(R Z6216 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7115 u10 10),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2899,Z3875⟩,⟨⟨Z970,Z6507,Z970,Z970⟩,⟨Z2121,(R Z7239 u82 82),Z2121,Z2121⟩,Z3111,(R (R Z5266 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R Z5785 u36 36) u100 100),Z179,Z179⟩,⟨(R u24 Z1185 24),(R Z6757 u82 82),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u113 Z2526 113),Z7638,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z400 u88 88),(R Z6118 u10 10),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1490,Z7007,Z1490,Z1490⟩,(R u113 Z2745 113),Z3663⟩,⟨⟨(R u110 Z704 110),(R Z6255 u83 83),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7140 u10 10),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u113 Z2953 113),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u24 Z987 24),Z6548,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2212,(R Z7265 u82 82),Z2212,Z2212⟩,(R u63 Z3127 63),(R (R Z5371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5963 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,Z6838,Z1280,Z1280⟩,⟨(R u49 Z2551 49),Z7679,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3373⟩,⟨⟨Z455,(R Z6150 u10 10),Z455,Z455⟩,⟨Z1535,(R (R Z7044 u10 10) u82 82),Z1535,Z1535⟩,(R u102 Z2793 102),Z3756⟩,⟨⟨(R u15 Z737 15),Z6304,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2004,(R Z7172 u10 10),Z2004,Z2004⟩,(R (R Z3016 u90 90) u106 106),Z4882⟩,⟨⟨Z1052,Z6600,Z1052,Z1052⟩,⟨(R u42 Z2254 42),(R Z7299 u83 83),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R Z3202 u46 46),(R (R Z5463 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5714 u32 32) u36 36) u96 96) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1086,Z6651,Z1086,Z1086⟩,⟨(R u110 (R u102 Z2388 102) 110),Z7437,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u102 Z293 102),(R Z6034 u82 82),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1370,(R Z6912 u82 82),Z1370,Z1370⟩,⟨Z2669,Z7751,Z2669,Z2669⟩,Z3501⟩,⟨⟨(R u12 (R Z587 u10 10) 12),(R Z6196 u82 82),(R u12 (R Z587 u10 10) 12),(R u12 (R Z587 u10 10) 12)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7100 u10 10),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2855,Z3828⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6462,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2065,(R Z7222 u82 82),Z2065,Z2065⟩,Z3093,(R (R Z5198 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5765 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6713 u10 10),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2477 u46 46),Z7581,(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u24 Z356 24),Z6084,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1429,Z6977,Z1429,Z1429⟩,⟨(R u49 Z2706 49),Z7830,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u79 Z658 79),(R Z6227 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1901 102),(R Z7119 u10 10),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z2908 u88 88),Z3880⟩,⟨⟨Z974,Z6524,Z974,Z974⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7245 u82 82),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3115,(R (R Z5273 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5834,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1192 24),(R Z6767 u83 83),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2534 113),Z7644,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z404 u88 88),(R Z6128 u10 10),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1497,Z7020,Z1497,Z1497⟩,Z2775,Z3684⟩,⟨⟨(R u110 Z710 110),(R Z6264 u83 83),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u102 Z1963 102),(R Z7153 u10 10),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2961,(R (R Z4851 u32 32) u96 96)⟩,⟨⟨Z1016,Z6560,Z1016,Z1016⟩,⟨Z2224,(R Z7275 u82 82),Z2224,Z2224⟩,(R u127 Z3152 127),(R (R Z5379 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,Z5990,Z268,Z268⟩,⟨(R (R Z1286 u81 81) u90 90),Z6876,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2572 113),Z7690,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z6163 u10 10),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7050 u10 10) u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u102 Z2798 102),Z3761⟩,⟨⟨(R u79 Z744 79),Z6347,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2022,(R (R Z7180 u82 82) u83 83),Z2022,Z2022⟩,(R u63 Z3025 63),Z4900⟩,⟨⟨Z1059,Z6608,Z1059,Z1059⟩,⟨Z2274,(R Z7338 u83 83),Z2274,Z2274⟩,Z3210,(R (R (R (R Z5598 u32 32) u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5740 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1090 24),Z6664,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2401,Z7446,Z2401,Z2401⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z309 15),(R Z6040 u83 83),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R Z6921 u83 83),Z1390,Z1390⟩,⟨Z2680,Z7762,Z2680,Z2680⟩,Z3519⟩,⟨⟨(R u12 (R Z591 u10 10) 12),(R Z6204 u82 82),(R u12 (R Z591 u10 10) 12),(R u12 (R Z591 u10 10) 12)⟩,⟨Z1809,(R Z7106 u10 10),Z1809,Z1809⟩,(R u24 Z2875 24),Z3858⟩,⟨⟨(R u79 Z793 79),Z6474,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z2072 102),(R Z7229 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3097,Z5210⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5776 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z6731 u10 10) u82 82),Z1129,Z1129⟩,⟨(R u110 Z2493 110),Z7596,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3264⟩,⟨⟨(R u24 Z369 24),Z6099,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6983,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2727 113),Z3639⟩,⟨⟨Z671,(R Z6232 u82 82),Z671,Z671⟩,⟨(R u102 Z1951 102),(R Z7125 u10 10),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2912,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z978,Z6534,Z978,Z978⟩,⟨(R u42 Z2138 42),(R Z7251 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3119,Z5314⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1201 24),Z6782,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u49 Z2543 49),Z7651,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3320⟩,⟨⟨(R u65 Z437 65),(R Z6135 u10 10),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1507 26),Z7030,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R Z2779 u38 38),Z3691⟩,⟨⟨(R u110 Z716 110),(R Z6282 u83 83),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z7158 u10 10),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u42 (R u26 Z2981 26) 42),(R (R Z4856 u32 32) u96 96)⟩,⟨⟨(R (R Z1021 u83 83) u88 88),Z6566,(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2238,(R Z7282 u82 82),Z2238,Z2238⟩,(R u127 Z3164 127),(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6003,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1292 26),(R Z6891 u10 10),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2594,Z7710,Z2594,Z2594⟩,Z3454⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6168 u10 10),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7057 u10 10) u83 83),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2815 63),Z3765⟩,⟨⟨(R u79 Z748 79),Z6410,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2028,(R (R Z7186 u82 82) u83 83),Z2028,Z2028⟩,(R u127 Z3050 127),(R (R Z5077 u32 32) u96 96)⟩,⟨⟨(R Z1070 u81 81),Z6623,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7355 u83 83),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u110 Z3215 110),(R (R Z5607 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5660 u32 32) u96 96),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1076,Z6632,Z1076,Z1076⟩,⟨(R u110 Z2328 110),Z7423,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u110 Z3220 110)⟩,⟨⟨Z285,Z6019,Z285,Z285⟩,⟨(R u26 Z1301 26),(R Z6900 u10 10),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2622 113),Z7725,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3488⟩,⟨⟨(R u79 Z551 79),(R Z6184 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7070 u10 10),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2840 127),Z3799⟩,⟨⟨(R u79 Z755 79),Z6432,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,(R Z7194 u82 82),Z2050,Z2050⟩,(R u127 Z3062 127),(R (R Z5145 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5749 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z6686,Z1095,Z1095⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7481,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z335 79),Z6063,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6941,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2691,Z7788,Z2691,Z2691⟩,Z3566⟩,⟨⟨(R u15 Z634 15),(R Z6212 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1817 u97 97),(R Z7111 u10 10),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2891,Z3868⟩,⟨⟨(R Z939 u17 17),Z6492,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u42 Z2089 42),(R Z7236 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3107,(R (R Z5260 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5782 u36 36) u100 100),Z141,Z141⟩,⟨(R Z1179 u88 88),(R (R Z6748 u82 82) u83 83),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2514 49),Z7631,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z392,(R (R Z6106 u10 10) u83 83),Z392,Z392⟩,⟨Z1480,Z6994,Z1480,Z1480⟩,(R u113 Z2739 113),Z3649⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R Z6248 u83 83),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u102 Z1956 102),(R Z7132 u10 10),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2946 113),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨Z984,Z6542,Z984,Z984⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),(R Z7258 u82 82),(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,Z3124,(R (R Z5352 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5956,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,Z6827,Z1273,Z1273⟩,⟨(R u49 Z2548 49),Z7668,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3352⟩,⟨⟨(R u65 Z449 65),(R Z6144 u10 10),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1519 26),(R (R Z7041 u10 10) u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2790,Z3710⟩,⟨⟨(R u15 Z730 15),(R Z6291 u83 83),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,(R Z7166 u10 10),Z1977,Z1977⟩,(R Z3013 u90 90),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R Z1046 u17 17),Z6580,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2248,(R Z7291 u82 82),Z2248,Z2248⟩,Z3195,(R (R Z5460 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5711 u32 32) u36 36) u96 96) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1080 24),Z6647,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u110 Z2378 110),Z7434,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3225⟩,⟨⟨(R u102 Z289 102),(R Z6030 u10 10),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1341,(R Z6906 u82 82),Z1341,Z1341⟩,⟨(R Z2645 u83 83),Z7736,(R Z2645 u83 83),(R Z2645 u83 83)⟩,Z3496⟩,⟨⟨(R Z562 u76 76),(R Z6192 u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,(R Z7096 u10 10),Z1765,Z1765⟩,(R u127 Z2849 127),Z3813⟩,⟨⟨(R u15 Z760 15),Z6454,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z2059 102),(R Z7215 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3082,Z5183⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5762 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z6708,Z1112,Z1112⟩,⟨Z2454,Z7571,Z2454,Z2454⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z344 79),Z6079,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6971,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R Z2698 u100 100),Z7824,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3593⟩,⟨⟨(R u79 Z648 79),(R Z6223 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7116 u10 10),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2902,Z3876⟩,⟨⟨(R u24 Z971 24),Z6512,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2122,(R Z7240 u82 82),Z2122,Z2122⟩,Z3112,(R (R Z5267 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5786 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1186 24),(R Z6759 u82 82),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u113 Z2527 113),Z7641,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z401,(R Z6120 u10 10),Z401,Z401⟩,⟨Z1491,Z7009,Z1491,Z1491⟩,Z2753,Z3665⟩,⟨⟨Z705,(R Z6256 u83 83),Z705,Z705⟩,⟨(R u102 Z1960 102),(R Z7144 u10 10),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u113 Z2955 113),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u24 Z988 24),Z6551,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2217,(R Z7267 u82 82),Z2217,Z2217⟩,(R u63 Z3128 63),(R (R Z5372 u32 32) u96 96)⟩⟩,⟨⟨⟨Z244,(R Z5964 u82 82),Z244,Z244⟩,⟨(R (R Z1282 u81 81) u90 90),Z6841,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 Z2568 113),Z7680,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3375⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6152 u10 10),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,(R (R Z7046 u10 10) u82 82),Z1536,Z1536⟩,Z2794,Z3758⟩,⟨⟨(R u15 Z741 15),Z6310,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2009,(R (R Z7176 u82 82) u83 83),Z2009,Z2009⟩,(R (R Z3017 u90 90) u106 106),Z4891⟩,⟨⟨Z1053,Z6603,Z1053,Z1053⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z7331 u83 83),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,(R Z3203 u46 46),(R (R Z5469 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5715 u32 32) u36 36) u96 96) u100 100),Z35,Z35⟩,⟨(R u24 Z1087 24),Z6652,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z7441,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,(R u63 Z3237 63)⟩,⟨⟨Z294,(R Z6035 u82 82),Z294,Z294⟩,⟨Z1371,(R Z6914 u82 82),Z1371,Z1371⟩,⟨(R Z2670 u36 36),Z7752,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3505⟩,⟨⟨(R u12 (R Z588 u10 10) 12),(R Z6199 u82 82),(R u12 (R Z588 u10 10) 12),(R u12 (R Z588 u10 10) 12)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7102 u10 10),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2859,Z3829⟩,⟨⟨(R u15 Z767 15),Z6467,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2066,(R Z7226 u82 82),Z2066,Z2066⟩,Z3094,Z5200⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5766 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6714 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2478 u46 46),Z7583,(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u24 Z359 24),Z6091,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6980,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2707 49),Z7846,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R Z6228 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,(R Z7120 u10 10),Z1911,Z1911⟩,(R Z2909 u88 88),Z3881⟩,⟨⟨(R u24 Z975 24),Z6526,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7246 u82 82),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3116,(R (R Z5274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5836,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1194 24),(R Z6772 u83 83),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7645,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R Z405 u88 88),(R Z6130 u10 10),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1499,Z7022,Z1499,Z1499⟩,(R Z2776 u38 38),Z3686⟩,⟨⟨Z711,(R Z6268 u83 83),Z711,Z711⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z7155 u10 10),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,Z2965,(R (R Z4853 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1017 u82 82) u83 83) u88 88),Z6562,(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2229,(R Z7276 u82 82),Z2229,Z2229⟩,(R u127 Z3154 127),Z5405⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5991,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1287 u81 81),(R (R Z6884 u10 10) u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2573 113),Z7695,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3437⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6164 u10 10),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7051 u10 10) u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u102 Z2799 102),Z3762⟩,⟨⟨(R u79 Z745 79),Z6348,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2024,(R (R Z7181 u82 82) u83 83),Z2024,Z2024⟩,(R u63 Z3037 63),Z4902⟩,⟨⟨Z1063,Z6611,Z1063,Z1063⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z7340 u83 83),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,(R u110 Z3211 110),(R (R Z5604 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5741 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1091 24),Z6667,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7461,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z320 15),Z6052,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1392 u83 83),(R Z6930 u83 83),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨Z2682,Z7766,Z2682,Z2682⟩,Z3536⟩,⟨⟨Z618,(R Z6207 u82 82),Z618,Z618⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7107 u10 10),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u24 Z2878 24),Z3860⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6476,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2076,(R Z7230 u82 82),Z2076,Z2076⟩,Z3099,(R (R Z5212 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5777 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1130 24),(R Z6735 u10 10),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 Z2496 110),Z7604,(R u110 Z2496 110),(R u110 Z2496 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u24 Z372 24),Z6100,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1447,Z6984,Z1447,Z1447⟩,(R u113 Z2731 113),Z3641⟩,⟨⟨(R Z692 u10 10),(R Z6234 u83 83),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z7126 u10 10),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u49 Z2920 49),Z4769⟩,⟨⟨Z980,Z6535,Z980,Z980⟩,⟨(R u42 Z2139 42),(R Z7252 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3120,Z5315⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5870,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u24 Z1204 24) u32 32),Z6785,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R u49 Z2544 49),Z7655,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3322⟩,⟨⟨(R u65 Z440 65),(R Z6136 u10 10),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1508,Z7034,Z1508,Z1508⟩,Z2781,Z3694⟩,⟨⟨(R u110 Z717 110),(R Z6284 u83 83),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z7160 u10 10),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u42 (R u26 Z2984 26) 42),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z6567,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2240,(R Z7284 u82 82),Z2240,Z2240⟩,(R u127 Z3165 127),Z5440⟩⟩,⟨⟨⟨(R Z273 u38 38),Z6004,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1293 26),(R Z6894 u10 10),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u49 Z2597 49),Z7713,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6170 u82 82) u83 83),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7058 u10 10) u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2821 63),Z3773⟩,⟨⟨(R u79 Z751 79),Z6411,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2030,(R (R Z7187 u82 82) u83 83),Z2030,Z2030⟩,(R u127 Z3051 127),(R (R Z5091 u32 32) u96 96)⟩,⟨⟨(R Z1071 u81 81),Z6624,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z7365 u83 83),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3216,(R (R Z5613 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23444 ok23444)
