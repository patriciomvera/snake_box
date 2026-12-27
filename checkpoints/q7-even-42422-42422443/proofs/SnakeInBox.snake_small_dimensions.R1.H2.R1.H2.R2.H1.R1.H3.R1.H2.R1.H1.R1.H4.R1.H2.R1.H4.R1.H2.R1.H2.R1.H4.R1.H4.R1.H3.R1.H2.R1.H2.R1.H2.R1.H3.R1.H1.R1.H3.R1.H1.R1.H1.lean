import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 129757136912476) (lf 57349)) (node (lf 1826959) (lf 117660831973462) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 1116998271979421736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 93467615510536) (lf 16040960235) (lf 16040960235))) (node (node (lf 92368641532036) (lf 3391835) (lf 92368641532036) (lf 92368641532036)) (node (lf 31339370061833) (lf 783705503086870544) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995624981) (lf 1116998272918945846) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 7969840197942238478356) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072136) (lf 819744752043212816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 8043744265628499492880) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 1080981565829988436) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933528) (lf 91264834273318) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 783718697226534947) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 6420223628153316507676) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 1564728) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 12616958008) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335431) (lf 3195187) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 963883583041880142) (lf 1335331) (lf 1335331)) (node (lf 129757137682572) (lf 9298167911833444024360) (lf 129757137682572) (lf 129757137682572)) (node (lf 1639378441600868452) (lf 7969840191345168711688) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 8264843985735028801552) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415303) (lf 8265105217603160948794) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250681444) (lf 11140382756) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1008892084880637976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 9298167937122211463254) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 93463857463338) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 1134999476013858856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 8043600157037493141532) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 14093639762) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 972886377069330488) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 131952334995540) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6510223439) (lf 927847088032170030) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 8560262102494514708488) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3277173) (lf 10537246853) (lf 10537246853)) (node (lf 26941189349415) (lf 7895990169053459496976) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332287348761) (lf 981902379396579414) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 458788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 113262784528408) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405189058262794264) (lf 1080959575597105176) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 778319) (lf 12818907144) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 103358120001584) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638229) (lf 105565330522147) (lf 103914654638229) (lf 103914654638229)) (node (lf 5302181895) (lf 1134992876326518812) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 990900776048754758) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 120958896275516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 1080983768276009050) (lf 26940786663461) (lf 26940786663461)) (node (lf 102157552558725185994768402) (lf 8265105211006091182126) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186161) (lf 118756651761676) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 62125695639569) (lf 981890281547448336) (lf 62125695639569) (lf 62125695639569)) (node (lf 15034163414) (lf 1008919572671791182) (lf 15034163414) (lf 15034163414)) (node (lf 66527500640313) (lf 127550328799268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 117653516222488) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 778276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056863) (lf 14764703792) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 927848738104918074) (lf 221199) (lf 221199)) (node (lf 7047012361) (lf 9297942731852075089960) (lf 7047012361) (lf 7047012361)) (node (lf 136904835915945) (lf 666607514862911496) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391773) (lf 14093533264) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3195179) (lf 134156257230956) (lf 548869)) (node (lf 2214830097) (lf 123158390112352) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 8265069178910537269288) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 9127198728) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3244381) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402121) (lf 927820693310210064) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610133) (lf 8855419040162426601526) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846332147) (lf 118757188632596) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 105564056190992) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443138197) (lf 9150566924451595370512) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029609626) (lf 1135026961187029076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 846767994779959334) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 105564390883363) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 756690504942682140) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 120952655151160) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1062952873400696888) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 1080977171206242382) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 6863008546213539004462) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 9127460872) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094170578948) (lf 3244397) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 6862945479326081286160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 963883582840553550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114419) (lf 846770192460890148) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 105564390883352) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 9150666044325327929434) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084845) (lf 990885382684344362) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 105564793585699) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 963875883843239964) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 14967046232) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 118753162035256) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 138551552344148) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 1008911881324986414) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 666609714423037964) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3424633) (lf 1140973575) (lf 1140973575)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510288981) (lf 1135024766727454806) (lf 6510288981) (lf 6510288981)) (node (lf 16712130775) (lf 127550328602660) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 117658683621400) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 105565598990360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827023) (lf 12818939916) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 118753161838640) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 927841589735833654) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 8855419025868775440412) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 134155384815696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 990895278289190972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 1135026963804553306) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361377491) (lf 9150593962542034059310) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184944) (lf 134149814779916) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 1369155862660448272) (lf 1135012668878323728) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16644833497) (lf 8265105228598277226574) (lf 16644833497) (lf 16644833497)) (node (lf 113643749955258445145505848) (lf 1099005860212703268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301641) (lf 927848736091652124) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 138546787287064) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 11409285162) (lf 843877) (lf 843877)) (node (lf 974943) (lf 972886377069330480) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 981891933633462330) (lf 1319067) (lf 1319067)) (node (lf 7047159817) (lf 8264961092519480180776) (lf 7047159817) (lf 7047159817)) (node (lf 136905372803241) (lf 747672307484622856) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359007) (lf 15838576720) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 1044953867785797712) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 136352328081528) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 1008898681950863400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 1098953083654111240) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 127554691580040) (lf 1008885487810838544) (lf 127554691580040) (lf 127554691580040)) (node (lf 1761367) (lf 963875885856505914) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662154376) (lf 89619862028304) (lf 87970662154376) (lf 87970662154376)) (node (lf 134153036513428) (lf 9298167898639304491024) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057755) (lf 1117024657037197396) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 118758396592166) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 927848736896958504) (lf 10537361547) (lf 10537361547)) (node (lf 1548445) (lf 9150341751067296202780) (lf 1548445) (lf 1548445)) (node (lf 1990819) (lf 13288333382) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 655416) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 1315073083908046852) (lf 1135020368882270286) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405532717255) (lf 8264961095818015064110) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 127552476479496) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246859) (lf 3375473) (lf 10537246859) (lf 10537246859)) (node (lf 15906349197) (lf 8264898028930557345808) (lf 15906349197) (lf 15906349197)) (node (lf 9076798001593970114710) (lf 1117005970171428942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 97859890708516) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 95668450738200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 1116985074618007576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101304989) (lf 9298240000213807661152) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 120957688315946) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 1008901984982138926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1116998271174115356) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 14967079004) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 1062968266563715128) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 927837186387722286) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 76969572433932) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3219847) (lf 5301723143) (lf 5301723143)) (node (lf 855780147877691534) (lf 8264961079325340647440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973385241) (lf 1135026965750710362) (lf 5973385241) (lf 5973385241)) (node (lf 16577781975) (lf 655396) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910023) (lf 131954482479128) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 117660629778456) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 846758100181942292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527037) (lf 103359462211632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6936696433977169445004) (lf 963877534855512118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035941177349128326) (lf 9298167905236374257692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 1098993770618060882) (lf 8121032805) (lf 8121032805)) (node (lf 3293461) (lf 115462009143366) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 1117015863829921888) (lf 57728185999399) (lf 57728185999399)) (node (lf 981902380672499858) (lf 9298276001523035996206) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419347177) (lf 91269397528596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175837705) (lf 117658683621443) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 8855364976076177129488) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 8855446074954330406990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 91263223595046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48932092846101) (lf 981874339434151964) (lf 48932092846101) (lf 48932092846101)) (node (lf 173731159187484) (lf 1008926169741606936) (lf 173731159187484) (lf 173731159187484)) (node (lf 942183) (lf 778288) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 129749620490288) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 1080971125435793466) (lf 1826977) (lf 1826977)) (node (lf 12101532535098593296392) (lf 8855274917277769089064) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1117020816129425576) (lf 74772159692808) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490079) (lf 127557442535506) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1099008059235991632) (lf 1335429)) (node (lf 12953329809) (lf 138551552901244) (lf 12953329809) (lf 12953329809)) (node (lf 15906611341) (lf 8855419032465845207080) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314408036) (lf 74772159856648) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 6198808649475800924176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215052822) (lf 1135012671696896058) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 8117540251321749930004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 783712100156669976) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 134151559610406) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1080956280485314600) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 8264925057125391384604) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1564752) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 15570108472) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 119859854393428) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 864793394713935918) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941733) (lf 1044909887320621064) (lf 1941733) (lf 1941733))) (node (node (lf 10537279629) (lf 3482023) (lf 10537279629) (lf 10537279629)) (node (lf 129754989936780) (lf 6715398548333900709904) (lf 129754989936780) (lf 129754989936780)) (node (lf 66526426882133) (lf 123158187999316) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 5369102372) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496389) (lf 12885188632) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 105564793585688) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1564767) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 972870983906623530) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 1116988376039227438) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 9150512887853136592924) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 15838576735) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 1099008059235991608) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 963865983540953134) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 76971183112204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 8855274904083629555728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769369) (lf 1117024661869101168) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440393785) (lf 15570108452) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 136352327729176) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 972858889748545556) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445872513900345000124) (lf 13556596784) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270363) (lf 1135014320695902262) (lf 270363) (lf 270363)) (node (lf 7047094343) (lf 7600842277067709333544) (lf 7047094343) (lf 7047094343)) (node (lf 8121032745) (lf 5460866824533992112136) (lf 8121032745) (lf 8121032745)) (node (lf 3473689) (lf 129755660517446) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79174032212100) (lf 3359063) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128485) (lf 1135039058432458864) (lf 57727649128485) (lf 57727649128485)) (node (lf 51133264076883) (lf 963875885588070454) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541484) (lf 846758097833099284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44533509398537) (lf 756694357259911184) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550824083) (lf 1008885487811330064) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 9298239990318203011150) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185305) (lf 972868784883105830) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054252200188107210772) (lf 1080971123422527516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548475) (lf 1080987063388209176) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 12819251250) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1098997064119550000) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 113262785462350) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 963875884648546344) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 747672308692598792) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 127557845188696) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 134155183489116) (lf 90117)) (node (lf 8191210140627507527822) (lf 119859653664858) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 1135012670488936488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 801715503818473480) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 57728186064937) (lf 819734300642705424) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158293) (lf 1135012671428460598) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 108861583835156) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 8265105194513416765456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1117010363385823316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186392) (lf 1044926379994841126) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1946378259) (lf 783718698635870248) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021021) (lf 6862945485923151052828) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 778296) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 972880879511109688) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 981897979403911246) (lf 303139) (lf 303139)) (node (lf 129757137682572) (lf 9150666016837537234984) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104396091627) (lf 8117414143935113560072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 3211625) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772115115) (lf 8855139796094808195088) (lf 15772115115) (lf 15772115115)) (node (lf 119311441649815) (lf 8855419042361449857082) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724918087124272316500) (lf 91264834125860) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1134992876326060056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492374438441861204) (lf 8855446081551400173658) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 8117369126630537445418) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 864793393505976348) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 14966997074) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 990900775847247928) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 131948912214083) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 105564793897006) (lf 7583965263) (lf 7583965263)) (node (lf 7449927727) (lf 8707836055084459556872) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155205) (lf 3342709) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 8264925050528321617936) (lf 26941189349391) (lf 26941189349391)) (node (lf 8120901719) (lf 1008923977160851542) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 5369167908) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 5637431320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1116988373152940056) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 9127583752) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 458800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506840682645) (lf 105565331415094) (lf 121506840682645) (lf 121506840682645)) (node (lf 6912925767) (lf 8043744272225569259548) (lf 6912925767) (lf 6912925767)) (node (lf 16577781959) (lf 972888576562495562) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 127555966140476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 1080983764853276739) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 9150548926545760272430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 120955675049996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 1369121227842846736) (lf 1008911879311720464) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 136354476007638) (lf 1080977167783460942) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950943320) (lf 1044953867785797668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 837759151358033948) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 123151745450008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 12819152934) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007735) (lf 15570108464) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 102265520816186) (lf 778267) (lf 778267)) (node (lf 7047159889) (lf 864791195287994408) (lf 7047159889) (lf 7047159889)) (node (lf 136905372803301) (lf 6936642379230459625480) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 14496235600) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 7748542346939895201862) (lf 90119)) (node (lf 6509830173) (lf 131954281570416) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 8855364989270316662824) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 74772159791112) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 11342758024) (lf 79170474541072) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045589) (lf 8855446061760190873654) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662547) (lf 120956211920916) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724123619464) (lf 107215269789712) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220117) (lf 9298140877041540218896) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 1080987063388209236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 8117414160427787976742) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644179) (lf 105564391890984) (lf 3959644179) (lf 3959644179)) (node (lf 12953559197) (lf 8043537106642709839900) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 12819333180) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 1098981670956531768) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1080977173353726030) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 864791195690647598) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941739) (lf 115457848393736) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094371930116) (lf 3260781) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12684976269) (lf 864783497095872528) (lf 12684976269) (lf 12684976269)) (node (lf 8191327264458147414166) (lf 981897981350068302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549875) (lf 11408850980) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 107212852920344) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 92364614205464) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353243) (lf 9298239996915272777818) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 8117414162626811232298) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 105564794544174) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 140750441922720) (lf 981890282352754716) (lf 140750441922720) (lf 140750441922720)) (node (lf 134156258181349) (lf 14764703807) (lf 134156258181349) (lf 134156258181349)) (node (lf 3162371) (lf 129749620490296) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 1008923975214694486) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 1080969475363045422) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 81373255860236) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 864791193677381648) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769429) (lf 1008926176184107098) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 134148203675684) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 117660831105048) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 102260219002904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 9396019212) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 120952453529648) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 927848737836482614) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393151111) (lf 9150566931048665137180) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 972892974609006674) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 1062952873400860732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1677860873) (lf 3227987) (lf 1677860873) (lf 1677860873)) (node (lf 26940786663433) (lf 1135026965952036954) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410953375891) (lf 9298167915131978907694) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991998988336) (lf 972854491232206860) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175854093) (lf 92369916026920) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 927820693713305616) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8265123242996786741326) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 765703199339659302) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31338296188949) (lf 89620667334684) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570860061) (lf 981902372551442456) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 972870984376451114) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 972888576092618800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 1008908582051905594) (lf 1319063) (lf 1319063)) (node (lf 1477229061658427400) (lf 8855256902879259574312) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1117024664621465828) (lf 74770012209160) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 16375513168) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1062968266563715152) (lf 1106053)) (node (lf 10805813393) (lf 136352327729219) (lf 10805813393) (lf 10805813393)) (node (lf 15906611403) (lf 1080956277062533160) (lf 15906611403) (lf 15906611403)) (node (lf 9224444023324234301610) (lf 97865662087176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 15570641032) (lf 1080943082922508304) (lf 15570641032) (lf 15570641032)) (node (lf 65426781003847) (lf 1008911882130292794) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 8117459186528457113620) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 107212048072720) (lf 1204243) (lf 1204243)) (node (lf 16376021140) (lf 9150666003643397701648) (lf 16376021140) (lf 16376021140)) (node (lf 53332555816989) (lf 1135039055815114836) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 120957419880486) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 981877088682983464) (lf 12550643867) (lf 12550643867)) (node (lf 2072765) (lf 9297915703657241051164) (lf 2072765) (lf 2072765)) (node (lf 1597603) (lf 13557555274) (lf 1597603) (lf 1597603)) (node (lf 8657969249) (lf 14093533240) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 1315106069458231330) (lf 117658683621460) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 113813078204559) (lf 8855256906177794457646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517101) (lf 129751499767816) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155211) (lf 3408241) (lf 1155211) (lf 1155211)) (node (lf 12617859212) (lf 8855193839290336739344) (lf 12617859212) (lf 12617859212)) (node (lf 1777753) (lf 1135020368680943694) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 3758489636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 95662008287256) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1134999473395925016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 9298276037806919712880) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 127554758180906) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 1080959575597105187) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1135012669683630108) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 15570821224) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1098997064119550008) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 1117010366271782998) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 8265069182209072152622) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 9395634188) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3375485) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260774) (lf 8855256889685120040976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426865689) (lf 1080987068757049440) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 14093533220) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 136350381572120) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 119859653066776) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 12819005460) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664395965) (lf 972880879511109680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939724) (lf 1008913531129298998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 6715398561528040243240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 990910671653404760) (lf 8121098345) (lf 8121098345)) (node (lf 3375385) (lf 118760544075846) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454791) (lf 3375445) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 1135030262339436640) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089988771729391762) (lf 864793395250806838) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011731837160) (lf 81367618945044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361882121) (lf 119857706909763) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 9150512881256066826256) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 9150593980134220103758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 846767993437683750) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188937) (lf 981891931620196380) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559227) (lf 1080983764853276696) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 111057050353712) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 972892974139195440) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 1135009371618508858) (lf 1269911) (lf 1269911)) (node (lf 1477237858288402440) (lf 9150422822457658785832) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 1117024664621465768) (lf 972852292208590856) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522847) (lf 129756465823826) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8707854113463434182744) (lf 1597573)) (node (lf 15100813457) (lf 113260637093966) (lf 15100813457) (lf 15100813457)) (node (lf 15839494346) (lf 9150566937645734903848) (lf 15839494346) (lf 15839494346)) (node (lf 1639371844329750628) (lf 972852292208754696) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476885643) (lf 3162467) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 6420169578360718196752) (lf 12550791339) (lf 12550791339)) (node (lf 119311441748167) (lf 8265069188806141919290) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 91262686642212) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 105563585478680) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 1044926379995037734) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 1080971124227833896) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 8855220867485170778140) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 778320) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 15838576696) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 123156241842260) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 8264979110216524578862) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072813) (lf 1062924286098538504) (lf 2072813) (lf 2072813))) (node (node (lf 10537279629) (lf 3506545) (lf 10537279629) (lf 10537279629)) (node (lf 129754989936780) (lf 6862972500923845558288) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106603545) (lf 131954281152596) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 118753161773092) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 12886237208) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279021593) (lf 95663149137944) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 115461539487826) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 9003001993354556440618) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 981870486714220572) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 16376127604) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 108864268189756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 1008926174237950042) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834460741651) (lf 1008901980485746734) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 972854491232010252) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3473789) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 927847086018904080) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120901657) (lf 1135039060378615920) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 15838576676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 878294296783290396) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 138551351017496) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345474209) (lf 990873288258060308) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513899808129212) (lf 655408) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270359) (lf 105565599850554) (lf 270359) (lf 270359)) (node (lf 5436399625) (lf 8264925063722461151272) (lf 5436399625) (lf 5436399625)) (node (lf 108807751488355205487820840) (lf 630578718380752904) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490073) (lf 134153707094086) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833158153) (lf 1135039060579942512) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327403610195) (lf 981890284097585206) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663541480) (lf 9932570644) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82208726765350394861289480) (lf 756683906732064784) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16308986035) (lf 1080943082922999824) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139083) (lf 9298276019115222040654) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360920) (lf 990883183661023270) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252196339615170568) (lf 1116999920441557020) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685107357) (lf 1117015860944044056) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 11946156082) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 11945836594) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 12886237268) (lf 1237135) (lf 1237135)) (node (lf 58829979607051) (lf 981890283158061096) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742795) (lf 6936723444023752441864) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 129756868477016) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 129757942218856) (lf 155653)) (node (lf 1318945) (lf 119859855229018) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 7896134297435675148328) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 74770549178376) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128457) (lf 837748699420622864) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672078421) (lf 1080963973643927606) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 9932767252) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 837759150552727568) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685041813) (lf 9150548910053085855760) (lf 12685041813) (lf 12685041813)) (node (lf 8191345281055680184474) (lf 1008926169741606996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968664) (lf 7305757421183091310630) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1946378251) (lf 837761900606865448) (lf 1946378251) (lf 1946378251)) (node (lf 1581245) (lf 864783497901178908) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 115455096930360) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 990895278289027128) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3326259) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 1008919577168183374) (lf 319523) (lf 319523)) (node (lf 15839494284) (lf 9298239969427482083368) (lf 15839494284) (lf 15839494284)) (node (lf 16175177963) (lf 8560136001704948105224) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206973497100812292) (lf 3178861) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15771984011) (lf 6420223621556246741008) (lf 15771984011) (lf 15771984011)) (node (lf 135804116164807) (lf 8855446063959214129210) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798484) (lf 1044926379994693668) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 783718697226534936) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 9298289549712696230074) (lf 11408965674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 819750800632234030) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624304800) (lf 927847086824210460) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 14497079384) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 972888576092618808) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 81373256810629) (lf 3342663) (lf 81373256810629) (lf 81373256810629)) (node (lf 88859811120682653817520134) (lf 131954482479188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 963875885051199534) (lf 5436465169) (lf 5436465169)) (node (lf 7449731119) (lf 8560280116893024223240) (lf 7449731119) (lf 7449731119))) (node (node (lf 1286285) (lf 3252619) (lf 1286285) (lf 1286285)) (node (lf 61026184060971) (lf 8855220860888101011472) (lf 61026184060971) (lf 61026184060971)) (node (lf 5973401625) (lf 1080981571198910550) (lf 5973401625) (lf 5973401625)) (node (lf 16712130803) (lf 118753161838628) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046451145187332) (lf 5637693464) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 1135002771930857496) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 972852292678778888) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 111055640920112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914654638221) (lf 105565330628662) (lf 103914654638221) (lf 103914654638221)) (node (lf 5839052807) (lf 8265105201110486532124) (lf 5839052807) (lf 5839052807)) (node (lf 16577781927) (lf 1044946171204460618) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 129754989428796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1140924421) (lf 3293521) (lf 1140924421) (lf 1140924421)) (node (lf 22542605918217) (lf 1080983770423492698) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 8265123225404600696878) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 127552744914956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 1369155862660497448) (lf 1080969473349779472) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16644776150) (lf 1117005965339295822) (lf 16644776150) (lf 16644776150)) (node (lf 113643749955258445950943288) (lf 1062968266563715108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 963870385950048390) (lf 105564056289308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 131948912214040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 11140849702) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007711) (lf 15838576688) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 963872585778118714) (lf 778263) (lf 778263)) (node (lf 5973352457) (lf 7600878305864728363048) (lf 5973352457) (lf 5973352457)) (node (lf 132506789388457) (lf 81372987424776) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 14764703824) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 990902974870585418) (lf 155655)) (node (lf 2214797329) (lf 131954483134576) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 9150512894450206359592) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 972852292208689160) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3375457) (lf 2885902347) (lf 2885902347)) (node (lf 15570641062) (lf 963849490866044944) (lf 15570641062) (lf 15570641062)) (node (lf 12544308438262711230546) (lf 927847088837476410) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170764) (lf 927831143100301328) (lf 87970662170764) (lf 87970662170764)) (node (lf 12617924756) (lf 8855446040869469945872) (lf 12617924756) (lf 12617924756)) (node (lf 1810525) (lf 1117015860944044116) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 11140726822) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 105564391104552) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 8264898035527627112476) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 12617244732) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 13288128568) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 7600878309163263246382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 118756383326216) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940491) (lf 3342701) (lf 9731940491) (lf 9731940491)) (node (lf 15906349227) (lf 7600815242275805528080) (lf 15906349227) (lf 15906349227)) (node (lf 9076798002144061571222) (lf 1008919579114340430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 93463857414180) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 92361661374488) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1008898681950502936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 9298276025712291807322) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 11409162282) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 105564793757742) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 1008911880117026844) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 14765514844) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 990907372917112888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 1008923977362178134) (lf 100616656707719) (lf 100616656707719)) (node (lf 7584096337) (lf 1116998272382074926) (lf 7584096337) (lf 7584096337)) (node (lf 16175194287) (lf 7969660049559096819724) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3506553) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 819734302656217104) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287332377) (lf 1080983770222166106) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 990895278289027108) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 123156241842200) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 113262583201816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537232) (lf 972854491702034444) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224653533) (lf 127550328602672) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 100066497560630) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442498) (lf 9298140883638609985564) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032807) (lf 990907373118521426) (lf 8121032807) (lf 8121032807)) (node (lf 3178773) (lf 1098981670956695612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751602697) (lf 3277139) (lf 2751602697) (lf 2751602697)) (node (lf 57727649128487) (lf 1080987066810892384) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605092909203) (lf 9150666020136072118318) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991730552880) (lf 8117540246923703418892) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361898509) (lf 13087801379) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289668611578869858322) (lf 8043708236831480463376) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 9150566958536455831630) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 8117333095634495160358) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 107212853379100) (lf 31337759285257) (lf 31337759285257)) (node (lf 173726931304476) (lf 1008923970718318616) (lf 173726931304476) (lf 173726931304476)) (node (lf 942181) (lf 1044928579018416170) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 118753162035248) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 1477237857751449608) (lf 864793394311282728) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 9150666052579048063144) (lf 74770549080072) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440927) (lf 118761349382226) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1062970465587003472) (lf 1138821)) (node (lf 12953329821) (lf 136352529645688) (lf 12953329821) (lf 12953329821)) (node (lf 14832722061) (lf 1134999473396285480) (lf 14832722061) (lf 14832722061)) (node (lf 1941613) (lf 846751500763332616) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1116971880478343184) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 1080969476168351802) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315699) (lf 972858889278717972) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 963859940119330832) (lf 1543675923) (lf 1543675923)) (node (lf 134153036513428) (lf 9298239956233342550032) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 127554489745446) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 1008898686447255592) (lf 14698127515) (lf 14698127515)) (node (lf 16980091037) (lf 6715398554930970476572) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 13556768842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 14496235576) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 117660831105108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 9150404811357684154414) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974509) (lf 134149546344456) (lf 1974509) (lf 1974509))) (node (node (lf 9731940485) (lf 3441009) (lf 9731940485) (lf 9731940485)) (node (lf 15839232170) (lf 9150341744470226436112) (lf 15839232170) (lf 15839232170)) (node (lf 53332287348821) (lf 117660629778516) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 103358119936036) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 107214597963800) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772715033) (lf 819750793317302296) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 105015306608690) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419804) (lf 134151828045866) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 1080959579020197934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 8043708243428550230044) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 15570108511) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 1062970465587003448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 1117010368419266646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12396716473473078771728) (lf 8855364992568851546158) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911023) (lf 972854491231944716) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 864793392700669968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967257) (lf 1117015865776078944) (lf 8120967257) (lf 8120967257)) (node (lf 16577650871) (lf 14496235556) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 136352529055768) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 123158187999256) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471083827036192) (lf 9932890132) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513900345131228) (lf 990895278289027120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 1080963977066709046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 6862972514117985091624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1044953867785855064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408153) (lf 120959567364166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061861) (lf 1135030264486920288) (lf 31339370061861) (lf 31339370061861)) (node (lf 1089990970752647314) (lf 927847088569040950) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153054011731837160) (lf 9932505108) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398541) (lf 107212047581200) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 9298086833846011674640) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 9298167932724164952142) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283609) (lf 11140464678) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846089) (lf 1008895937198424092) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559227) (lf 1117012562409111576) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 120952655151152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 990910671452045360) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 927847087629516840) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449384) (lf 1044909887320260616) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178789) (lf 134154512400466) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 113262784577614) (lf 15101075617) (lf 15101075617)) (node (lf 14765605004) (lf 8855446054063609479208) (lf 14765605004) (lf 14765605004)) (node (lf 1639378441600868458) (lf 1044909887320424456) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624500363) (lf 3228003) (lf 13624500363) (lf 13624500363)) (node (lf 11745452171) (lf 864776900026007568) (lf 11745452171) (lf 11745452171)) (node (lf 135804250415315) (lf 1008908577555513402) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 91263223513124) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796951) (lf 85767544340504) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555767837) (lf 8855446079352376918102) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 93462246850602) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 1116985074618007587) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 9150368772665060474908) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1826896) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 16375513144) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 123158389325908) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 8855274920576303972398) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 8560235080896750436360) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 3539313) (lf 1187981) (lf 1187981)) (node (lf 15839232140) (lf 864786795630805008) (lf 15839232140) (lf 15839232140)) (node (lf 6510288983) (lf 136352327729236) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 127550328537124) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509573) (lf 12885450776) (lf 46731190509573) (lf 46731190509573)) (node (lf 1405189058262908968) (lf 963865983540641816) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778331) (lf 118760074371160) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 11945787440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 837769597188259894) (lf 121508719730843) (lf 121508719730843)) (node (lf 5839118407) (lf 1008892084881096732) (lf 5839118407) (lf 5839118407)) (node (lf 15638257831) (lf 16375513183) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 12617121852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1008926176385433690) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227623530515) (lf 1080959575597416494) (lf 63227623530515) (lf 63227623530515)) (node (lf 62129722695761) (lf 108861046964236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 3506557) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 105562780631056) (lf 62125695688745) (lf 62125695688745)) (node (lf 136904298930391) (lf 1135043458425127032) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077753) (lf 16375513124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 783715955829489692) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 981897974504865816) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345441441) (lf 1044916484390510612) (lf 141302345441441) (lf 141302345441441)) (node (lf 9335178535360133824700) (lf 14093533232) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778273) (lf 107215270133818) (lf 778273) (lf 778273)) (node (lf 7047159879) (lf 8855220874082240544808) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803303) (lf 76974940848136) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522841) (lf 13556645962) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92368171745412) (lf 3424599) (lf 92368171745412) (lf 92368171745412)) (node (lf 57728185999397) (lf 702640708586242064) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972369429) (lf 1008911881861857334) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663525096) (lf 81369229623316) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82209907356971112272592904) (lf 878294295977984016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16308920467) (lf 1116971880478834704) (lf 16308920467) (lf 16308920467)) (node (lf 121510733373595) (lf 981902372551442516) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 1044926379994775590) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84628054252200188107210760) (lf 1134996726765027356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 1135030259721961496) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 972875382422962226) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 11946033202) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 13087801428) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694914) (lf 1008911880922333224) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 134154915053656) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 134155988795496) (lf 286725)) (node (lf 2214830105) (lf 123158188548192) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 8043708250025619996712) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 846751500763267080) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3539291) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999369) (lf 105562780139536) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133264076821) (lf 8265123229802647207990) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 115458653700116) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 878304191582781456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220147) (lf 8265123208911926280208) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675162) (lf 1080983764853276756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 7453331373773036159014) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 878304193193394216) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 7600815248872875294748) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 120952453587000) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 1044938474622779448) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 9298275998224501112872) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 108860778528776) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930122) (lf 3195245) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816082649227) (lf 6715371526736136437776) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 113262583251022) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 93461709930532) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 837761893560287256) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 9298167939321234718810) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 972870983906426922) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922748) (lf 105563585937436) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 14496292952) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 990902974870536248) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 136352529055828) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 981890283560714286) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 8707908112678497615880) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9150368766067990708240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526426882073) (lf 1117010368217940054) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 120952453529636) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 13086916632) (lf 10537312403) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 105565330522136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827031) (lf 9395757068) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 5369167920) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719763613) (lf 107215270101046) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217821735768159698950) (lf 8265123215508996046876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 122609640030288) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 134153036005436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1677795333) (lf 3162451) (lf 1677795333) (lf 1677795333)) (node (lf 57727112241189) (lf 1117012565295038554) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 8855446057362144362542) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 129751768203276) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124826914795094032) (lf 1116998270368808976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136354476007638) (lf 8043744299713359953998) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950812216) (lf 1098997064119549988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945346069) (lf 107215269888028) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 136347495596056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 12819185706) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 974959) (lf 16375513136) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 981886984287633466) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047094281) (lf 7896026211044618059816) (lf 7047094281) (lf 7047094281)) (node (lf 136904835899561) (lf 666607517010395144) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522845) (lf 15570108496) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 990910671452045392) (lf 155659)) (node (lf 6509830169) (lf 136352327729187) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 9298086847040151207976) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 1044909887320358920) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3408225) (lf 5033517067) (lf 5033517067)) (node (lf 127554691580040) (lf 981863889643962384) (lf 127554691580040) (lf 127554691580040)) (node (lf 102762974726248130400632852) (lf 105565599203386) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 927848735286345744) (lf 87970662170760) (lf 87970662170760)) (node (lf 16376103090) (lf 9150593946049359642640) (lf 16376103090) (lf 16376103090)) (node (lf 53332555817045) (lf 1135030259721961556) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332443) (lf 115459861659686) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361555) (lf 107215269986344) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 8855193845887406506012) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 13289119814) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 13556596792) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1135020366734786638) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 819750795330633774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 120955406614536) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940491) (lf 3285391) (lf 9731940491) (lf 9731940491)) (node (lf 15906201741) (lf 756683907872915472) (lf 15906201741) (lf 15906201741)) (node (lf 9076798002144061472918) (lf 1080977173152399438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114405) (lf 990885382684229668) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 92363473354776) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161174) (lf 1080956277062172696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 9150666047623862812768) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 118758665027626) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 107215270035502) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1080969474155085852) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 14764728412) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1044953867785797688) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 1080981569252753494) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223377) (lf 1135012670891589678) (lf 6510223377) (lf 6510223377)) (node (lf 16040943823) (lf 9395535884) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3187075) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 8043600150440423374864) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901717) (lf 1117012567241195610) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 13288128548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 123158389325848) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 12885590040) (lf 103916399648939) (lf 103916399648939)) (node (lf 106389051217826615441096736) (lf 1044912086343999500) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139104664527069) (lf 12616958000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730829) (lf 107214598209590) (lf 121508719730829) (lf 121508719730829)) (node (lf 963883583311200390) (lf 8855446047466539712540) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 1044950569250971730) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 13288210502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751668233) (lf 3293523) (lf 2751668233) (lf 2751668233)) (node (lf 31338833174537) (lf 1080987068958376032) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113218) (lf 9298239972726016966702) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132507192107241) (lf 9932406804) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 12886237251) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920813158002606098) (lf 8265069165716397735952) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 9298140911126400680014) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554777) (lf 801731996492890150) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945329673) (lf 963859940924637212) (lf 48929945329673) (lf 48929945329673)) (node (lf 173731159187514) (lf 1117010363385823256) (lf 173731159187514) (lf 173731159187514)) (node (lf 876647) (lf 1564720) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 127550328799280) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 1080966176089964602) (lf 1564833) (lf 1564833)) (node (lf 1477237858288320520) (lf 8043618178033072422952) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1080992019110461608) (lf 9127100424) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473695) (lf 120960372670546) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1098999263142838352) (lf 1204357)) (node (lf 15100813469) (lf 138551351337084) (lf 15100813469) (lf 15100813469)) (node (lf 15906463885) (lf 8265123222106065813544) (lf 15906463885) (lf 15906463885)) (node (lf 68727060930661) (lf 9127264264) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 1134986279256260624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 103367511432038939215151126) (lf 1116998273187381306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1044916484390387732) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 963877532305375248) (lf 1812111379) (lf 1812111379)) (node (lf 16376103060) (lf 756690501989793816) (lf 16376103060) (lf 16376103060)) (node (lf 51133398294557) (lf 8855419057754612645974) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 129753513033766) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 864786796436111388) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 655423) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 14764703800) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 119857706909780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998051014) (lf 9297978763947629002798) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484325) (lf 972852292208951304) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940485) (lf 3457393) (lf 9731940485) (lf 9731940485)) (node (lf 15839084684) (lf 9297915697060171284496) (lf 15839084684) (lf 15839084684)) (node (lf 5973401685) (lf 119859653066836) (lf 5973401685) (lf 5973401685)) (node (lf 8121147507) (lf 393252) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190509587) (lf 107214866432024) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136297) (lf 837765192095219736) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520860) (lf 12818571320) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 7969903260431649685546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 1080959575597277230) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 15839256684) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 1098999263142838328) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 1135024764781297750) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 9150512897748741242926) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 9395699724) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664227982) (lf 8264979093723850162192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288921) (lf 1135030264285593696) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 14764703780) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 138551552344088) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393243) (lf 131954281152536) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474265) (lf 14966489108) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513900345131196) (lf 13288128560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615890572) (lf 1135007172595253302) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5973352519) (lf 864786797241417768) (lf 5973352519) (lf 5973352519)) (node (lf 7584161833) (lf 1062977062656868447) (lf 7584161833) (lf 7584161833)) (node (lf 3424537) (lf 127556637229126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 756683911430455428) (lf 3539285) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 1117024662070427760) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056095482002) (lf 105565330767926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507124990184) (lf 972858889278455828) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 26940249612297) (lf 878287698908119056) (lf 26940249612297) (lf 26940249612297)) (node (lf 16308953267) (lf 981863889644453904) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 9150666037728258162766) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238745) (lf 91264834207782) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054144109948558278664) (lf 1008913529384468508) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115557187741) (lf 1135026961187029016) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 129749620613168) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 1044953867785797680) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 113262583898190) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 105564391243816) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 747672308155727880) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 120960775323736) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062800) (lf 963883580894396494) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15839346828) (lf 9150593959243499175976) (lf 15839346828) (lf 15839346828)) (node (lf 1639378441399517284) (lf 103363220307976) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 8043483056850111528976) (lf 15772016811) (lf 15772016811)) (node (lf 119311441748119) (lf 1080966172667183162) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867093) (lf 846767993437601828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 981870486713761816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 11408900138) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 1116985074618228776) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 864791194482688028) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 14094426194) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 108857020432440) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 131948912214051) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 9150422825756193669166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 8117540244724680163336) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3178869) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 783705505637187600) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 138551351017556) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896951) (lf 103358120001572) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981046451145187346) (lf 13087801368) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11511308765289750265880) (lf 1008901980485435416) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778327) (lf 120959097626716) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 972875381952888880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521223348365) (lf 878304194132918326) (lf 88521223348365) (lf 88521223348365)) (node (lf 6912860231) (lf 1080949679992766492) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 972886377539240006) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 118759872987196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 1080983764853276707) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222141603906) (lf 1116988373153251374) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695729) (lf 9395896332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 963875883037933584) (lf 62125695688721) (lf 62125695688721)) (node (lf 136354476007638) (lf 981897974504915022) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528305946681) (lf 118753162035236) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1008919572671741976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942040) (lf 1564708) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445872510601273245884) (lf 14496235568) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221207) (lf 927843788759089210) (lf 221207) (lf 221207)) (node (lf 5973270537) (lf 9150368779262130241576) (lf 5973270537) (lf 5973270537)) (node (lf 132506789404841) (lf 7969624018563054534664) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375389) (lf 118760812511306) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92368641532038) (lf 3359067) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727112224777) (lf 756683904919994384) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 1080969475899916342) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 990873288056438804) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072140) (lf 783715955024183312) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 1134986279256752144) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139035) (lf 1008923970718318676) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284696) (lf 11140530214) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107194376) (lf 1135014318951071772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 1117024657037197336) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 1044932977064927282) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 118759201898546) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 117660630409302) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 1080969474960392232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 765686706665242632) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 127558113624156) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p33779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11de1dc847688e30ee42384255845609521e9c3b507a512c62a384b0895f151c25744ad8a8e12b2195c3a106550cbe1d0832e860708bc18142a9845a0aa21eac3b507a90f461da83d0879b0ed41e643cf876a0f3a23ac3b908e912a62a384a88957151c25543a7873a0e9a1d2c39d0749158e2a18562a243192c815450b8a8a142a283c5450a0d14162a285048a13151428445618a8615822afc5430abd15962a18564a1ef0ed489050e9877243a22c9c59321ed0e3e10a838ea0b7151c82d506587424192895c179225322443ebc8cb0fad0b5612a825b0b820b52893c2d101c2036403b47eb8fd6079a414c8cb10513c6632686749e1f3c3c78c512580ae447c12c51238b8a16f437e512180be171c1ea511f81c20374017511d8b0a008c12c511ba23611ec2448e86a2373fb42418e8888e70ee42394f0f9e1e120c7385119874603644635117830e06ba88ac4831fdd3fc62418ff0a22716942f851118416443e44c81af0fcf21043f3510d831a1c4422c84f0a2171c641b045558a761552884c5bd0be112e626984cb09722db2883c6490c8e1652882c8911193232c46451038a76082c28e8550866f0cdc594833917c50cde19d8337168d44062de85eca1ff3a447fe847d1fe911ce34b8472a1e743cc5ac50fd832202c40e850fb8f2e18cc3ab4473825e11ca87cc3b70c22165287bc5850046096a1b1c39f06c543d62fe80870aea0a5c450880f907e203a879cc01066a3202878c12508e943be00d802300ed43b6020814b003e01da875c05304b543a62a2854708dd439e2e285c10f09439614d836085df08a417750e388fa38b2870c2df1899437e1dc812508e5437638c8362a1071e5c84150db877211ca3dec88b0f794366020807ca1af0cc40af807ca1ab0ed42dd83d0908708ac2de82569023210c40842c981960b221b2c39f06c9434e0c981d2a1a3084c05c810c85af0e8c16b50cf873a08541d250cd85a6432e32a86510b2939367fc83e11fa53926726817502de3922726ce5b02da39321d5c7a70755432640387bea18f431c70280f31ca1431e07a80f91bb539ce7398e0502de3d22862c7770eda1c0a861c78b0e7141061d885ff2082089c0478298a183046c01e848320ba42fe3e781408fa3222c3e850bd8b02160c392502d8af215ec392489d8b8e40b2405c4cb0aa110ee2a180db087520163d385648f931e6c3ad415788a608443c9853b0c820e6c0658343111a224c47188b90fd2204447087c9116e0b1c16480ff020219ac33682950b62012404380330bfa166414c880d1016222c46287b5113a20140088575048a055c35f81e70ed606043838364a1771e9c10e83a8858f19041cd82df01960b1a459c8d511ae22ca85cc0d902190e3e1c790b78f360ea285ac53b0f26114c2a950b38b3e00dc11c50b1810e41e2436c59f10d942be40387f4a15b38a43318e08a1571c4c3ca87848acf1e9c2b350a982ea05bc73d481f811e0a5a088c8cf103d042e08881ed0215429e16e8abc8acf150c10e8566a14b036c0844edb9db6168c2d090089db73b6c2cf8edc863f0e6418f50a3876a016407283d485ff00bc81882ff065d42864718810a13f14ec2a981ad213b223c3f0c8d70fc1426e26c80808e271c543898594a133036408750979d723bdc1328e0aa12b182432c425984560962816c22b2059424e1ce87a1075542461ce83aaa11f0624279508d8c820b74336508b8c8208f416450478a920394823508981b2042a44ac8971129421e0219049005d4216388818d0695420e3238784a10315141cf87230f09075e10e83aa83ab07540f481d6a0eb15d483a861e846f167411b47bb8fee23443dd507f8c9a19e2382c2230fea08da380c7050ede1c0283ec7970ea941ee45487f8a0f300cc07980a4a0ef09e411a5075914a233c44d50738cbe186a838c72d09161a92837c0e900f108ce1118232a0c7088c831506d8bf6186a835c5fd0c3541a6397861c915323144544fa19f420f647d450678346052a832c6d502c60cba11cc2230471418e01d8238a0c3007400a8078a0bf19c433787848287120c08d8142a0bb168c11c505b8daa058c25650598416079c2a887e911c622323e7c7fb115e1f3a82bc6ed0de61e1282ac1550d76414e0be90518dd2413e3ed8897119941363258678a09707b40f582d70efa0cc2463c64d05ad02061cc81530d7a0c84374882711c6231a03fc081002601fa33ec5430acd188637886f90f091876310856b0c3919de33b87710cf94126090811f0405411e32b843aa08b0e8c16a475f8a92195c21f475d8eba1db43af40098012000c822484d8a9210ea421c8e311611eb6467884c800f1eb44214001800e00042d88242900f233c40348a3800e000c2fe829690db1cbc30f47b38f6621b23d7c7af1145208e3d98822a08b17ec200504390a22314435480390062344410504188021edc406503f8c3e40f642688cf11492156468880285a30e8c16847b78f6e215281dc80311a2202281cc78f0dcd20064678800a06f224c81ac8b90f9140ce0ae8161005d40c60af815b005d0ea61ce83a8a05f19e42d2867aa05b017c12d502b8a8a101421d50299066238c469502780e601d40175025899a132c25a8b6ea04707ac0f981d2a04308ac011858504b908d61118234a03f283448582df135d407602b805b0405) (ReplayFast.packedGroup 6 0x19e28dac217236947e605d90a4a3ef0104866802ea3eb44342a851f383ea043a8b7c71722dd477e3198678a207082c266813b23be440a8f8c7e1036147be0cf8362a3db04ec0d651eb9102223a8f4c0cd01fd429e31f80cd214d14ce3cc8532a3cf1e8c83851e58f2e18cc83f4823a3820a6c1d481e903da46e23d8c779231105460a8814f05de208c3d851b7830e46da0c7c18f032200ba8dbc36b236d478e0a9817ca16f086485b51e1a06a1fba84fc5d700da427a8efd12902fd47763b787770eb5476e36687848d231a443c251d9842a475e3d283a8a3ab1dc416b51bb912a15523f8c19323751ede3db87f0a3a7015403c51d18c1e0aa28e7c7170a4e1d6a8e6c7ab23971fd411c51c99122471e42483f0a38b08248e1864386d6190a8e1c51f0f1a118a8e0c29b0eda1dc41b281f5231146fe44988b7206a223485082e10196190484682c904e604028dec52f0eb5055e16f8156a3770a6c8dcd1890ef20d928dbc70d069946d63d18564a3671e8c87a51b18f4a19ea8d7c84b112546b6123833103f6231a8d5c87d093146a60ca916ea28f451c33551a78aaa44a40be51258f26449485a51a580c608ec14751a38f3214bc8a551a18fae1f1a05ac075016a042a8cfd03106614676069842ea3371c8c28551998562042a8cbc62f0b29465605a80ad005d464e31a86768c871c340c383970a3e1e34105853b111a223c41987e111820d341a581af03621cec39c9059010e17f434181190c36229440381110aea0a5c17786c10c86226a8c7c71d231d464606b810ea31f065c1808366a31b150406987b8a31703648c4c29b2089461e208841ea30b1cec46fc7e711bd460e15482b6a3030a5415b517f81b243428bec05304b145ee8928462a2f316f412c4533842e14cc2b251778a5e159287ac21721e945268a48176a2eb065428451738c7e10b28b8c4831fc113ce38584f2a2df1014284516da0f6187a8abc20b22ad45ae05d821322b545a6204809ea2cf10148235165880a458e0cf87230a11458609d81aea2bf02f4086515d82ee1f74443515b81b604328acc0d92089455e85a909d03614556318904ca2a7036489b51518b4e17c28a7c0bd0849453631f83bd085d452e10d8564a2931f843ea5147a27615528a2c3bd07e1450e0c4870b22831164278513f8a4a11ba89ec4632277225445d513981b20a6c89bc64d208944d632b9044a26716f4875509f8202427c33651318aa2449639d910d9182223a87fd03702010eae1ce83aaa1eb14c42b2480f901e1fca879c89b111943963dc888ca1af085484850cd809e014410150c183ce227a853c0ff0cd6427e3e588bca137192c21e508f8c9619ca845c0cd0201420e3c690778a3e1542838c63520fd417632682d2907720ec44c50598e72167c39d4157873e055a82ac22721e90bfe1d082fea09714ec82c42d584560b52820c3a121ad23a61d190cc91cf082c84f48e5898e4152471c22b2249238688d90fe90171e4440540818672020246bc59f20e1235616e908a91a30ce484d48cf8a7a443238ac7152105232e047904085930e6c16448c58746439219bc33721e522e617090a6900b150c40248978446430240fc5ff103d222e3d28678910b14f4847484183de412a0ebc7a303ad154e01e905c846f088c11b44038b3a41da176c22905d908c611182308533089c14c4297844e0a5a1d8c3b10805118e29d855286430e641904245844a0912120c2250481090e1128242847f089411f440187621002191c39906450d261cb834885970e6c16542f184520bc21d9c3b308c50f1e1d783c688bf0ecc22f44678766119a230c3b308c113ce29e84f2885b150421647ed90821fb241dc841107520b6420882c8fbb21043ee47cb90821f2a0f3c89703cd21d644b88748fcb225c3f2485f912e217a41fc89711091f6e44b87da802320fc008481d907e20723ffc83f0ffd209641f88248f6b222c3da4865911621923e1c88b0f8521be445886e916f22e445b485d91722172425c8b91095204e45c881290fb232c43e484991962122460c8d711a9220646b8880906b235c41a489b91c6226a3dcc8e30f7121fe471887e90f3238c43c485991c62162419c8e31065209e4718826915f22bc460483d915e20f2418c8af10612226462888890a323144284819918a20623e0c8c50f81218e4688862905f2344417481791a2205a2bac8cf0ae91eae46787aa90cf233c433476b91d21daa450c8e50ed5227e473876a913723843b54575913615d23f9c8a10ae91fc644f857483cf1fc40f347ef8fde079a3f6c7f303cd1fa63f681e68f731fa40f340118f7200423dac7b500211ec63d880108f571eac0084347872e0d1a1a5c39706950d361cb834c89e314f427844978a7e125a24cc53f093110be2a0842e87ff0ec41ff43fd87620ff2232c3b308c9154629d85508a9b14ec2a6454f8a76153a885c39f22150eae10e83aaa1d708ac87550f9845a43e286ec39f21b943c61dc90f0a16b084485a512f843242e2896c5a120c542161cb9084918f0e8c46342d387460b4a16cc3a305b110fe2a4843e8a0715142814411876e104221cc549087110de2a48436887b152421e432d87420cb2198c3a106610cce1d0833288df0ee42374367873e0d9a1b0c39f06c10d7e1cf835e84b708ac12d42578456095a12ec22b04b9)) (q (ReplayFast.packedGroup 6 0x494e3588756a07f1b549294401811217ec81f8400a62b00ec01b8ddca1e30a840cd835e8adb15b411c457189ea43c2120cd5f044a358c98e8d791a92354c155803d0232359c9918571262a0902989c5a30d0608d4177880382221fd22b8d3131ac509062b887f5046a15b42b482ef100609022b8c801022215c2991c2251af2358c990c31b1b0145b68b68234a63f04743428464a63b089418652cb85e220943f94dd18c2a0ad230fc7270c3d36b6092814a9b4b15e42c486b29b3f17f430f4571848215c417747af86d6323a3a7c801048508966af92cb1ac608942b685970f5e168c2d08d9f1b7636dc184868d1b02354c131803d1ba24a4c3fa87fd10ce1f4498e848108fa36b43a78da4a63b0ecc0a0849102e2369437b84e4a63701e41454dd18226374297cc1ff03de04323a7c74f0dee1aca112d2f91a9208946a9531384c235ba112cd6f044a359c989931b1b6e17dc6b18261261e4c5e3318d98844b358c6b78261007a4b2c6cf82350ff622bc3fe87d10fea219c403811b044a0a54160881f1b264c5c241868102861a942328519082a36b298bcdbb060e105c15a52f99ac64be42c483051a92360413182330fea201c6b7931b1ace358c11282c1056a207c98b531b873e0e8c97753198dba1a8a98bc4171b254c561608d6ea6270e7c1d1860725dd4c462c1825ca61f08cc980d07b0c35358e9808d6325ba363c1ec8d98a6034c046d9530d9a8200cc6a4530b8f7e1eb4200530985be2ce2983c68b21b54c061d08d630746210c1448d411ac64b749808d8ea60b0e7c1d192faa6071624154530187b6366297fc6f70bd5374608d839f07424b2c181868d1ba14bf604380891ace4ba46c952fb857a0acc30382a88f5f36cc2ce8d5e8bb71ebc2ed52f9873e0e8497bc123060548ce827817890230b7c919881105914bd616f8c42a5e716a43a786b2a5e30aa415a52ef812a0aa2976c08701494bae2c0825ca5d30e7c1d192e78c224b9604e82a891af4aac46b52e38fea08ca8ddc5ff080120ae8dd882aa5c3168c11a52df898e13645814b05960a2a542608b0e90df21bc3fe52dd87420e8c96dc5c700be097296cc7f50ffa1fe43d687c311521004052844b0c354b5e24d92d580aa0f4a969c7fd0f8602a2968c7fb115e1a82967cc2b06722ce2966c68b0d654b2e1cf83a1259304bc34b8302a58f02848c052c3a586320a962cc7706722d3a961c33916b54b0611892bf8f82029295eccd925770ce463f50738b3241ca95cc08701511f063e087f8a56f00f40a087cf04694ad624d90dea567126c958c5bb07a54abe342811d07654ab611c86a3255722bc3fd52a98d1643c2953c3a107464a960298254a467190491952a3872e1c3444d522983da07d491452a18b060f4494e529f845a08ac169529d88da12c2348c6950d214a6e63e844f15954a66386873aa52f0bf409892958d160c4a906c02f223e4832949c03d04614a4610481b0a51f1e8c8a5528da08a0b5c14f824b0b294a2e35d84c30dc54a2610d92878f4619f2942c1f30a154a0e3b7877d0ce948b610880cd245a1552940c0bb0426074a93fc7bb046944363c6910ca4fb1e7c37f527b81aa035c01751778f3245da93cc1870e1a0d2a93bc52f24ed201610e8804a4ef1e6431d83810eb549d63c6851108c547a6108844923d149ce108844f0aa949c610c9092a4df147c0d85267906a1504933526d8ffe1fca935c2eb0d360c5260ac51f182949a613d8ebca4cf18fc450518586d64612932d26524ce3b2413b8f4ca4cf0a1413f8eb2a4cb381470e82791bd9498e190882d905a2262930d031005e0bd4197525f817a44ba843c095045a421a372c6bd06721b9292ec5190a2e343a92dc219070a0e92923c339248d0c8619c81530d7a0c8292cc4c316d9495e26284db1a3d495626b84d509922d9a25ec4d709793e867d08faea4a7058c25851a7841e469a591c51116454946385917aa49f083c0be44bd89aa12f45b7524d8d761b9a923c153248d04b609681290405492e020814aa493005400e807ca48f1e4410784d9234d328e386870b194542de10c88778f4a4242439c389216d1f761c483a6891f123c439887710fe1f7427881df02ed49161cf8193040533de294856495e72bcc222845119ed2bce589844315e5490e3d2904ca3c701ac8f152418cae039421e516981be45a22fac44f08822bca2f9c5f30aee17d291fc0cd041211248e1923da06e03fa853c7930422429a91dc0e104a20b5a8f0d1e101fd439629d84c102aa43942aa52218cae488291cc2d103f60cca91bc06b02f948d6385873aa4670b7c335523182fa1f6c4155213a42606ba917c04100f148b6216922b90ba224a914c0c503a1489e0b184aea21b1544886873898af03340658c56a2f71e348bd5225a23e0b5a911c3b9076e1412910c0e505ad486e202921aa35746ac42d521f8fda218290ec1590d86430290dc76d0ee2142490cc1f51099485e848876f0ee2481290ac8df0361484e3f28838a30b061c3869185036146868d080fc8fd31f5c3f4521191be1ce2907c2e100d243fa906c29d2089482e1cb88330f720d2c0a6920985d60cba903c1f50a11480e12382d305a21df49015205848e0b5c901c1fb066148062e3805f07a5208e1ba8822a26b039489a51ff8f6a20328fec0630476172c14851fb8826) (q (ReplayFast.packedGroup 6 0x20aa24cc3bd0d761262415c20f105550de3c98554a86b054c0bc54318ba650c2415c32109b220aa726ce4d1c5950362e984db281950ce2d28292a4ff49fc038543189aa5092a17d04902c950b62218caca85702dc8185429888631d2a13c6bd06721ba2a12c793278a1552a11c12b04055086827817ca83f1ccc3978fb6a83b067c0cb8474a83713a423a84aca83313643c8941782fa413c373541582c60cc2a09c7c1267150462fd930ea81f1374381540d8f1e02023a7c74f0fe9502e00f8078a813113c3c89402a80f10547f2540589ae49ca451c5fd0c36229445688070ffe228c11a5403842213542aa9037a06e03f299cc5b52671500626d8080a5c7205c3fb82348f83200497146eb807606d497641db8076000c0dac7c1046906ce7198fd907be3fea0bfc1b303b206d20bdc6eb119a1f6c0bf81db02f54ffe0ef81aea7fb147c8e1909d0369428e87b90a305a14fee1e880e105a14e6e9f5805f2735495e85c9256a7f30d3c18953f78a1a10929fac33b16ad4fce02d825aa79f0a041348de896c3130c2678b60a4af4f3c08644bd897a495c5bc53f180a212c29f7ced51da20f946f753e7a7ce2dfc68884cd1a5d4fb60cf8366a7d7017c12c53e9995e110466950518d7a41448f153e7a7ce2de42658b64a7cf13642698d0a90171af440553e580ba128c1e953e38cbe3fa2538ca711a194f8618385aaa7bf4d5c03f53dd8d7a054c860503b8f22083c26c8554848740ec12153db9daa37bc1ef8ecea38f471c42d4847877a451424c8879108d432601c90c8a7b31dc43be86af0bce1bf2864d3af21924bb28d7d1af0aa922d63c788b4a7af00d46f753d5843619f2895d12b0aa94f4e1de8498a7a307ec08353cf81b619629abc219212102ae26a93570aa9029e35e86e8800702ac00180a6a79b015486a53cba20a15529e4c19306c522d635e86670dd2232445a53c781b20b429e2c893116e199a9e1c2cf0cb14f0610981d0a77f01541e8539b8cae4e3a929c7790ee2494a987c5a1261d42fe01d90bea41b4a7c906528da1964a32872c20f21c90bfe2c782fea633166c98c539189ae4e6a405c78910154cc60199330a4a31444928522d889248b2408c6411021429e22590a6a4df082c93751e3841a478a812c5b72721252e105894a897312e4812523d842248f29b8c51326e14ef601d8234a77700f411a525d8a2649723f8c37f0fe14536221914ca287145c8a148d587362352468c79111a14e2e0af938aa53b1b3494e53b986d649e293bc71924ed33de10b8cf6a387082c8e1516f8a5645ba8d4c52d2351207e113881e83af0e740eb45538446154a84dc0db21354ede0f481f502194ed64ed8a1706d625929d9c3d91d9d4ec69328275050637d29d7c0870bfa0a5a9d6c40901be10e2913c6d5244d4eae2db85b90f094ea63d593a78fea08c2892c51f2249202e265880a863f1af418f53a585364cf29d1c095012241129d0c463245610ba9cfc1950a0d4e7610b8560a73701bc19a924ea7331df43bc8699220d4e5e2c2857d0bd533c638d8cf0a72b01741e752a19c5a0f6c7e94cf1832a11a4296850695e3007c0ae92a095df2bc4577844508a233c2577caf115de110c58653938c1210429c8c6010b4a1652578c44f089a1104578538f8b7e0f429c6c05904054e2e1268330a4d30a041439268a713111465653878992135c5454b7da70e343c2688b7ca70f132426b8b68a7074e0c9c2d38501e603e472a53859bbe03d470653839eda4e0671b80f11cd54dfe9c0938307c24dfa9c1d3811c520f6471853819c4e4dfc1f38fcea6ff3f9c1f383db1fad49662a480db0405252e2898550929325244a5859494e31b5c92b9258911322244354a5394a613045384d1f8a7614fc68f5025a04a2dec81284bb1a3d4df63278594a6f714942029379a43615940f481ed0a121de4426523d85be032c229923d21694dde066844b0c7e10ba9bac68d0d654dce10d810ca2bf036c10c915ea3f3084c8fc537183121efa9b7c20b035d1efe10581b0819f033406787bf01494db634182eea6d7014c03c536985c2040299fd33f177942be1118553215e207a3e7c7cf02814d9e2ec86a2a6cb120c3515363983a110460552aba55608d20a0c03d02814d862fd8574a6bf028415b535d8076100a90fc68506360bba6d4d21f08591fa63f4817688f3015486c40d188f203446d4535b81421072831c59d20c54d663c8855126af441437453558d061a929a9c33b11c94d462a3854926812f062a18545178234242898d0ea69f0274308841081a3150c2a384e0819f033c06887aaa69b0cbc19882f716ef093c2ca4b1f963e4d345b8851f16ed4d36289851916f94d2e3c98453216a44ee89d866ca69318d433a534780a601f29a2c2c104854d0e2a38545268543a634590e8a6870494238534180aa0f3a39ec78d0e794cfe5e08bbb8a222eea99ec723033e0d9286ec22b0519202e29d851b0d3e202c88286e696470df486e4b1f963e2c8c590533b8f3a1c0a96fc79f22952c1696f8b04a673013412152d9811217ec96c533784461ffc2a947cd90ce1f3299ac7170a054cce1ca82bca66303cc055532f857e4cb615b82bd06f20aa2995c08901494ca627493250f3a1e12993c1950a154c9627486c909c14c8e1d986a309221b5c27250bfa17e44b298ec7770ede) (ReplayFast.packedGroup 6 0x4f2415a5553aaa6312a9e4c22d25de4f242ca5557842e19f2857c2c1215d5556658806b088a38daa25d1e30f12512aaa9c78f20a230aaaa8c66f29fd553eaa78adeaa8f551c571554f988a0b7c6625547aa8e334aaa6cb5909aa2d52aa4d0e12a92553426a8cd2aa9b0b7c26a8c48aa971354586554989aa2b8a870cae721c23362984cb5726122a1aaa3c2df189154669c48ae29a1b136c6864c638982318a630c4d9098e31829c2ce372a323ea29c0d385270155162fe930ea3df47bc87c55438972139c95048d18cca2342aa0c4b909ce4a84a98d201051552be1c8814703a151b63bc877d28d9417ea8094af0efa417c05e919328c20a24198545f8bca517a82fd50100e652bc3c187790f021df4a7a828d20be54c2a9fd52d056d54f60c39450aa771e2466b5537807651e2a7ec3b7083d47f681991fca31b32046268c9719620e640c3918ca95f5404a9894ff0c0201cc86e94fd051a53d4a57877d28c254da8fac51f23e943c61bc82f321e152be03a877d015a52bc6815537a90654daa9cc6ab05ee0c3aa9bd4af0c724df2a11c7830f02049ca11553587220af28adc21b22b5460604d951e85974604165553389d23e52a98c0bd2a5f0adc15e952d86f254ae973841ea9fb53f432c85c1051946be8d783f0aa53083ca0c5527807a3a22a57c3b5295d391e5d68c9306d6335a71dce470cca197c71d4e479c72198c72354af876e52bca92c0db0871548e3bc82ab06c6547aa90d2bd16ad52c6105820f1635340e9c5926096df14fca584b6196c2131426d84d11a052d865b08b67096e2dbaa8fc60b05515476a8d8cd509b62d52a8dc4d709aa2d62950d2a11fc554660b68e94aa2f489c25c55158b4e527aa89c015230554462df83cca7a307ac9e8550f99b62ebc1b58c94aa1b2d6459c8b4d16362d443c8820b29a943ee1c986ab21f5542e9c582fea8e75224a3954bb83d652ea8fec77d23f9542615b82bd06fe0aa2a83cb55040e2eb2538c01d055112e625c925514e1541611682b6aa07182c15b5501817a042a9fec20b27f953fe2d2949ea9fb1e0c3bc87810ee24eaca4f85790cb152be2c294ae998f331c65891ab190153d63c187790f021dc4a7a54fb8f061e04049c0930122080a556cab108822ab2a7cc05907a153de2ec8bfea9eb439c12e54f388d212c2a78c44113f147ce0f491f296470bcc59194ef83e60cba686c4d709a23432a76c025029553ae19c94c2a7db08b41178a0327da276aa74d4a9138551562e59454a7ff04ec290878d099a4ffaa30c1eb28c1539e1d58b3ea9cb40a494c54e38fa6478aa70c06302f9427628f909d24dd537e272855ea46748cc37454c38f12081c269813b0d3e530a1a3c20b030e50dc41d8346a9bb01f401f810c86f70dec9e4c2fb2791441619c9104a9b724fc19c89c6a47308b4115822f2471216e3be938b20ca058c9c7948709610fae1de84d1233a216c42483eaa9ab11041de94d50aa953662db85eea6df147409d84cd041a01ac227854f2936223c0ef936ea9af0edc20d54d5a456467278dcf1b1fd5534e115828aa9a311a434c54cf842211242aa54cd8b06162432c54cb870e42eaa64c1eb0ac9531e0b184e4a98b4e3c25854c382a61af4a3154c183d612b28f7c2fb23dd52fe318841aa97b0cbc196815f04b152ee0fd810ea8c307ec08651fd89d212ba882c20f28c2441426c879123f952e60f483a8a96f053425854b58c621d52a34c52128d152ce32485f0a9631aec95154af8b161962a56d1290aa152ae0c9837b05e60d8aa54c22b045e0cb2a53c63d28631854a1853ff840e1544448888f0fae1f849ff8178a94b4a8c386836b11a61ce2450c53f22861c2c44088a0a9471484a50d3b906d6061c909549f8b6e17aa8a6c0d322994df6329937ca93b0bec1b1549b8a3a04ec2a79499a25205daa4bc531229552563c187812092052aa49c6a924f9524610e9092a91f04cc188548b848e522aa46c0430295522e17b832c82c312b4254816107a152261dc83b50951521e11783b90d2e1652a42c0a1083d485e90b8247108147f6415924723fa029aa41c2f7065d52062928564a8ff00fc03e547d8ee21df435486fca8f7083c26c946128ae2242a3cc5a1046951de22280cd235551d6116822b278d51ce81984aea8e30dcc1d353b1a7620a049325467a8ce313a261c4c3235551be34f8738a8a351442a7510f88821324105851d221d51062579441095151b628581f309614e460a99390a6df1f849b7546b81a646ae0ac91aaa8d31ce446fc8df035d519e626869f188547d68fa9298a3570ef436191aa9e37401c1ec8fda9dc3519c77082611e35519e13c826d1d4551960aa817682ff04ec0bf5463a4661b9aa30c4d90f221552a2fc62d0ced443e887854ea8bb0bcc832545b82c60ccaa2cc21d22ed1cf68fa873c892f056424b545782a61f5c464817d050a029a8d2d1a5248d5156031828ea22344442314be782a605545f35453841e0834558509da13a1542a28d09d0f7d513e1818312916b174c45a544d80aa10e2a18c44d2861512e3ed88cd014d510e2269442862b0bcc18a54498a4a157a8d5d1ab085d500e3c880cd2805511e3be87710df951162239443841e5092a20c15d08e950fe123828c8933136c0aa8498a87b07cc199431f82a60c7aa1dc5090a06066486d54398f22)))) (q (q (ReplayFast.packedGroup 6 0x435c58f905f098643849849547206e17d426c820d0ef218f4a9a8391056618548a2918125ce202c64a88b50a1a14442848ccc916b1c343c8853b0aa2223444792a311821b6439a480b8102130ca9a860107220acc82f877121ae551c8709309163e40dc8a292e7230208b42fa84d9041a407c3be880b18a645848118331290622d28b0d05f0ee2020486b84c321c24c2458f820d2a8e136481b85f5228a54d430a87910a1a154444788c10a5a328c39a869f1975202e3c887790c7a202c8b085510a1a14442848d06a2c31af43c8853b111a4a8c64a514581020e4426182b3045a54d482f877121ae4c2487084d9163e083480f877903260deca558363204a314ca9082eb02a620ac18f80f9246140de106863d286254d21cac3950ef21dc429a9036963f0204261905f0ee2435c98490e1163e551c8a28f27842e130c1c882b30ef252ac79351458ee2417c04090d721c24c242618b1f2a8e0e4410b82b3045a54d480f8b6f96de3c9e8c0853103a52dbe3bc837b204a451258fc77121ae2b94a9a820f294d22d612786390b2902063b88c8101010b0e321902081030204261905f203e3c9c82f9309116a0204106905f21c2211c5b785f50f12543c58f8c4b192a061c16188390fca32ec83bc52122c140863c484d920ed2dbe423820d20be438431e878f05be17d458f8c3925ea148409d818706d652840d782eb0fbe41945b7954e916b417c80f8081098622d4793c77d07260af415994a9108e180431b82a9002a00948fe8f27204922d682f930901022ba482f8a9d20be211c56a8827234a4384aac8187157a22d416188390fca06bc2908adc8587061c38683970c7a1df49dc91b705d60b0c832832f2a9e053429f86bb218122d682f813b15b9209e54e836b15a902063b88c8120be438498484db20be4084870930918a602041bc839306722c7c2fa88b518963254a718321904e20cc19082c1236d22d682f90e1010240841c9930918a608342fa8789163e0de426182df18724d8445a82b68103417c98490e109b602029b5d4e5236d020682f902107262ba41bc9309234a4384aac8c5309862b9454e8ad526c20adc82f90e12ab20ce4a7f85d301014d860a98339052a182c15491b7003a20dca7a87d7119205f4a2a80a6916b114431e83390c2a22d2810d145098653fc15e4c53a0422b2a147c0cd0196314a040c1530102029c11d88cd28060a3a94ad2f5197546f631d91bca3fb0a3412785951e4f0bdc79351a5840e2a728d0c37906c93c9e0a5830c89873c9c26191928f930e343e44f279e4e1dc4640518d8c6e1652793d05f09861df4793914585260a3402994f4a1f70da481bc63b0eb520ae3c891a510553eaea11802e9f3f0a3401f936a8f9318ec3e446b9a06e118a35bc77921f618cc94d9106838b071410f40ab825e11d2032c065195a4e248a28cc280cb1e4422780ab1f5638647cf8ec30d6e1ae435d8065075e088c2d08ca9046a48b49b087f4a28b0ef47cf5021aabe31fa7d8d4f90961130e3b884c319030e141d34c5786f2513a58fcbaf11cb0b7c5cb48478ef21df41bc87c785e653bc1b145f599b60b7c62744c38bea172c3be8b1f0bca192c7d884c32952216ca259107142a24fc50089f900d6136c35d8155088a211a261cfb1163e192c32385e50cde17d42db85cb0142417c3bc863d20424f2405980c3237a315c3e3893b168e2d345ad91070d7a033422288e509862d42472c789169a150458d863d0efa2bc45a7814b0d3e1484a528b4906f20bec18647c798ae136c106864b0c8e1df44728339185653a463a806b0196441c22280fd0f8e21248a283f118f20eec8198af10962052ca43929491cb0834325877d00d632043c488e520a253a463a8b9f18f2441c2228af118ee052c09d8e7c990301ac1068c83189e46846594c578c961de45ac8c57142208348838cb1189a32045d88541088a01ac1cd815301fa1f143dc918d03020de4a4e4fb1a0be2a1c58f91fd0bca19bc2fa85b720be1df47d894a910b6512c4859106a8971dc43be948303d6139433e4fb18c8e1de47d890212792556c8dec7790ee20e4c8de54038fb65382810c0232042331c14551fda0be2b9a58fc5b70b96417c3be901f21c24c242f594ff2536500c58f91fd09b6554c16f944aa80716dc2f594ff20be407c3be8b1f21c24c2494d8fb1018a556a94dc39324a547f619c955f257917d62db905f0efa17d49c58cc723fa192c42d83d12a8547f682f877d0bea3c9e80f8b1e998f00fc03c4b1fa95202cc58f485b8b6e1794323864b10b52c7e0618d028beb13a42db80a120be097c3bc95490cb619bc2f286470c9617d4a8e8f27198e47f4a6d93c90c961de431e877d12762d345aa950d220e11140b090fb08d21a2c5ad8b4f0a6e2c7c34f9016a3fb0ce463a8c7d253601aca014cc78c9618f45ac8a11198e555450a9061007e4efc8fe45f5a0be55242fa91ef95ce2a1c7d8c339159517d632585e50cde196c2db905f04be17d479384db2a993c9e3bc8fb11d8a4c3c2fd85fd1f4a3c9c04b939325ce0aac8f745f5952a2c3c26b85f51f51552687093092a923e5495e83391596557e16f8c2aa343478c0658445234155763c693a0815708443c8844f0155556e5658ae915ba530c54e4cc798ae331c2228cb0aab31e3c572544b99b6512c63f53c98722) (ReplayFast.packedGroup 6 0x1a2c2375583851616f42f555818b0617aaabfc58329f1550eaa18f60aafb0c5c186868d060555ee03d804f00aa10f2ab0cf4d2ac23acaa3bc63f28ed52be1e980591099306e2e985d718354f060f681f501724f04a57814924f550062ec9400aaf31db43bb8e58aaef0e4c3ae55758ef21db433c55738bbe179438955718f3e19f2ab7c5e90f771e7433d414581e21eec038413f828a001409f556d8b7617ba9d4c22304ca01249d4556b8b6e4bfaaadc3b52ab555a65d28c8d06d632caab3cb8518060dac5f64f0f859e3c3aab2c7930f1a336aa70cbad19ae1464665542ba8562ff28fed1fd1f3146ee30591baa917072ca7051a5841a46923eec79b0fb9520e3679482a82b1b3ca45431f86720c7a8cec64523392bc63668af086f71c741bd53f18daa50529f5c5c727d54a760ae929c819f02140674da98a8236a2965c2292595427e228909e82a3054c0a84efd80aa4fc275ecefd04c63af29cdc5c12735558e3379430aac3099c778555f9e22098c76a555b8b7e1652a4cc7910aa12996107949894a7005c00f807c92a72994529895294cb29944a684c71495299626c84bf129129165288a6508b229127b7cfcf07ba3f9a770cee11edd556604d835902560682aaac019004201f2aa9c055271d55362db8658aa9332e45d38513196d525602094949fe316fc21893be9e1f014ca7f4e719e1e52ac73882671fe2401a738ce6f1ce2099c74654dba9b639d2aa1ce7509163d9a7b7ceb91ede099c77b5541915a1872a9ec21b214954ee0c4818717dd544e06c8106aa1b083c49f55078b82095a9e2c29b23414f0e63e833516a9203e2ff880f103d44f63c9913d0cd54d8e179910aa5371e4c9e28462a37717049e14f03a6c6110c2268c089d4b17642eb8b7e9c3b023c8dd4dfd845a0ad23ddc7bb046137de16e89aa9beb09ec6fb4de9862e417c1874287850e37f46fa8de904e237b26fece1d04fa098c6fe4e1da5363872143cf03050e09bc13d8ea49e073c0c74e82731d913c0e13f82651e0553fe2e08258a537099c6fc46378c6e4a6aa77c4a70a1553a67ce84831f2553966f28e35090638aaa71cf671ebe122473a54e1808636b2707ce0f04fa37aaa6dcf6709063d72a67c6810d4952ae7698e6f09063b72a52cf5b294a3822a53d44f09d23d7aa52c3db1ead5146950944f9eb60f94704544b84165142a18c5b7285b16942f7542b99a60b7462454219eb63d8c1f38e08a4a71de43b8875724a61aac8835403a806135426b8b30a8072cb426d8c1ea7d3387c7e183e71f794e2631d9388a7bb10c484a53d19d124f260b68f949f5708bc7d55389817a0b2a055c69701554b0604392c0a6c310e420281a0a69b00f46f252f58d6216aa879cf5b21e63d8a95dc49b09c14956105953ca49b0ce463a5231a5762d5a8fecf9107b23e328f1d4b12a0d46060968470a2c31df42df81612a21451e9f4844d285945162ce86ea9a1b49546868b63099e2dea886c4af097143ce1ec8f56a0bf048c0a550378f26451a793c20723d939e60b78e789cb31ab437e4cc98d5a1bfa64cc4050871315e6d6869897672ddca5493d1015e50aa5bbd4a926992c7ea548163282a520c5bb4a13860a0112507c0bd083d0dfe14d819306fe0d924e2c70d030e237a4e0c29b07020ad249ec0a10565237e46f873a927302f49b9485b85360de415a483ba38620ae41d91b6902b315c18b462f904e2ba2261c01f03410c863c187810c160aa48c080990405020634f84cb0a364432032c0810c6a0194261953485d312c450040658102130c032863305970e4c15e42c389b6478a147ce5901e23862032c08109860a3c16184c301020194a2f86490c8e165440580810c6a0b2c040905f0c8e0de426182b70552418400e94f505150b2e17b906528950b0e0148635057a0adc1bc951e851f18d4a82414f845a0aca032c77119020192053c04d048901960328b55029e019466b80810c960a3c507953b20be130c58f86470c7a1df41068c93175a32b41cb81870e1a15049ee8c7d27160b0c14986352a2601e2032c4c30102053c58f864b0cb601945ad8b4d16362d2449e893908924712032d4b1141e1e442618081029e2c7c32d84d90596019419c80a723260b0e3be938b0102191c261905f0cde544c42d80792a81029e5cf82e920410196040865b29620b0c26c864b0986417c31e80a723261df49c5864b0c8e097c31e85cb0cde4354a89885b00f20192053c39b09b21e4429d80a717462e7c5d2870d0d7a43cca6740a789b21e448108891111a23241748321014e32342e5844910550ba64e289c10c8631ca161cb97135226b41618c38859714ec32586490c8e18f43be8cb319322ecc62780cd0892533c1cb818721ca223466490a110b21ee4217814d02a60eec64184b120ca5054a43823b0c5e0b2a0a7d05f15c6284c50780810c96417ca588a870f22196c12f84d915d2209c54e8abd05d22b6c56a90210a3e0e6c40a80d3030e1c34446904b022244344198321029e4db49dc4b59a5ce0ada509cf270101283e040865b19aa52c45ac8bb119ba1e3428f8f27141e135c2a84a0f941e284c3218c969e4f130c58f4b6fa416223258fc379101718d415e408181020e5440548b582aa5084926480b8102202c10b905f0ee2435c80f84c32a6a0e4479382b3045a2dba405c7710102)) (q (ReplayFast.packedGroup 6 0x47ec32680651ae147ee2ab91faa48716ec2ef8d9107b6350c924807f213610428e9c5410a7a14ec6759243199541bea4f85eb0b7610f2829d5d51a4537363b481dd03ca1d8482948898efa10c425848658c96527a431c5410a7a337a427c47908c240cc0a584b1024616ec34c85948f9b13ec27a8455076e04a40a18dbd0a8214e429d84130a4a14ac2028db51a7236846dc8a2519c233d4241872f08c21a7c6aa8d8d19e60c1437c86990a474eac2ca4479803200ac0a54477802a53b2230c5b90d9a165222ac40b1b7a150429e853b080e33ac26e852f19be0a66676869f19dd04a623b903d053204a46a584610cba150429d83fd109e0f9c4318d4308aa015401f906e825340f46e68dbd053235841f38d4308f2355496c812888f30f9c6a1847900aa19742a0853b0aa61ff4432906f08a911e632e85410a7601046aa85530ffa2194444845488ef40f46e68dbd053219742cd8d391b5e148c3968da10c3236541f384771a850a666dc8dbd1b9a0a6420c84171b5e0f641f38d911a8600fc02a87cd08f2368424d92d7268216fc42680db00f111e61f38d4307b2364423c8d608f9b11fc094c1291b410a6614c8d4b1b2a117c3e68856a07b0f646c842999b7a373481e8d4b07b2364414c91cb87ce350a14ccd3908ee368414c88710f9b1ffc3e68d6088ef015429e85390a7e14ec24d92d72682160c20284331a2a11dc09680172ba540f62098daf091611fc6aa8da107b20f9c6c88d43256a160c96b4dd38082474a6e6c3e31b4d356e6ad84891ba522fe242848b1ab11c1630285948bff150429e808f0bfe0ec224fc2bf25b504a602a8d3925ae126c2c1934108de436c0cc8017025201e4270821b24b111e614c8867117e21c43ff86810b36127c6aa870508f1360e0d181da8c3317ec1fe903d0c3121be6e6849b1ba5127e01e849e90d3007c0a547cda6ba35c2230c4151b29050e0a18dbc88bf150429e8460853314f429f868108bd050e14c85770a7a14fc6da83d907ce0f8c6c88d431b4e015496a849b1b421a040a1807f00f2097c01880411aaa3584241845f10de08da0a1c2991b6a0f646c883e71a860f8c6d3857725aa126c6d08681277e01549f285410a7603a406d81431ae219943e6886910c611523e6c53d0a7e119c089811b2496355224fd367046d050e3408d390afe15f429e85390a7e068c1098203031e00c40208d550906117c3e68142853316946dc82991b220f5c1ed8da71a86127c3fa87fd0ff21eb443288a907fa36548e58d4b1b06114430e872d2bb5360e2a0853b1b05472e2a0853b1112360eaea8454911303d46b8449f8b4a36e46b0849f225a352a24fc5a51b72358469c857f0afa15ec2cb8539007e154c6aa8d831b5e148c6d081251b5a436c0df81b7093e024c8fb45238a7a14fc340847f0a46222422f4d83807e072c0a58a530e0b097c11945238a7a14ec396847f0a450a666b08d831b421c146aa848305324cdc43847059b0636842d28db91ac2165caec8d43006e57446a591cb00be359413287050d0214f429f87ad10ce0ff422f8d9508fe576e20a8daeaba300dc340853d0a7e03cc89687f50ffa219c3e18467001e02928e5c0370d02165c02195d12395576634085a51b72358469c857f0afa14f429c853f279a015402092d91a96576c017811308ce21ac42883fd1b2a10ccaec9048abb701540578cc6aba315fc2be853d0a7e1eb443383fd08ce36540898097005d4b6602086810a7a14fc01d912d0fea1ff443387c308ce003c0899067a0ce02a26c1c5a51b72358469c857f0afa165c2bb8539094e57446d383e51a8601546c18d550082049401780832bb6352c01d912d25b21ff43fc8d950f8622a404e80a51ad2114483555db812657660828cc69b0735846c18552abaf02540174d839ac200f4ae88da709121fe445495d7255a1b7c6c155d78b4a36e42cb85730c3657563318d70aba315ec2bb95d0aba7086c03c55d189360f4c00f90da8123024404b884c87fb150429e85fb07f9118604483fe853314f429f811b08c1062e092802e811b201c046829903161eaaae7c68505dd57363cd83a6ab971e4c231480f844e203aae4c3a10d961e128cbc627232d414626d9050a6a708340349352ab8f136ca1355c180be5702ae2c5e30bba1652ae1c6c90df9407680e825cab83171c1e855bf8da212baadec5810af217c2956c5a32559484e0c39213236d1a3e349868f0f093b4e23f8ed2ab774d7413c87f910320b92adcd0d50b7653e402f88c6a5c74b8c17255b78b7a096a814c70d236e40a439c55b58d121a1c3c255b38e16145439a55b1828e052488f55af8f3a41faad6c5a50bd5463636386c50b2918a6314918cab571e8486b466b8c7e112c33555a986d242eaad3c1fb087956963d1867aa46f083491b55a18f265682ad1c78f08a656844488893119222dc37187670cd9568610884530aa9129e253959f80ba0f4aacec6c9095d56662c085892b3103060a480c103a9566e2bb857b02c25104accc475003e0f4275ecebd1ebd5586ac68bfea52b4a5456e4ebd9ec60fa47044271aac23af413e82711d35565e3028410ab2b170c3c25593a75617aaac8d5830be5563e2de828aab1b2f5c16f8aaaab17480416b86572a21562611582d880f70064010807aa52f163c2c89297005d561ea578436ab0b) (q (ReplayFast.packedGroup 6 0x14f429d85ad093a1504675864b1a46114458387cd03462b5a5dcc21315af4e2429e853b178e349c29b85211b5d28ee21b84390efa21960fd84b0893b12742d68455028614fc29d8ad717720ee464e8a3b1a4229cc4324a3b893a1154652852b147532962d692bb1771327629f853b109a10dc0fa849b22de34825dccad7093a16b422a81430a762d7c5dc83b5193a213467d81f514e61c5c2854c9d88aa1de4285849d0b5a2b5c5af8bb90c960f2c2828129028614ec65284510a562c445398c9c994b115424e864b0b5a2b5c282853b0a5634c25e5c4831aa92d7e282853f0a7614ac6904ad78b5a138422a8bcb035e050c2d687cd093a2d7c259853b17720ed456b8cfb13d62534033852d12e9326e09d94a295af050c2d687cd093a04a422a8b5f0a1a2f2c0d78bb9076a12843bc93271936142c32583cb096614ec2288ad7193a27ac4ba8067129932760cc819d03d20ed401780b7214a409cab68db49937192c3bc81dd0a7629b46528bcf26fa326c5bc4ad78ef2077429d891d15422b5c9be8a9119371a6409d8d649797050c22a85ad093a14ec1dc84e1093611a421b95250c964df448e845114d92c0e21b95250c962c0c2288d1c96bf141495d8a3b886e10e43bc92068a0b140c2828779243112763e685ad08aa04a40a18dbd0a8214fc29d8ce9144a289c24e8cf50d3e33cc3648a3b1b6a2d7c281850517f607cc5bac5bb09612d7e6de81290a7e14ec2a085ad19d21f3424e8cf50d3e33cc51d8db516be115425984690a8214ec8b18c9b144e28940338bb722ea1c7cae28aef01761072033c52100cd28ee2a0853b0b5a14fc6748dbd0f9a127467a869f19e62d7c5138a2508aa12cc0a185390a1a28ec23484f70a5a2edc0338c9b073e2dd4577927119592dd6883932880cf04ec0334a3b8a1a150429d85ad0f9a127467a8b5f08aa12cc2968bb7027606bc0338c9a835f067c8cd406783c607740f2876106d627140d78067229112762d68455025214ac38b85030a1207dc29f853b0a8233a4234849d0e2e289c51285391b6a13a437c8755204a1e123e6c5ad0a8214ec67085ad0a7e14ec67f8b750f9a16b422a81430a7628ec51e8d0f19f61c5c9be8469176714ac2814b758b5a14f429d8d048f9b16b429e853b1a0a16b42a0853b19c2050c22a85ad0f9a14ec5ba8437076a28ec67d4b758c961de43be814308aa16b43e687650ec214ec51d8a3d1a164df4228846915f251b428193270a161a6406d83cb0a1a2ef40f4819d033e0bac7d58c9d277202dc1b5883311a61cec437c615083d2196234937c8f9b16b429f853b19fd16b63e685ad08aa150429f886503d207b42ac821d0a121de44268ca890cb1f34432879f2901019e033806f1b2a0ff442b8d610ffe51e23e6c8650f3e16b429e853f0f9a15648488cc090cb16b46de88650a4a14f429f8d190a5e33f434f8d1a90cb16b43e6845526f220142d686198a8214fc65445ad88aa04a40a18dbd0a8213742d688650c3221bc4028db516ea0a645d98cb096eb213421b81ed079215943d185ea90df18646de8143025212cc22a84dd0b5a219429e85570a4a14c414c843b16ea1a7c43781d719a12dd66de853d03c607740f28d2d16ea2f2c584813b08a201ac69481770faa1f8483b872f0c6a36e230ccdbd028604a422a84dd0b5a18646da486f9b7a14f434f8d2b08a233449ab8b0a8533150429e82988c33150429e949f2aa216dc32d864b0c9a17c40328d731aee167c30c869f0e5a33b42928d7490cb14e42979177100a36d40f6886f1b1221944264d898a8214f46554d6585d6528267dc437109a126c1e481f517f6142a5dcd46d086d16b65dc85570ab214f42d6852526ae21dc672caf708a2341a5fdc71b0e3e16525dcc8050b5b414c2a0937b194d148e325884c8a03168c23f8731299d11562d684050a02115429f85410a7633a44028ca88a0316b42028455028636f42a0853917f632cc28084dd10de339467d85230a421cc45dc83911b19148e22a8dae8a0311546d785410a7616b42028bfb19e6338465986f9144a102c1db81431b7a14e423f8d391b4214042348522996704a46da4bfb825236d45fd86d709d12fee2d6840508aa15044028ca7176714e40a186d710de20146de85410d3e32ca437d1770f321c5c0f794b52b2516b622a84b30a7a1f346b28d89100a414c5a988050a7a333c1db81290286150429e85ad10de373419c8cab17f631ec20386d5163d21be09485ad1b7a0edc0a185410a7a018c1ed806b10de370419c8cab17f631ec57084070daa2eca6e0c76903ba07943b0923290df122c241886f1b81414e29e8cb69b13359427445ad80de16b26c2c0db0879359622a87cd076e04a46de85410a7a14e429d84dd16e2296c6758d05080e36d437c8ccb073a339c32585e92b8a305c347869120ca321c19a8d8508fe3622673c53b0a7a348c2289271160d1f3629f853d0a7634544028cc088ab150429e853f0a76115420a84130f9a339c68a85571aca345c228915b1601359629e853f0a8241346734845a17633023e6c5410a7e14ec292840519d116b619d8dcc88ab104c6dc84151a961f3429e853b08aa414c0948db50286150429f84dd0bd617cc2d685bb0b7a097c6c88d65009a0f1c4228d610ffe54da22ac1291b6a104c3e684550286474c26e92430be2) (ReplayFast.packedGroup 6 0x48dc03190f5153e452c20a953c87fb019c823884d0c9602dc2bd956b07fe19fc29e853b0956348c52f8a6309ba34a42e885cd094a36542fd87b707f9129605b857b2ad612941ffc0b70d161a3433f83fe894b02dc2bd956b095614f4694868b0d1a19fc2ec8c191af6019425244ab816e1a2c346867f07fe19743328d7b094b129422fc53d0a7e36546d08d4b023a119c821845e894b14f429f84a51b2a36846b4811d08ce410c2ff44a5855e35da1ffc53d0a7e37146bf8dcf023a119c435885107fa17fc22f8dd71ada0abc6a74067816e150429e853f0a76019c56b877d0cae129433f868d0d1612ac256843103e607ac33e8b7109a2370c6e58d7d023a119c43588510bfe0ffc22f8d6b0106548c6a644a58efa5224a2083cb016e1c14252937c95af019c05b8539109a10f409483c907961c1425283b708a91c1629e853b0032296c5af93d500f107f61db85a90e09019e033902a825356d4345868703fa12b2033c509016e04a4345877d2912193c32980670b29142605b84a58b4e06466d383e31b6904a63be8ad70955019e3bc806703e61014a77843880cf192c3c187790efa14ec25784ad08624dec5368451123a019c92c84f9017a1072033c53b26f646a44ba822f045a07a48b78367129a29cc4f584d100cd02de0c880b70252512405b81290a4a064405b812916061e8c3b68dbd0a8215840f4821b0a121294671845115d52c0e094937b016d22fe0cc802e894b369c242847b1b5e13d46d04129832204a40a1446988d222fa094c4a5025122fe3668160894b16ec659412982524efc0c88b5e8253064409481439b4e0f5c6c84129816e10148238b03079204a425280b7077206440a1853b1966321c45f8bb9109a07b406d8c650bd62f2c6b84c659a7214e46328d0c990f06446d34c658f3a17a43c2807b17f52f2e849954697731dc432586ff293d2c0e05b8191080a2c0c65985bb25aa2d7a581c53f0a762c0a094c0b7080a04a25afcda7117f0f946a141298a7e14ec45f80b7032236f45af81290a1607d4426877d0ee233fc34f86ff1a3d04a605b853f0a7622fc5258a4d0252050c3bc8bfb086e16ec6da48bf816e064425588bf0efa2b5e3bc8431250a12b245fc0b7117e07ec81548bf832212ac05b84ad0eee40ac427c1f50866142a255c4ab095207ec24ec77d087902de0c880b709391f3619c90508b5b1dc437f449d8a7a14ec14ccd0516e213446d340b7832214f429f856719821f3405b81910252050c6de85ad093a0ed45768299079222fc6da85eb250e192c0f58217109a12b420384090eee118456b8019109d2bb6ab886c9298116b65768191016e12b40f5867d0f4655c425487cd028636f42d683c90bd632ca576c1910a8214f43b7877d0cfa07b4576884d19bd2bb60c880b70ede19f40f584ab076a1b4436486cd0f9a050c6de853d0b5a28dc22a47cd8322156e3cc852f0abd12762b385410a7a12740f581ed095e1df421e8caa893b55c433e876f0ee21e6425795a70b5902de05b88bf032204a40a18539093a4f54944821b0eea1e7c09684750b062ee224ec0b7032236f429e849d0abe1e7c3d187990f99127605b88bf0322050c2a0853d0a7214c42ad867d03de12745e58b5d176a2bb466f84d1027601ac6ac8d45182f01046d64bcb8c962f2a24ec49d016e064429e853f182e1bec68b4c17832214f429f845116021bee364927c893b02dc0c8855b0cfa07bc29788bf028636f429e85390b5a12742288bcb0c961bea5e5c3b90d1e10f4426846f08ea0f24203802b0b29156e05b852f117e04a40a18dbd0a721dc43ba879f0ab61e8c2d6812d087a11c41e48bb98bd636d245fc1911b7a14f40f695710cfa1e8c3cc85ad01b61f3624e84510df7341c694869f1a5516b62a0853d0532337a24ecaf716121a7c58540b7877206440a18dbd0a8214f429f853b1a2a33ac52d849d07960f2425285ad016e07fc06d80df08662c1c2288d230f9a1bec2ca86250186107a37dc53d0a7214ec37d868f0f3a34923e6c53b0a7a296c29f8d15077214e4017846d024a165468288bf0c4a1c546ad841f018a14da05bc5410a7a14ec67585ad109a14fc68a849d094a0f241e58a5b0772064409481431b7a14e420384090b2a1a4c236802f1b6a02dc37d8d250f3a17a43c295c9182e0e8c6b18c87047a319237dc53d0a76341429c869f099e349c69e87970d1d02de29d853d1a4617bc2288b07016e14ec29e8a5b204e042a2d6c53d0a7614fc68a849d094a150467581910252050c3b8864b1a0a16b4a4f8ce7199516b629e853b0df637542678d24893b14ec29e8a5b0a8233ac29f8d15077206440948143093a10f43be864b1a462dc42288d0509a22c1c6ea8dbf275a53641ed947300ea351224ec53b0a7a296c2a08ceb0a7e34540c8814303f656fc257877d0d9a10dc22ac4070b2906462a0853d0a7e14ec22a85ad093a34546758191093610dca92864b160e1144691419188aa16b42a0853d0a76127467581290322213406d8b0708a2348c3e68db495af2f2c6d047cd8a7a14ec5838b7109d201ac2f4807f1a85064629d849d0b5a14f422a853f1a2a15046758a3b07920f2c25184a1208e296c52e87cd02861de43c1864b26fa10d4691869908a22c1c5dc925928462b5c5e3818f032247e4020902722fa305cab68e7095af))))) (q (q (q (ReplayFast.packedGroup 6 0x10f2033c12900ce14ec6408cb8825305f422f8067016e14f429c850501d204a426e937b0a5e3394829839d0bfd04a69bd845f0a0a19f40f580e900ce02dc29e853919ca192c2978129094a115c359450580ce14f49bd8af726ae414a22fc80500ce14f49bd8cb682fb019c29e853f26f633f2033c17d00ce117c36b94df0a0a14bc22f450588be4dec05b817d0dae141435980670a7a14e429f85cd2b6a192c68b845119824d5c58045cd8a7a14fc1ce8cc08a4f56a41fe450580ce12ae05b85a70aee10c496a85cc88bf05f436b8067016e14f429f853b1a2a141422f84ab178a1edc35985a90a4d1ede344868b273d12ae29f853b1a4214e42908d3f095617fe32595b5094a1aca255c53f0a7614f468a876503c6077468e8d210d3610148b28ca106d64d6c422445f80ce14fc29d85051a4214f468a817d0dae02dc34d87650ec21434255861525e61cd433f868b11a620cc2ff8bc5080a10640d78ca108be4ee22ffc6890a7a14ec29f85fe8957019c29f853b0a0a348429e8d15016e1a6c3b281e303ba1edc2d3908f1a3a1434202852d083e2f14050884506d20dac650819f035e11cc2554845a42a430a3dbc17d0dae02dc28280670a7e14ec690853d1a2a1a6c3b281e303ba1d84359868b080a14b40d78bc519420dac1fe8b6c8a0b14f429d853f00ce345405b852b0a7a14ec29f8d150e2e1014a1d868b0a0919ce0cf84ab8e460d8a0bec17d0a76019c29f84ab16d917fe8d48d148957019c0be8d1f016e14fc29d84ab178a56ac6614527880a106a255c53f0a76292c526853d1a2a1a6c3b281e303ba1d8435786ad0d5234849be83fd06d20dac650933d05464634840417da6f605f2246c7170a4e1e140f7856483fb16ec96a417d80ce14f429f8d1916d613440fe955727aa2f0c580813b08a201ac0be8d591a2e35142f490ec83fb14f4033853f16d602dc34d876503c607743b086f702fa2c0487a91a31786346c1fe8369108905f6033853d0a7e114468b864b2691019e05b853d0a72019c0f681fb03fe036c0be81fd095619f426e8565161211442978d290c9656d4979848d0d6512ae05b853d0a7214ec52e8a5b160e349436484511a46192cada878508ae1bdc33985a90c0616541e485cc88af1b242568475002e192c0c88b5f0bd255ea0fec53d0a7605f403380db03fa2c1c05b84511a46192c22b84a58b5212362d3867288af07fc29c80b70a7a14ec06d8b0708a2348c32595b50dae455435941fd894a019c0f685650a1a19f425986d701c6036c0ff81fb016e1a6c3b487610956172c37188cd10ea17fc2d3869b0a7212346a1845700f212c451d80190eee1a1c36881fd209a564a2ffc3db1b2112ae2e684a580ce07b433e85650dae038c06d81ff016e14e421a8433094256d43c292f30e821acc2d3841f198e10c68e58db482fb4dec0be8d0d09d2369a0bec17d080a10dc03381f522de07fc29c80b72b6a038c06d81fb0eca078c0ee87610a761b2484087850e3e10c425684f7083a331c5af443187920ed49bd84050d36126c282852d0bfe12920bec06703f602dc3be8435095e05f40ccc6f70b9905f63be806703f610d425880b70d1607d48b787050d65019e0be902b00ce1edc274817d0ef2019c3db8c99093610c42858199033a07a40d78505264e192c32783cb016e1a6c3b281e303ba1d8429d852b095617fe539894d12ea17fc4f544ab876a00bc05b86f70a76030c20f85a92122556c2558cd2904b15fc2c886b28f6f4dec0be43fd8a420ff22ffc52106d60ff6908907682fb019c05b853d02fa0ff442684390c9e192c24d83cb0f6e13742ff8a671a52556c22885a9141e2c222ffc0b709ba545429e8db507ce174c6d08d4316e617fc87a9495179204ec6aa47b78c96193c05b853d0a76296c691955b08a216a42d38b07083e106c05d92f50a6d0ff61db817d00ce02dc1fe8475093600ac21e937d0e0b169c2e645d18b4e1aca1ffc653079210f21fec06702fa0ff42e8843d07920ffa2e8c0b70c9610c4a8a85cda07a36d21ffc06702fa0ff41db80b70a7210f425084a307fe0e843c2860d0b9a36d42d38b770be11736033843d094214e41d087850c1a0f2c2e6817d016e0f9c6d08d430bfe15943a0945d0e490ffe21e83cb00ce17340be83fd0ba20f9c6d08d4307fe17fe2ac821b1b5e01e424080411aa90ffe033843d094214e469c87850c1a172c251817d016e14f42b292f30e8219cc6dc87250cba49145b98d291792322469583ff29851746033843d094217340be83fd016e14f429c8d391b6a1e1430683b70b4e1acc2ca945914051736033817d09d20ff61db80b70a7a14ec26e8a5b07fa10f41e48407094b1abc2ca43fd94b60edc357937c82fb019c05b83fd0d5202dc29c817d0b9a1294ada45cd8a7a14ec69280b70d1616442c7864b08622224a8a8d29253a07ac22885651612102420a953d204e306c6da417d8ec207940ee853d0ed202dc34584b30d3614e40be84e9094a56d432584312a2a40fc1ff946316e6174c6da43ff87fe0ce463d8c8926ae114456744a58d161a3433f853d0a7e358c69d8d35023a119c4388d37104a487a0bec53d016e1a3425984e902fa0ffe5a9935703ae2a3c2288b7282fb14f409d817d0672419463d90d7174105f605b869b0ed214f40ee81e50ec21b9c46687db02fa) (ReplayFast.packedGroup 6 0x36449c46c186f20aca35fc8330a3e1c340c391b706d64a8c94c905924de1afc360905495af0d441814acf8512554416b4a9f86f24e92539d2bd16fd062e020818a94cf0e640a987ec94c707cc1b14a5f8f4232024a1c38512862d9c374c7a1074d09ce13782730dd1250e1c2894321762d8a4a1c94316561b5c92d8a8b0a9601fc2748d0d089e01b471b4a5b8f4a0e9a525c4492385251638e949c9287097c92d8a8b12ea2c741d58b630f221f745b4851f070a32043d28b6508a642d444788c112862d2c1b5883b25320a546e84943a4b62a2c4a289431046055c59d4a3b843227ae1b983a492eb08541c583a4929b098c1328e04917f37d477848898d961c0a43dc4d70aa921d616f86410f265684229913a89ef13dc237486ba9d239ea432c23d2801218e83284e490a30474ae74803823a200cae7484f8bd219da422cfc31f7a0f647dd4809888618fc8d547b78bc2179c2ca47a78eee0d8a3bad42f04051da620e959708491d962c3857f0bd51d865a6844316ad1d4e2ce8f988e9f161c2bf85ec8e7b16042bc85ea8e0b08b4ac4439f8a624e72121c3a30f4619343c242418d960cba112d1070ce900061cf80011b6e357c2d08243056a1cf412082251af2359c2fe8d6f0e0a358c6c0831b04661fd41858807022236ec14b800f26d91cf6121800126bd141607880a4873f35bc6b182691b0102a601c81a501510e762d093012a6d090e6b78d631abe09840008db707460e7c9738d930bf64c5c9874001873e0e8c6b782430e0a181c1548025055e35240008369074255f46b78d631abe098401d82310ffa1f0c1cf83a30e0a4b9c6c98089014a35bc1cf83a30e0a181c154801d01d203c49178d40848735bc6b18d5f04c2000411d839f07460e741218d670c0e0abc1548d49003a00ec2828bd70462100c14580e9245d14161b481ef07460e746a990fd034a2e5a201c7f910320b8a121cd6306d20e7c1d083a3052a0acc05082251af20d149908c28800335bc6b18d8b055a359c38280011a82012413582b11a924c342828d5e800335bc6c58001055a1c146b38d63056235246af8243007609846c9881f100e4e9a000cd6304760a346b78d631b6609b46c582ad0e0a359c39e8d93103e202440388550fea357c00084028e7b35bc6b18db304da0e8c1ce92e90e0a2f5a121d2e91abe00ec97e8d631ade090c0268d8f0e7a3602121cd671ac61c1413082428e7b4ba43828d990e7a358c1d083a3073a30ac55e831b01ea08946bc473da79a07fc0f7874f021a1cf420b8db68e9f07fc9e6878310991cf66b7877507460e7430a873d25d2366482687050cc6312a39ec78303fe2132382cd630582359a30cc6f722a117fe322946a8b9b18a43ab45698f4a17ca29cc2010a8607c42a485388a6704342994539821a2bba299c67915dd149e2d192ab299d14263c6873c8a0b021c121c5050ad615a412182968a0b08d425587f50ade201c14b44ab8e9e08d222bd3eb01ca570222ac515119d0796035817683c707ac84841dd8d9212a20bec88110f5050e1d186550f0902de883867a80cf1d840ee81e30a7a15043b280b70d36019c0a1817d10c62d740f28bb51956201429390bb0ea633ba0f2c54102fa019c29e8143299632aa0c8d3c121a105f60a18525100a05f403380b70d361da42a0853903ba07943b0845509ba2d346588ca709562e940c8813b067231d436a906528ba0c1c1848d512ad21e6422b44ab828614940be845509ba02dc2998cf7032a1edc3b685070d66126c382448d860e419222fc45119c5115e8de848c88ab050c292880500ce1862218c5bb079906760ce88be828705f405b814303331bdc274414382fa02dc22b814300ce14ec2a084312aa632b49ab91b115dd050e0a184e9033202da0c8c13b09a6518a0bec06716be06449e681428253485439c406788be14240338455025205f43ba87710eda02dc29c853b243610148d48749109a1acc25581f501b61e8482b85cd0a0a34c42288b108b9b342c2288af88a0b14ec22a80670bfe1db405b869b0eca078c0ee87610a0a04cc184830b28d20d8c72345058a7611542ff85cd0a0917fe5e784511541173622f813b1ab20f8c6ae450596f2114454844ab8f3a1e5c359445f88be11569bd812885330a242f9412980ce0a643d387990f46141422a86d702fa1dc43b780b70a7a2094359857d0b52169c2848557095617fc83282f5015604a41e58431199a114420d842515c21024813947e8a7f08641d245058532019c3d3879908aa1b5c0be80b70d361da429e81dd03ca1d8428284b30d66169c5a9941700c610c2282c0670f32115436b817d0a0a02da22ac06708aa1e9c2e6445580ce14fc0be8771016e14f429d8a5d14b6349437a879d1a4614242288b0701b60ffc22a884c8b9b14f42e6453f8a7a14fc29d8d150f3e34622e6c79f199d141628486b2894b086c2b0417d80ce14f40be84a50f3e1e9c66784a5016e019c346817d0f4e173429e850520ca17fe5a9833918f5141603384a5016e141434d817d0f4e12cc82987690a7a07740f287610dce23343ed8b5328c6505c91b813b00c62b848fc8baa8b9b14f429f8cc08a0b019c25287a30f3e15ec2c185eb032112960be82998a7a14ec14c845f80ce02dc22bc6f509d105f605b868b00ce1dc43b68405086e213c426412990ca)) (q (ReplayFast.packedGroup 6 0x38f26afc25f21dd35761708bb3140a08440809035112642d428789fc97670edc1dc87171765353632b8d4c9ab3277438581af1409354e5028d4f12cd35462818a049a9b0ed41db80e5087d35266a98d491aa247646ac8d4d1aba13847fb4d4d9ab20ed41dc903f1abe1b24a4484b103e6408c6a686f7076a4dfc011801b250201e26a6cd611c5e35342f485931f2e3c4c137898e9ac31e74011947f0bd21bf26afcd5d1ab213a47fb4d5d899213444a74d5b8c62535a6accd4f076e356452e8515297e29d26accd4f076e146c2878a6b0c6203142114d519aa635446a44d558c9610da6a8c977076e354428d94bf12fd35464bb83b5005a006c0a58d51213625a42208fe49aa324ac011801b11ee01e46a84d539a9200b4011801b251e46cc47b80791256052c6a8c06b1aa238bc2408de49aa30ee47154d4f832a488a6a6c3b51ffe38bc1f08fd49a9335244b64d4b8ee215923afc0e50ebd35260628d45876e1072112c5770b0617741124d418d960cb489194bc905b083c810882d063d34fe1c28a5a9a5b22749104c99a7f20c5a22bc4572089306e19d8b5a9833306460d8d39185219ec60c8c1b1a5a115c89b889d19163264614805500fa51fc40584572b8222740b182ad0cee2d7400b87a32242506a64cd20124424d02614c6352b5d306e03f8c992ada169460c93cd226a488489985bb25aa17cc83282f519be0af41c28369059654d4a2e82950b96018c1dd8c1b23c6350469f8c29226a0a545d68cd719261e2c8db883710920fc4331916729c24daa69fcd3f16aa134465c4d3f9a8a135c58d8d3f1691351626b8b5a9a83478c6698d411a87135c2648b649a83336c5d7878d0a3e15444468833236e325269fcd151a6f198c41d4c99983201fc06c958b00aa1d3444e81632b8244d403e804128fe419414f8c991a6e0c5c2d482bc9a6f0ab49f041bd802e00540de81a08e9b48849c782d68e8b1d343a287849a3b16a468e4d2f8d5e1c02696cc1900aa48849c782d701b201fa60cc1ef00fd19ee33c867b0b76444a51dcd2d18392196645833083df07bc02a924928fe28ec1c292fa83df34bc31a886503de34fc6008b290a96500c03183bb183134be432854b03de34fca018d3700c60eec33b8b291802306660c844d17fd30663c8820f183246ba645c5c30daa4b52432c0552aaa51fc69b81ef00c60eec1da8d4110ca34fc69783d10aee160c5fe8d431652300426d8bf519162ffa6a1c7a3016d34be8ad8bfc90cb35040f783ab10ca457ca018c1f00c60eec6048c8b216e3072645c5d30886350a432d3eb03de0eac4398d4105ba457c9a090b716f234bc698878910ca4fc46454d43a38e46726a0cd3727d635041d5826d17b535065eb8d3f9a6e4fac1364d3d85e64bea69dc7930ba613548d74d3783de01542dd95bd222634ea668c51f041645ea302c5c30d924b521aac60f06aa0aa20f7d35100aa0ed466890d91a6e1e7469c867b0cf21bdc9e680db18ca1814a3f95552b8a04340f78691062534de02a8d3701b634fc69e956d0af2169469dc07d28fe34ea69fc21929b934f69f5805504da34dca3f916b22b6478ca158cd1096613849f8806316522f8c5c28bff02a61134a4d8bf69a6f33449f583bb279a4d0426e84b324e250ac8a38ee11652083c5ff8bd717ea50dc915919c99a333449388d3699a301541da879d1a7219ec33c85bb279a4b5406d8c650c0a334269cc64b2aa533463ce947f2aaa518408695c519a207bc34985469a6f015469c810500fa34dcab685790b4a34ea69bd3eb1a6d34ee5b68379057934de69a942b1a6e11341368bfe9a734fac05e810d01b64f3469a810d01b6451ca158d379dc22ca426b8fe29a6b086cab84d2d95620b7c5ed4d2b8c02180c3c24d2989b2054c19c924e9a4b2c9416f8a7e9a432ca41708a869a3f18e431585948d830a6c3604d1da196165430390449a370e440ea4d198eda1a6268bc4f50a6d34563c6851f26d5343e35785aa9a0f0a7405982b699ff1e7caab4cfd853e0ad267dc15d19a133de3be87710e05103e06f840e99eb33d433293e299eb3f9c331900499e73b8c36e8ee689a7438498484d3252933be6008cd905c22b9a676c2e117ed33a65ef82df1569339e0ae84ac99cb3e4407a8e5699c73e4c23d8f9c99c33a442428e8a87ab170c36483d499bf08b402a83b5007e575a668c6c90959333e62182dd1975332e62182db15b932ce07a92ec84db32cc750826d1db132ce13c82611e292f162c48bc4994b22e462582db15c932869ba830c99330ed411585c71932227236dcec90db63b2a64ec64d00c92d3e2d4937492870af404a82b482cf250c5a7414182ce04540a0440f881e213264cd4830b29322620c8e60990f4fac44e913520ca43da63dc0d905ad319606d8522985311348e4943698371e7c26e93d4916722cc3344c198ba653da5e5c6d528b52f2627a80aa978b0a7c4744bc38bc646325dcc5830af617aa5d5c25b1086015c8224ba180824d1a5bfc04100a60a2403e4b73830e0dac0d84b718416144cae591eb09e12db600a803f23052dae60182e115d1228e2d082610582198c4514b69818a074a5b3c1a308ed2d8e2c484748a8f151c8ed4b5f8be23c625aec5830af617c25a5c0c52a692c76348830296131e8c581c6350cf12c0606c93730f464a3c20c867895c3) (q (ReplayFast.packedGroup 6 0x3fc5b9898713da27844f882e1247d03fe10487e30fc240d444791c3132e289c53780cd05c203fa174c3ab242e082441180a11a9a25cc4bd82e913c226fc06684930fba27d2249c53b2386223c44c87e109260da4406893713d206245334493a4de4dc424942e99a9a25cc17487bf0a261f741c2880d14d51efe0c38823005a163c90b83030f7e0da451e88e702660c323dfc18704121efc3f0888f08c628f63c38c8085d3061c1d682e906d6470c41d9157044e190a4bdd2170412208c0508d4d144e27b44e98541019a0e5c0c387dd14ea0ba45b987df0f72054c4a74973876e106c31a88df14de112c51348df8892114c515486f9a9a25a443783ab12ee112490b896112ee237c4b6ca5f12f5237e882892a90df35344b48d45076e256c20d80a10c2a18d4402897912ee0b84853480f876e0ee4911850303ea1de4822480d876e0ee491185030f9707a43b683a88f6b0dac68a46b98a2629aa30bc5d526a514a61db83b92669124e4f4818124450e563868cd086ff190c8e142e9876e0ee4640876d0a060b9617285190a3e2972172c9770a2225ca09bc1370a42147c51e413792da146c4bb40359a9a0edc1dc89f905ca1de43268a0d026e140c50282e912ce00d421186150c7628643c5870b0a323584407873a806b242c172863d0ee21de432687cb026e0ba44b38035141208241dc83b70a06281450680a1237a28643c5851906fe18546a582b1055e46140f4836513b90dfe1728779026e0ba44b3890b0c9a1f2c31e8771006a28248de8a190142082430b403587720edc2818a05031208245068d4d13f2112c06687930a26118c9d0888f0fc2351405086b9009600d43df90fb143100d650687930a2608246a689f90896033435c818908c6223c3f081ad006a223442c917307f223b415f83ad0e162dc45b989dd02360a6c3da87fd101a4a4c40f8eae85d30ee41db82e50ef204dc2818a050c9a28344858d4d13f2112c31e877d019a03141bf83950846277450c8615072e1c440c6878b0926282410882e8892704dc172864d076e03142118615072a286429489fc85d315041da83b924ea1444aae9251111a0da443f889b204613c424982e8826f0b943268a0d12161de43be8d4d13f203342a083b50772143446f8a09042242d4446889910fe04dc4b3852d06fe28144fe89dd072e06344678d710fd904de6a689f905ca1934506890b0896033428687cb11be282485a888d10b245cc44787e1042218f43c993a111da0eb44378a190a5618ec50289fd07f2062416580a10d7206b40258035026e1ed43fe92931da1359614d82b890df242c28682e50c9a283446f8a09216a223c46087e10f2608441db8d651ac235a4502886f2469359620c8d6e91bf28346a689f9057e0eb46b285310a5e259c50c89fd11be028420c81291ad5237e1db88df083d35b644387e71acd354e3649488914f0ed41dc86bd0d760fde4e3903f14010b961fb865b121635344fc82bf076e479c5048211089235e431a8423014203144b382e51432354c28f888f0fc235b2172cd51076e0ee439382e50a2635ca172c449042203342a78893206a47a407e806d20020b9430e8817114d354e8e192751aa535e61fb86351af135f6179830e9af714b450289fd0d3e56ca6bccd79076e031420f4d798a1a35344fc890b07ee479c50484490422259c83f91e50f0e2864231888f0fc235ba6bbc50d0a9e354626489fc91b70edc31a841a87ef242c6bb83f68a53242c011801b11b6259c2948079127e281403585151c5d236e506878b1a9a27e41db83b91ac21484407873b246a3542407c63f1216112c011801b11ba236c42f88b726ee199c1f080791c5d185e6a689f9057e35ac4b38a0d12160eb44fe812986d6061c38683970f1618fc22580cd0a8214845b9918502521f7c30b880e9aef35945068d4d13f218fc22580cd0a820afc1d683b71aee106c20f850d0a4a14c429780a1140a259c50c89fd03121c2c3c58d790c2e216c4ee839716e60dac3ef8129101f20cc42c889b0d3a46dc8b993770b66203a6bcca0d0f1646146b54d779aca283430a863b14321e2c46f80a10832031415782b112ce41140fa81ed2446159450291c10a3246144ee48df941a18ec50c878b0c2a35941db841d0a1a14942988a0512ce27f40c4870b1ac2237c09d893e87ef283448587cb1a9a27e431f844b019a2824108879307ee259c6bb8a190a3e470caae888f0fc235bc30a929b1af235846b49251140935e610880a107c21ae26b7c51f076e35bc20f4d77941a1e4c1088d4d13f2112c1db863b0836107c286852b0142118c50289fd111e06246bac7e123da24fa6b9d335140935c60a682e89adf02846b6cb731ad7216c4ee4d69876e0ee40d789dd13fa061c6b3d077127d35463838d509ac30da41b589dd05360aca1fbcd4d13f228340628793042218fc22580cd11da0eb41db841f083a185431d850d0a5a286423193a1253628144fe888d111e16bc385885911821cd48b9869d0b360fdc2ba87f504663b42294c5291a9d357e36484dd29111f2e6a689f9141a18fc48580cd05c21f2c50c878b1aca427a6aec36b25311f2e3e58861976628123e5cd5f121601b450682e11a9a27e422580cd1aba28246b0917310c21f2c0808d65841a24fa6b0c25f141a15f42c283b90a5e17bc2eb8e4509da) (ReplayFast.packedGroup 6 0xd44d7839b076e0ee429d820b0a3e35442a8888d112a227c9518d58885700d44d783b5076e18f4322843713f10fde0aa893e85d300d44d783b5076e032c069890b05cb54944fc40ed81da282428f820b0f1a0edc1dc89fd05ca06bc4ee818706d60ba450084b50aa2223c3f08d6685d30ee41db81af13ba061c1da86c928da12c449f81fb027610fc88789f885cb27f40768a090a3e068c393802d003614dc49f814b02763a2a076c035135e0ed41db80ed141a357c50089fd0a420ba450282e52286242c441885d2a4a45344fc42e9834627f46af8a01005a006c1da937b0a4a27e449f814b02760ef474942e5831214f41048035135e032c320878b07360ed41db83b9228611644508883110235b43f5881310ba0dac24a82c726ee232c80540ed806a26bc1cd83b5076e0ee406789f9127e1504069820711b614342928635140a107c4fe8189014204ec0d687df10fe1ee48a1815307ed033e1da83b71aa900d6172803501da497c50c849313ba1c344b3818708560ba4506878b1a9a27e431f854111da0afc1d68ae11412082c28f84472b964444446888f10664a8c3f088c127721ad45b986bf023200e44e380cf241513be103893e892700d407682e524be10ac50c82e9141a259c6a689f907720edc0d78a0505360de457080bd14120ae410584470c2a4942215c03501da0b9492f8a1912ce0da41b589dd07130a6c1c3c0bd05650ba6172803501da497c50c896705d20dac89c89dc85d303b401a82e524be259c1748a090416454c14a8a19076e0ee41c391c31076223c4ee87e1035e281492893710c2a52121c3c03524be0ba45048d4d29e10ba63268b0085cb00d4439886105d228241728d4d13f200d41da83b9070e11046a8841928c208747f1438781da259c1748a0905ca35344fc81890a26082c2a083b5077211046a8854f111a22641c38631141a18fc3c98fef1b563f54277842b077a226c3f68a010d6a52da1c3c513076e4032174d1a300690b9601a91a313fa53f40508a09076e106c07689670a5628140c4851d041635344fc84411aee35d4447421d89c203fe99284b081db45fc01ac03501fe03b410e8d3f0fba0b946a682e912ea25a44bf89790f160e1c35c895a870f35344b4844b075625dc882896c85d325d4495421d81da00d407f82e50a1a124c1c3879b07120ba490b8d4d1a7e08741d443879a9a0ed41dc8593207e485c69f861712f2266c52895ab070e435c034815514ee42ec3c384c7067629bc46f91a68c2f35343df886f12d228844c895ab0c2e28b2437c7bf0d7225d44ad46b9841a1ae23dfc7870f16435c4bf46b985c2033431f909e843b083410a821d12d2256c4bb8979019a01a446f87930d72118a2c9c97512c1124e076892b12ea00d2174c38f12c103b601a80ff05ca1434249859301da208c6a683b507720eac1748a3113ea276453a80cd072e061c81f8d3f0892296453d879321c90ba61c28d4d0f7e0dac17489cb242e34fc8778991145601a41708e0685d31efc0c3839707560e141048541019a21bc4e982e9242e34fc3dc899714de1f14034844b26d121be1b5870d0412112466891c31076185444782950fc20ae4407c0a116e51efe1d58823041235344f089bf13da033490b8d3f0892261c4f8920f23851ae617090fe81db164c41182e5041214346a683b707720e640a9838507561ae407689e113da15040668449238622343dc8181031227a4285876d190103b60a98399041214346a6818706d61efc513878d101e412c84e80eb01da3d42407c4cd14391efe0c38153073208242a080cd0f72079c3ef883916e646dc050829505651ae61c28209146227d453a8541019a061c5338899216a296c53d459385ca35342c980cd1281164e6a686b910460b94104850d0b26255c49a89370e1a0dac0c38385075634fc1d3894f12a21dbc5b790b48b27353435c88230b26061c49b46b98a8225022c9cd4d0b2622644a089570756292c4a74593873208243f6814d02b2163c2be858b0b0a0ed41dc894909621dbc64044938fba00d2174c3b50772054c0aa89d3207e2932172c2e50756247a172c2e512461e9483842e585ca297c49242e58f2614344ba88f704163534487844708c6225431f8541076a0ee44118907072e0b9444f86bd0d76240c81f891685cb0edc1dc87070e1a1c44494891b0f360e34a5c850a81ff00d407f82e50f4a435c47b82e9124a0b9424988f5242e23f419d83b5077240fc48b81550756247c25f87911a9a243c1db887703d2488c48d851303123e8c7d38d870856412a249c2e9124a0b941d5891f1206124c4948877040a07b410a88c711ee23d411d92632041124e174892505ca0e3c29488f712360e241d5891f0f22475c0f688f5118e136411d926312950ba617282e90c9a008c2c2887703da231cab7825a85d31e9432683a30b1e162c3659093074e07a40f581ed03e2488c12091370f0a0e241a7872485cb0b949cb802300360ed403c937e85cb3534a4889131246243c221891f1fca147428788f71a9e246a07fc03512ea00d46a6858f0b163514050882310de0ba41d589730f7e1f7439286b905ca36c407f864d0f4a124c52d95c90556164c82e46b98fba1ae44d190ef12ae01a4717480d8c76106a35cc6b914e91efe40682ab101d124e2be85850f4a18d45af40ff8412)))) (q (q (ReplayFast.packedGroup 6 0x2ee1db8fdf075a15ac1728c88811f04dc76a822307723fb41db8fdf076a3f4c1d695271d12046c0478ffb022a02ec008856b0ae608e43fa886707061eaa05dc58f026e008c05d808f1ff64bcc6a983b91fda13ac22c824514420ee47f683b5076e18d4a928fe3148a114448b4245876e3f7c1da8fd3020310a47f14011844604041e083bd00221eac43887f50489040611183b10202215c42983c50ffe1ecc122c56d08cd04561db8fdf01123222080c01110ae0ec2047c02301763b54a9383b71fbe163c2be85a10bf608e43fc88a9011e187c359408f876e3f7c1dc8fed1daa008ca9380bb075a354c04783f70d0a3dfc18381151f7d023e1da8fd3027a0efc1e185b50b5e28847888ff91a9a0b1a011c2e91ffa04041758ed5026e04f42c782450b4216747fd8ff900462dfc9798f110dda3e54196831b139d008e111813d0046006ca938e89011e1fd4949825f00f9023e1dc8fed023a1a141db8fdf076a3f4c1d6886707660f143d5808f01123cbc1578e60848b0ee47f68101023a1a1476a8223076e3f7c1da8fd3075a0914a9382390fea219c98f83b307860f141fc8574848b0ba47fe83b91fda04043428ed504460edc7ef83b51fa604dc09e858f075a3e541858fbf048a2dfc7fc85af04fa08cc3fa8575022a17ec9798ffa848b3b54788955f0f820912174c3b91fda040476a83b71fbe0ed47e9813d075a168c1fd8e891f2a0ba4119827d2abe2dfc7fc42e987723fb4342813d0fea1fec08888af10a24c6418d8ff916fe3c42172c22305c904061d683b51fa60edc7ef83b91fda3b547bf82e91ffa0fec0808e8885cb00ec04491cc82030ee47f686810b460c147ca81010d46230c3ff82e50465040636b86dd1ff204049cb43fb8d02168c111803d0aa6046c3fa87ff10ce0ecc23283c3078a1fcc1fcc3fb0f550ba6183813d0046006c174807887ef088c2d085fb24da08e21c1c3c508cd091602685b5048a0c6c1848f7e826f006c011813d00f23fdc1db83b91fbe3fb42768383076e0ee451c85292446353c2818a4903d21db42b1813687070ee47f6847f09023ff4744830b05d314fc01442e584ea3d7a164c15708a646fa163c2892239076601b85a1260208d20d6c78d213904f61da92a0822b0da437480288203296c01440ff85e60cb4195877714c503b63bb876d0dfd033e3ca8cc8814f16d405340bb8772446c7fe403584da09c2014c0ff14120ed406783b72a4a27e42208035135e034c3228d510a7603b450c839b07722ecc0808029140a259c289820b0a9e223442c87b9085e0ef430b8a0080532ecc014853501761da2080c0ed14322ecc50280cf030206240c6896713ba14d41c1928081ff033c07691a31431033e0768a19076e203407f80a1019e28344858035135e1434080923d141103fe0768a1901fe2824297842501da18ec50c410181da14bc50c40ff819e28344858035135e0454286923d01da286407f852b140903fe4858035019e407c50680ff042226bc320850d227a040485a80ed26961664200888d21420b242d882c70bfa21fc50c88ed075a14d483a89670e1e221208ac90b01fe084401a89af019e2834320901f084a18546a890368203242c07f8211019e28343c98035135e190480f80cb0a1a42d49a593a1112640d41f08100819f03b450c83b70c62107c48580ed143207644fe86310cb6028406789f901da28642978a0901fe14ac502853d0a6a259c0c482090a1a10ac01a89af01960e6c47683ad1aee223444788590f721f84217842d035a0f041fc8115027a0044aa08fe883b303b46ad8a1881ff114c2248a0d019e27e2076c0ed12ce031407f861529f903fe4fe82e9141203b44b384931a9e281428882e508561e3429d8593006a26bc1cd80ff113e226c44a883f11a6118c2a6873503b211ec27840ff85d2282407689670926353c502851105ca03fc506878d0b261ad41fb854d111e230439d83691a91124e21580ff141a0ba4504878d0a7603b44b38593006a26bc1cd83b5077214342968a0513fa124c6bd8735142a1a6c3ce84ef112222343eb887f11361ae4500903f138e24fc9c8898f0bd2570a35cc6b50f3a00d43618455138e277417986fd0bd23502277c50d0b260ba4504878d09261cd44fe82e50772153423d8fe0892727f428682e508560ba4504878d0a76164c01a89af0736237446988951136153435a83f7896612d4a448a0085cb03fc50682e91412033ca7840ff876e03b44b382e91412124c28683f701760ed4a9289f905ca00d44d786410f1a0ee4a308d51127e083ca6a8fe301fe2802249c2e9141203b44b38d4f140a14441fb82e52a1a124a172c3b5076e111c172449385d2282407689671a9e281428883f70b2645ec1b480b9276e4a021fbc035135e190432d890b203e0844229913c85d303b44b383b70a62031420e40ed8b2600d44d7839b076e03b450a88a70f1210ac2498a0907ee0dac277889b11a60ba4104890b017a283c20e86150a1a1cea174c3f701da28543c48593085600d44d7839b114e124c50484ef0ed6061c17444ef8a7a1504502937b13f10fde277859307720edc4ee81af140a06240768a150f12229c01a89af073610ac29e876b05d30ba43f686b907ee280235cc3b50772185e81f89c702a624fa2c9c3b707721c346ac4493885603b450a8789114e) (ReplayFast.packedGroup 6 0x1e03d8007080208ac225874f050d001e20090bb02fa04a411688f91332268416f82110c82114c00389850b26256410a85af247a163c89e45af8a1a14444c9819516d1164e386822d06d6147c0c3912522ae163e30a80a10575001e22988eb025208bc110822d000e055c8e189588b1b05543c6833b0d7650649278731295905f6200844b132a008400c80770e9e05f22bfc0210456006475a8ef300ee09947034401845a100224ac9c3179627fa225d5ab045e11e418643b9845e08ac5e585910afe16342c3801b12a505f61158286826f22dc81a822b0c7e422ca2a866c825304dc094822b045a51d494f82d10ee207b48488908825304a409b822b045a4a7c168877103da05f4848898a82fb08ac0748563051504a609b822b045a417409b817d28ea04a422583b912421124514444b8afe161c12f822b0bde3b82094c13728ea097c094822b045a0064536891d05c20ee48939096877304a409b817d08960ee448e444b825204dc0be8453089628921dcc447121905f607286570e0904a609b822b045a4a7c16881290a6207b46a54129826e4a7c3b8822d04560b440f681290ac905660be88ce825304dca3a929f04564884116905d05a2031c0f6877d247208bc0fa877906ce07ec3b8863d0b2200ac010850d0cfa12cc8bb852508ea163c2d786b90b26028420c82b506d205645198a5713ca23c44b78129149d056609b929f045608b482e82d10efa48e411781f50ef20d9c31e815913ce187c4b141598a8204dc94f822b045a417416880c70efa48e431e8397077225f453c89d714d208240c3844b092a1b0c0ac871123c2198486043b9872e150409b929f0efa48e4116822b05a2031c31e905d0e1a0ee451b8a4112d627340c6878b041248721dcc137253e1df491c822b045a41741dc88f312e22984094c20902510ee646783b9031a221c4af87e725211ae64938901120a246448883b9122916be51789c91436287c4ef83b91445164e2c985af12be258c4b8896b077225f22d7c5af13ce187e4de89e313de27cc30bc3990d861e2c45045afaa0a185424a89d514c229e41dc8a40892b12541d58a16892b061c1cb82090a821c343c58d5d11ba234c42f81e7113612549bb43b98d860ee22c9c3ab13fd163e3be94c48b17213c64e458587220e1a1c7c393061d0e2e050814e870f03140a74137826e26aa161c39303c504de09b89bb071a078e116863b056904de1c7858b12ba0e2c10a91d7136a1e2c2c28137134e1c342c9873711b21f5c498838711fe163c0f189a52b560b0c4dc4593845a185406282ba8b170e142c5458f83c62694498833914be26e22c5c137134e1c341c7822d070e0ad485d88ff0c2a26c489286351369078e117822b065a0cac3b781e2871f0da409b89a7045e0c3c186838f13760dac4ae95ab10490e3e1c78478870f08b41c345858d3608bc1c2830e826f08bc1168373026d15f61bc830e89d7067c2754575845e08b41be910a8adb081c9dc851f1072528444a8171078110be3bb876f06e652e41b143bd877a216443c842f0ece4f4a2b1c019004201e22a9c391062d064600281908a9f1af40a987d7105223240bc831f0dce14d6099926a8a5316f414490ea8a27126c90045038dde1bd43c244f18d8e1722277d2a109de389c1eb8e2889df0f7c1f28fce89db145c290851d1a4d13ae117822d0e460d9a267c51f0e75125e6529560892713a49134467997633b456e446582da05c4706445d9a422d5a22dce1f07c23f0a22cc0bd28c111563c983ac88570f847c644018c6a0ad2016c6c300590fee1bc838687f31e5472c43f7929a22fa1f5c247051500a641787f6800b00a452f8004878f191422183ea87130de41c443c58d960cc21e1c7b90fbe06aa1e0c78d0aa10efe3d09470877300b40be8454876f1e3c2e987cc876b1df425841158c760b2a016c459092d00160168005022a13a21d8c79723bd0eb6107912a86ef44a4a4c400786ee001a1c1c37905e60c32174c2e1213d03f63e280fc858f1e8c33c424586d6445a09bc35f0f960d82080c0c51a3500b612284b30b1e15f42c58585005a354c09b8a34805b0404267802d14a909f61f18fd6848b131425b8946827b111c31f929a805b00b409e8946805b12cc6a9802d027b13442598d53099e255209bc4d1129104561d580288203291c26d894681771b2c37f408f84ca0984701402d89b6291a011c1f90f09006e365832c80230c6c428882110aa029a003c19306bd001609b802d00360edc1dc8fdf1fda3b54011808f000a11640038e610076022400882390ffa1f0c8334011827a163c2d0859d0b463fec7fc8ffd06124bcc7bf8b7f1aa61bb47ca8f11065a0c6c4e84007811e04dc0168244800b023c09b8ed5005a0b1c76a80071ff6023c09b8023075a0ed47e983b71fbe0ee47f680050bf600b4008808904f900162fd85a1001e001422e823907ee1fd41df87ad0761001e09b8ed507723fb41db8fdf076a3f4c05d84191cc200ec08a856b0ade15cc11c87f5000e219c233800d02020f1a08aced5026e008c04784191cc200ec08a822307723fb41db8fdf076a3f4c1d68011023a11747bf83091ffa168c11c87f50f5a15d41df83b0817704dc04781151daa008c1dc8fed076e3f7c1da8fd3005a0eb41e2845b01760044163c03b04fb3984122c1cb2919)) (q (ReplayFast.packedGroup 6 0x2f1a28cc50f0a2a145c5e88631179d0ea61d485170a8615142a48bb50a3a33aa217c2c305d2150c2a28549085e145c28e844319d510be16182e903f2110c1d4c5430a8a15245db850f17690ba61748dc7268637242458d5685d311fc6e442c383f2088431d8bc0844307e42a1854504422eec5de42218a86151428f85191a0907e61c8850d03e207e45b4421595ee146c58540fd841a03f205bd45f0f5602dc33c85df10bd075e3be87710ca6193c0c8c0b90dfd05f63e58882829f10bc3e3832f0eda085207dc339261102e635786a90b2901de3cb807680f70e440c840778c661adc33c4021800e0b0c0038385072225943878007070a0e4417481d702520b6c065807b04420084050807716e61f8c81a80fb00d224ea03bc14f0a324dec5014021aa0a18540038385044202e40eb81290e1e0b6c12f807b06d2008411580190c6a282c8928a0726f6280c28c817d0b9601da174c20912c9088600383850726285a0f1c44f2389075e1d48007070a262a09bc79f109a10dc0f6867d09ba0f4a03dc70f00f6075c22289f680f7075c03d858512c901ee38780070726001c1c282090252032c03d82210346190450b89f703c61e2c09b82e9131504de3c582091276150409480cb05be0e6c45d89c302a604dc3f748bb8a8204a406582df073608bc1158bcb13fe04dc0aa87ee80f701ec00382c3870a001c1bc89da84430de4003407b8b0a01ec00382c304420e1450342c3800e0e144b24221800e0e1411088ef05860dfc50b407b80f6282c0ebc385000d01ee387807b03ae162e31a858b1611075e03d825f045a18d47908eb92a8a3dc203dc1d7045601ec45d9097131522ee09482db131522e602e938c9167038c017437d86fa18a4151931d0b2922c65cb8b9f174a17fc5d448a7a88e19d2450c70b0a22226c44683c08e2b165438a85ea81fb03340aa806b077a03f2443c5bd0456169c37990572b6a183c2ca41598b7e5652016c159005900160028d1c910b001468f4629800a18a2112c0050449220e0029224910300145e1487b800a2f120c5c00503151ede00287b68b9b00142e64879800a2fea230c00508c10676002819c816f001405b418f800a063a43bc0052ae521ce002918c90e30014ad8486f800a467a430c0052b89217e002919690bb00147d54857800a494a42ac00516ed214e0028b1e8d6f001435b4851800a340a427c00526f920fe0029398905f00148124825800a4832410c00524f5204e002928c901b001493047e7800a421a3e5c00521951f0600291f68f7f00148ca47b3800a238a3d5c005220d1e6e00288e88ed700148554713800a1c4a3b3c00520611d3e00290328e770014813402f800a00ba2cac0050b291cde2e9928a8e6b1cb430e4723859e0ada388c68325591c3e003838512111c1608c868325950d161a2841e8d87141c3b4402383ee008a2b1c20b0ac506b610581ac8a5b133429642298f2208a211ec23d13151afe107887a8d7309844a644698b0611a2349c5a72ad519b645c958c8cd70254a9144cf8b22133a17fc59105fd13de34984f68cd304ac56b42438a86090a330c4dd15d9187e1be9362881f193c207406780ce366a2d7c005057e04a488f4593866a515a2c7c36b138915fe10591108ac71e348fa452d840e526a114c33928f50546114815089e700ec96044eb840e41da267c6cf2a15125626b9442885318fca224401a7663b4217fc6cf05fd0fd6103902087731b14a494387a26a428a1a2c4250a5a1042143c3f71d363acc1378dea84cb036c426407780ee0a1a11ec12905ba282a0f7c799239d078e4ed818712c9001e0f18006829f259428f8a0681731c1c385870d27d9023e01b93a8800f001c0a7822b051602f42b14007800e04a4010822d0032100411e898b13b6053c0f793b50172242416d8387011e0d14753826500ee37fa047c22f004200647588077011d0e1e117822b045a3bac1a28eee83df001c4c583f502520afc115838705ba0b6c505890918ca27dc1dc8e9f04ee37ec0f78f0508523c221dcc129045a0b041308ea8870f053c003898b017a15fa0bec1291416280c320817c847b001c11e8386871706542969280870f0e1c4b2423d8802001c11e818713b508f6003840103464ed4275838b045a125446e898b13b6281c279870d0f1a082c28f87e1099e223c30a8551057604a411583b9138608f478384151e1513ce11689db140e1c343c6926f0b1e133a24ac7e5000e10040d193b509d60e2c1168a07127a49ba1c5c4eb000e10040d193b5071613cc4c58dfd092a04a4115822d1e163cac1608f54892b1854094822f045614645058a030f164dec4fb80d30b2622ec458885f214216bc46a84948b5f4534094459382520afc6fb86410cd219ac2ea890925be2842279c22d1bfa1064159417d8f1605f21c5c00703464ed44ed80070b5e0e2c279852113f513ce4c584f30b2516be00382071275164e1158f0b1d9a4a3c132807b1c4513ce0c38b730fbe21fc27985251405100620084eb800e285a200c22f045a0d7c0c9800712ca04a4003822d131610044e1823d09d6280c28c8593056604a411585af08323bec16d80bd121116be1158f168b2708b46e8444b845e08ac00d4401845e08ac116836106be1ddca1e40078a7e001c1d4c0210456006498d421583d60ea20bec8b32469) (q (ReplayFast.packedGroup 6 0x8a432d3eb10c925060208a5302950f5e7c883d71f191926323864912811fbe6b187ee935705644d541098436042250bc00703a60754020818e942b30545c4409f83e6027c3b34775831e1dd2508c47311c128362d486b29413300c19a8c82940b1e348984a03989e2e5c62493ff167123fe3c2814a90bb147428d8b928ee71dcc932483f91961aca13ec8ff04fa3f4c1ec8ff884fb0f5c13e412d90ba00bc096883e84c73ae477b82631e8d28061eb8f5693ff00dc93f450f8a1e2f324fecf911c2e0f9c7cc44938926139a4fdc5770b061aca27ec41109fa10920cec061033927e671983db1fb127de7ec83d71ff527d673083d71cb927ce76a83d71d9d19d61d0859512e21a44a5e42258f3a089494186750dfa27c632380b893df5704a5249ed8d2a0c3a4f4c2f90e75279e1f18f6293cb0834550498592e20cba4bdc98512f5278e7f591711d092786a7283db1fb63a0c4efc4831fa12776301872493b701ac54c49d9910e1bfa4ebc525230d275620f842513a714949a749d18f4641fa4e7c9c90515273659f8c6118d1272e3c887891a611d0e2d38743119d27262de88c6938f0b3c14545ad8efa16b24e2c6d510a1270e38e87210f6d26fe2dd95be89ff3fec71983e51fd10d5e70b83e51f2106f61ab84ff037926f60b184e093772364392440188023b624dcd2db136b419490049b18d1e436a4d7c4091099229e3ce88a6935703441e949a792e21e024d2c3a305a6411402b89989347015c12d49a189ba03441e7499b8966545a4ccc7ef04b5265e72e8e6507c237724caced709163b724c9c6030e3a16524c8c5470da216524c7c30b18ad13060b38cb5098232e24b6d2c319b912d625a84cd0976330a4b0c4e912d9144663e896119a9085610a850f0a222bfa4c5c20f150d0d9e8c78367130f1c842ca49859c9237640b88dde92ff21e4a68497d89ea4d3a4bdce491bb5071e0e38559043d25e668b841e890f1224243900292ef05641e849739cfe3edc2418fac92e31b4c36785948a8b2c142a2460d8c1a1e0235fca650d7d25be05c831292db3434726496b8c0e165248fc18b123d2346468943892c30ce45aa495f92c205d44af496990e61bf222dc45b1f75259e1d283a712cb07b48ea4963999a325463f802d19892566abc895890af001c3cb88570ce925866f181711c41257e0b68e8092bb385473c8f8292b708ec6b18691064e23642ca49598d5a1e543ab495784b6063c3b38202888354642208ada92ab1ddc3b686fc92a711ac29b495180820c5a4a7c3a3059e16f44a74301860216524a7c5eb129b21cc3b5494b85f60c3a4a4c7471195086610c810c928f533441749418172511a49fc055198d24f699d87010b5221ca49bc123005d24d6027944c92631eac33c47cf8f9e4a4a495c74f096124a60ce8506884302cc210809d056d1166028845900f1249e010876706622474492c76f0efa19e2491c2ab062d24860938164923f4b24189491d922e014403c491ba0c24cb248cd2d304611d863b08a73088632c23b0c761285248c248bc3c5066216e42f54915855a0c5a489c7330e624062488c5a3277515ae2d081da836b06d42b589109217168c0dac0f5007606d4485491181ea0224985890a921f198ca08490d845e0c4a485c03b26551d8619c876092133b0c7a382611e0109a613482751d45241e3068410920b0b6c62242e59df23de475d8f691caa3dac2d183af009a0b920cdc19b032e00ba481caad088a113c604450580661412480cf9102e23a1247fcf6f1fc523f647e844d08862ac46c28c0891fb307455984411b0a302a3f4c39902a61fa20a7c2f306e6053a47cd0f90c0e107a153c2a7033646e247bc5a52ad91c3e290870e91eb16bc16c48f380b6015c1014457a736115c9f548f1836e080a477ce8b1d0e11fc74848eda0ca4b6a475c4d90f22509c8278d2891d3026c10148e38d961bf246fc2cf2a3d237631a914e91b7560435948b98b4208ca068c0d11171221e068888682b303440ac471581a21c52281c0d10a0523660688d2a8e8b03443a2477581a21dd2310c0d10c4123560688b1c828703440a148d381a24602467c0d12b25024e06880928d1f034434748cb81a256d2463c0d12039230e06895c8917f03449d5469181a21a4245dc0d124891f9e06887e6825b034409647c181a21f02434c0d121991fbe06890e68ed703443b547e381a2415a3c2c0d120911e060688784840703441014773a4d24ec4707470f8f1251ba2a4c2db15bd12d65aa84b516a1150e43986fe8a73034445c83d08a67198c28c420180a60a248bc41f1a57e418a068c0d11b6207c420c82010a723672100c63503e31e043b986791b3a15240f88543141e2bba0f8c70f01a236c42098d9d0f0208043b9854303e21524299477ba25a00ec95f47558b0615ec2f7470f81a210546d846b78d0a0bc2319c9450b29161614f85948a8b2a4454684bf1529146613b81d8885f16f42f743a98b0245f2174c51117150b0e01d92ac83f3168c9aa40d18a8a150c06881f90ee607c484895488443004c43440d181a208848748da284431dcc3bd850d04420b0c3aa422183f20ba41108bc085d3150c2a284ed05d2143c28a8bd085d315142a184ed179a146c5e342c383f2150c2a282c305d210bc1d485190b0a13b428e86311a4516162a185450882) (ReplayFast.packedGroup 6 0x2ca251ec6cb01d251841208307288e1bf46c2879f228e47f478d84010b4609d445dcf2d0dd6397a1b0c361283a0d7a2e2c443235509c65fb8c77066a059a0caca532492555403f8003032a16a4354827100820c2c4a0807d268e20841098051011222ec97d4271832a16a400186a914a64924aaa807f146a09c4982830d000a1714a6c87e318f628a22e2c5c521e500161598f0f000a4a948c58302800b0acc179800525f517162d482b30c0e21cc3548885260a297c074955b0b8e31ec01a8a290a061e045fb8a3d0f3e2922138c195000609c42e286f704d1292626484d116a91716879827180fe0ab40ca85a9146a55b41838c8701d209c20cac003032a01042e2830f268e01f402883c500aa294c9248a3505664c1487985a50bde53642c1830306b6188413445c5832a0e444a04195862e0ab4001807f14a628d42e285a50bde160c36385bd032a20522e2c07f01d23d8c7298f1f010e1712501c94104261f02319cc7b09e218cc97d4509970a50ac8f1836914062fdc28e85091411280e52c942b2aca0da41bc8a03170a440c5944a0394b250acab28a0305ba292252ccccf17ed295e1a182a884e3394c75b8f1f04e213ca001c00314ab496c03f41f1847a07c2527cb4f06191b6616f8bd288af115c16e82e11591115e58a82db18dd0d965c78c25183a158c5f8423d847a0b741708ac6847b31b416d8b1283e333a461141a9909e10f2044c7cb05ad000e03f80e9146a08f419b8003183217cc8fe4003946a3944759803b0be63d3483181f10ffa021c04487c31e3a3d1400182ad08263d040d48f4a847b293c03f8a5508ae306403f8a4f22b60d9451a836907220de41c986390c562b84a30823d290615444b8859505d60c1c19891011482452c3c391fd08023c6c13a8b8517ae2fb46018c0117ea2ffc1cd870d030e0d2c36c926688af01fc527845714ab0acc303863926e62b84a3080d525f60bcc2a8445780fe28d415686390c5651842a8822f12e2115c1984a51a4762092527c4e906c9292e7998a4b1fcd29362eb85d31801292e6598e6494932d5c5d78cdb192a163e103813b0a42163a522ccdb0ac6325222bd10108ae43ca520c5250aae42f42c645c59ca639d475b803903e10016129800486cb28d42f9836485ab4a9c02992a501b20b52252d347208111d6a41888486cb01fc522833714820d9401a8a532806086c8ad9373094a4f540fa81fb03fe14943b78b61095e12b423a853886cb227495290eb01b217149b9946106c929165228a371ebd291e1298594948b29149f88b60948b01fc686915b2b82489c5b04a419e9230647d04a3d9eee39547a98ebb20c600ec3fe81f10f8602240018f6b0352104c7ba4005859a001251ccf3909e639aa51bcc1904f928d6163807e81fb111407e40058fde00120a2c2770289251e3378946946716846cf47378f1e1cda441d29f110521ee2bc887a90a71b5442948138fde204a3cdc7ef0f350d8638e836093971e3c4e54a318416420a153c0dd054d1fbea3a80208b1b08ec3f743fd897e1632113c20707f90236113808c828b00dc0a24a0f858e495a4c2c44d1a7523e61b5921291bb513c7af480da9522032445c2f70619220619d8ae690174dd4ac281308603065c18044879016121c670480b9fee3ff42458e8888fb39ec23e8f928ecf332c5fb46698b1223e227ec4fd083d0cce1898669062d0b1e31a80bd06664a3c3d1904d058e4dcc06a8a0f0a4a4e4a2b6c32f29521d9a199c0bd066515464c2822b06550cce31a94610666202c492832e87df0adc1a782a886670ccc3ce8635045e202c33b86790bc626ea1d8c4811fe90cce31a83331016220484d8677124a28cc9f59139017a0ec444083332136192c31a8677111645ac8f1904d0f0e172c1dd810b00c630647a18a3111ba1434a8d8551112221241f743b1817a22048b583330c6a192c44583b121360bac0858c191e862ff45948bed170a15b46014a338b760cc49f8815f07a5220605e8880933709d4706434f856e0d3c15e4881a16e18d411783331016518408589250cee0cc49e6820100a616f48a98881053a0bdc40685950082169c4cd8a0f0822237427484f51f2a23847af8bf704ea3b5233ac66f0ce216f433a4a3196aa0cec66a43338c6a0cca50dc32b066208bc4b8486fa95221ba199c0bd101619dc50d8332945f0f7c7c64a2d8d1e12b21b2c4b322190c06003830106c928ae0958202901702f4405950091030a7c8a9480b9456202a0c8c5dd0f3a22040c84a29856628a497d4a2b8c6a0adc8c98529223254b2130c2611e8528a61ad830c941328245ad4a2785f20d7a1b0c2fb06c1289659084d117791e0ea8f801d29e90c06151830106c504b63c1812c94471d3c2564a2181360aa250fd003222a23ba23ac58308e928763a7849b00c1286e12391188667042ca30820106620cac3b7877d0b722494117902f0665280686a93cd232126ee17b87aa932326443c0456386d6158a484c3f71d6637b41358e9c86670e84338862510be25c434883328d731934a8343f787ee1ae413b82751bf1098676082611dfd09a67ad8a011ebd098e484826904c507de0fb8f48832b51841984023832a008a0fbce1b04ee3b120c9c147029200ba011c1f70046064c4dd427f9f0e3afc13f8e14937b0c1c4de824094330f6c76741bd837a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc427381f70cde19c433d84ee96032ac454c8ab70ac62aa257bc1912a6506760f981f503392bb65cf8b1b06722ec2215cf990856385a56fd1ef089e144256bc2c700420cdc3128a52813f07ec04f4aad8d22232c1884aa184122a4249ec211041629f21e0c3c1111a20cc49e8b8b210a2e0a49ed53b03590ba628f82e883230b1c01084b3155a2a8449e84b3058e00843138190927b189c49e4aa186ae0a2c5504aad89660a2c0fbc1f70ced2a8625c93f11a7e0cda539c3032592339a4f8cb87233a2e020fbc1f714e61e8c163802113e129ce0fb91e714e64fac2774a7383ee0eac53981f70f4641342af89250a4a2a847ca959b16c12a860fb94b316112a366718f94945b26fc2ca8461145929ee2d09301047129e65fb8167067632f2347c68f08dd29de46585d0910322045434a7585d6528a537c64d14a128be15191a087ef0c3c97b831684df0fdc704826f1de9184e5178e1683ef07dc16380210f3a27c20fbc6131a1a0b1c69f81f715560cdc49284ef14de4e0a539c33727e2249427783310b76567a309cd0d1f29025e04b82a50c2529be06180b3101a017c4374a6d81860112218d4af08612936202853681cf039c3c2416f9c3205bc73e4029868200a411a49f18cf217744f885ac88cb39cc52684648b8757042e14a6ba40203fa534c3e91c4d29261168a4894cb49045774a35ab6e0a1a4cdc643146111967a484651ced07de0fb899b03ee0a0451a49098c12107a143c28712120fde1fb93ce851f431c1478f4694c739ec2448f9c94c322fc2ca45c3a7e20f349ca85c3066129767f18e2d07ce3fe252ac5bd1755241e04b890694a725c41964a4d82ea05c46f04a49947a02e2523d4bd108528f6305860f0fc50b660fa82d8946f1e14a464a359c1a09ec75d499b933637ca515c6410929287e42784368a1f13b428d850e9407190462049e7884a107c27d89068f5f2e9c3d78cbe82b305641e9431586f20c52011c02303a1275e1ae823882b342f40ac48ef8e8e1cfc1b24003800601fa1b3c19706cd000e05e8002911300bc093c1271455122e7e28fc70e5a3f021d8ca1f11de122c1d845858f3e2222284c5850a11269e29292de93333494597494192823d7a306c13d056d1826304860c89eb2d8c208447189ea11c24bec52508e125e646189989283279c7ad4321887210dc92081ed03f60c823acc3a10d962362334c37916b116162ec8a4d19b114265268bfe894b1e543ac43658742269a03ec35d0461003e6969240800719a400784a50de228d403e83651832492403f8003265a03649c4953526e651842848424894b000c3348d0f06ca3064aaa807f001e5184a9a82bd056e0b2c1bc8425083e4b9c3088ae110e614221acc35907534c0c181436594a6492403f8669001e000c51a9535057a0adc2c286f70df201f4378932d07460ea4294836529b215ec4a08814875319a400785850de2129403f9249000628d403e932d07460af41bc82cb056e5554a3083c507523c3c310902d084a13ec20f43a9878a520c43283a916d9219614f8a468b0b000c3348d0f057a0de415b955500fe51848798585113a107c7f88c7b25cd16161e294832b82219490083c90b0923f61c989588ef71b2c406467384060b341e24669801e000c15b807f09d217168ad85c50c6716042bc866889c7138c8328bc9207d13065ff93f519b101f62c085790bdd003e03e8a35001e53642f986af0b5912d605c85ac801f28dc03e877127be003a03eca5500f90f5e1c282bc80fb01fc51a9461001e28dc2f98d35183203a403e83d71daa09d447e8fe287af17cc60c959d00fe34d425a84c080fb30641eb8f94801f28d431985f300fe03a40018f4304d20154ab6807d0d5e0104a718f5f1eca394c75b8e750ef605c400790be8c6701fc00186330e0234d4a308f43057a0c1c120827114923d7a319c07f00060af415b8379083e4b9c5708d0d1ebd1716212937301aa275a284c4e112f212c21b2c78118f60d521aec03b007a392a0cac19525cd0b5635e81532a510866410821884db1df4131c7790d32213a0cac673269d04f620f897d084900164eb84248007000c0ca8a532492555403f8a35027a4c141598607000a098c154863904da536416a87e314520d7450142d5800601fcaaa813d0566181c002826324920aa49828a53062e0c3c1ac8a0284db555415986070c720014924807f04c60aa407f8a5f146a306413682d50d5202e4278863d19ee213c259836526e613740638bff17ea2f8c2e28bf886cb2fdcaaa807f00f62e144a091470a110b561599447061e0d64319426398f6558ca23865501710016529924900fe4d1c020830d062e1aa4002413d8006297c0ca8c1900fe185451a82ad07220de41c982d50b4a17bca6c91590b7a172c97c8d85027a1e7c8a588bf0a4a42f209ed42b23c6451c1318b8517fe2fd431f813d092a147c59942d5855a000c0ca807f0c2a0b549e386390c5628d41c88a5f04da2e1460c8a532492555403f806325f24edca3091fd08020f141b2821b22b61f041388bff17ea110c284ca5d1d090d9613e84b3078a0e445c2839306f20da4a1591e306ca113451e869b0a1128f613e84b310e61b5ca238f1b09e2168c2ca82330cfe1fec45786a10ac6494427094f317dd0b56156800314be065460c807f146a28f416a4a5d8276) (ReplayFast.packedGroup 6 0x2ed6101812701352eae5d5820d15c52a861038aa097672fc45ea82df15512ec615182b49757262c5aa4b9f8f1a15525c9c93d26b1190e32183f4812f025c152c2a5057126564ca8e6e931708444c54b8da26e268c1694b699c1203cc729483f8b5220fa485cfa912163d22240c4811f25242e72d8ec51f4a242c7d9485da52a17d434f90e08c5b21743168c20945f0b6c6264a0b8b1a0972180c02506020aa2263c789098d15262a48ac093e74c441fb497199420c5a073c47701ce052a4b5c68d1109256e9268cb084df09bc76848d38ebe2da21acc22b11a5026e04d835881131fbc044436780560d9a459c54b116503f63cf80fc8e431c84517487b8fde21ea49bc22f126d255e116896a929f00841638a0a85931e4c16448b58456255a2a7c3390a9d2286115894e8e9714f445047438e961d0a35fc4d70d7d15d6117895a898f131c45a437d8aea0df21fec20f07f9173600385cc90b327cc768450fa67e143c42c44cf899e093c442485592e221525c5c0c52919246619c899883a700ec48c418f831e074a5c4c17102ea379a49ec20f12792e0e2c186cf29792dfe3e5904490ab027c42a4b77a47609443be886e96e30b7c56a466b8ede19aa5b7c97110a92b5e14e8ad6854f0c0c153825c96d7543c228862e95d72bec2218aea96d310dc21c805729e92d8e5b58cda949b09244124215842a29324b2c82504b9157e2af89650ac12d7e0e081b910d1240e00b940a8b37240c76e859b1db1074616982d7055e07425aec0df087926be14e85ae8a8b11dc6d68a22897f00bc06f89ae897b12fc2a282df09792d6634192d104652d4e3cc914a80e300dc0384b4f93e24b6a59ece0907be3d5a590c45717c2309416f8ab6963f1e7c87a45f58bea2ba24f8d13513e10f3eac580e101ca0f3a58ec417056527c64f895c10aee4fea0cec525033a141a588c1ed0ac92c2e07c80f51bb927364df959d2b5912fe4e68b0b097e2d0a585c9cd18c2318a190d2e706411d1e39f8747119d2c1e0a4874f03752bde71a80f11cd1217642e88808b5f16bc1684a4d949a2be256bc249005d28861708a2094bb309c60f851f172129365888515160d1b6636c8bea8eeb05243ba4a2197360b6c5c744bf897e136459e46e78f221b9a50ec2e105b6319a50cc2171431075629881d4943314c40e990d3144104062988100929b08b412582cf129928560dd8220911308ec6b1822d059a092414e888891a71cfc3a386ab11a52826900905b25b5209ea87956716d60b8441349f1a26a57043cd957f05a107460fa81ed03a1272e11d8d62935716bc82241c394ba070c4d583e91c5126ae0e18fe69323113c2268ab2913f190444f48b393961e343c98d3281bf037c459498f80ae10f23bfc77f1531234e2c6862883ff13dc0ff89ab09f2234a0e1c3e507c638c20ddc1c30376080a498c5a325a208e2255c5b10955240e2d1859d200d23a676b8ed31db9220650a8c108f771dbc3dd4361a67a02ac1b04877968e2d245a9802d16a121ae2ea908c90b32f4428a8bc68f771ddc3be89908eff2adc1b58aa888df11bca66868e8cd71ddc3be877f132119262fd8a7a8a1721e428541ff83ea07fc4d5462d8a422e32312c79127961e4437145dd9dea029c7ab45198e261d5a04cc09911d10ba630e907b117109be50c8dee82431094526841e81fb1b24a07406180c203f409082c700421924ad2412181fa0a4409041f7867231ca090c1f704de018416380210c5a0ba419b8ad7137604821eacaf10a720f4400e81a086cb0f3c1ea940e84df03f44fe41f781fa19da090c33707421e8c16380210c62189456b836512e21a44179872506621494a6440fd8c6a018433580610f46413428c85e903ee137409084b305d20b1c050826f16522aac5fa80fd17f10486030866b00c20ba428c85e90bba07dc30c95af058e1e8c33c84dd0bc600843d586f12aea1e8c33c82c72366030c7a181210ece0c4c239886a8ce3220455545198a320184335c7a3209a275415b4519851601840fb84e527e21e8c33c85b703ee1864272904d124a0b1c01091b30166030c3a785191b5a5234258801f271d14665ae88150626007c09790d509610486a46905f024219ac4c782b4885b21dc83e43c18c263e52174c3ab00c109c62708977096101863388061038b0b1c01086490f7506561e484e08323507c7dc87311f6904b65a4833518e5018633880610f3a0b1c010801b05ee21843ac85e31261018631a86710bc61e7416380210cf24134ad787ab00c2107c33482b925ce0bec0ca40618ce20b1c3ce85e9209a0a1c4818e29058e008433885e90bba2bdc0fb89252aea1e7433c904d0dee178c3d595af0c8e15f40c8807716160e440e28287163a28744818bfd23c628243c68555111a21645fa83910c7a196c05980c300c2031c2168ed11fd217ec28c4061858e0084096801f00c2523418940618f1a1554446885906d2028417592c9060a0ba40308415076209c2030c41b0a1614340c081f3289601841dd89f085d30ba41e04a1da94a2874009938e963b240c70c8b05960a2aaa585c6f70afa4bbc15a4b0580d62ca250ed4a527ca4e3ca7c951129f6287434c827120be536a2bec2fb0af92bde52f867093db27b41fb467b8bfa29ea338c63515ee19c41488d3f066e4fc427381f68ce30a2c69f8af7066e)) (q (ReplayFast.packedGroup 6 0x1d1a3d8c903198e13a4a468051009e085c478432d81b20cb21a2c0c506891dd67f9900909063a3a3b5c77511fd1d9617b8b8281771e8405d42818f62231213fc27f05060a04712474d8d024d9228cd43f293e481228bc51912b106260aa82070a2e062409d915c8e9309f49df81c28e830f6c706473f8f7612a20e8c2ad03a11c6e22a85bd050d1b860b18b4e8db716ec333c5a725fd19162f9910900c1188e2d1803704f608d22edc2af13e1171614480028adf009c03f4561aa6e0e743fb856f0bb51506386836b19a113ce2d386f709e6174229ec95100f1146600387950bc2179c28c44fb805e093418144f38e921d044658a6088df18ec062933288db0b1c884807f00c111ae686953288c30a34001445584be10ee00187728853168c968823487f71b6c37086df1dd10ed63cb85a70e7e188c337894914c106260c4914087430a2491043958d9648121a9c2eb291d05663cf88c3074210ec8a58d8509f648040ac80ff06a6006a1bbc0cd21160ef43e243678006042a196c003021d0b9626c820f06ee05e2131d0bb09d108662268454836b279c20f90950f01034e0eb843c815f52a4196868d0b2901ee3f18a76805b168c7ce402780060a2401680af004e02f4a3083c524e2172c16382630c2a06d49e3821919a608641728a0718fa31245aa8cad05660de41c9807b0c8a034c2a08c9319ae478c5d681870f16299c45e866684330b9410c83b506ce0acc1b48379072601ec5a48b1b072a2d6a1b3c4d7092a10a45014219858e253c5ab807b05660de41c984d7148a2eba0dac263000600b405780bd043201d4116807b0369098e001802d015e009c05e82190bce17840398075056e107c116809d0c2243e409e802f13ce21cc17e869884334be42f086ed0de6086405c860911b2107a10cc6f724e20d9c10c410d89c200ae364892a804f02f400180af0bce00b497c802707f604342d6802b109e1df4270846d05fa098a086c003015e4be406d810d0426009c1fd802b004a044c10282892442179c93885e1005a097c6c281fd0c0a1dac230858908da33ec25986f90c421a44383871b0e3a14dc154830f084a0da430a846b0a1e49742768cb688d703a42358e6311d200ec2798f291dda3c8c79d831b262511ae65f8a051971118613284070f6d0fee01586f70dda1bcc1fd8265119618243db43fb8056075a013c00300e601d4013802f045a0adc001807500e6009c01780af24e200b42e58615076b04a4503893b1456253a10cc25f04310d9e50384d71275086611680e906ce281c226894e804f036c0868213276e000c057807300ea009c2049169097e107c0eb86f7036b0ab46f440af800601cc03a82c717721d940da8025015e086425f8409105e107a10cc1b5015e000c03a82c70eca009410c802d1a1a13a41da41b5805a343405e82c70e7a06d41fd829b265a06d4163800300ea0fec22c802d2b5a554415684610b76361429f84e7076b3f8c172c2c7228d06d605e92f9058e1cf401682e5076a0aa415b95ad2aa218ec85e85b9036a1e02230c2c72b5a13a44df43b5858e1cf40018289244203642088acf083d0b96001807508b202f4163876500e600bc39e828905ca11ac23082b70552036463d874d076911863b2873d0b4a56b42308b7485cb02f4163873d005a000c12f80e909ce07f417282a9056e55446c28367078f0b1c92d914686cf28e476f42e5817a0b1c0168003051242e48978f9510821444a90844d1fc506d692d87a8805b000c144807500c6171405e915b26e64be406a81b51a6a1e7c378802d12120012016c2c70f3e4be469a84dd22b64f1c1d593730bc2179c37889a708de43d48a5850d0dee12cca3083c5018e4edc10d88d9141e0b94099905f02960d9c2b0818d005a21da0c6cca7196a202463b402d805a31d463c83c7185500b60c6802d19222024646418d99562024660402d8a7a063401687e9040e2ea22b0c2c712c632ea172c2e5121a2082172c02b02621a443db41b5817a4dcc06a915b279a1714001828900e601d41638765005e06d41638bb90e7a4dcc06a946122b6468c00285a52b5a16e417284b1025e1d1418942e5a6e603548ad8005234651849db821b0ac20b9420e8525101613945b0826910b22f847444561800a158489f841c8ac3086c20984e50ac106d605e937301aa000c03a8073058e1d940178113051217148ad93cd28c24edc10d825f0316048c19582b7056656b42dc84b1036a0b9620985650eda1b0a0dad37301aa0eac16380e9061613945b0890b05ca548442c8a3913ea110c27981b51e6d1d162d388da8b8b02f4001822d110201d42e292f9043642e48ad8025045a16941568607128e4bec4c985b90e8a28645a949938c0e0ab4116899306012d4e2f089fb1bd1242ea398b6112151d163a28b52910301d4410873b012a4dca316c62d11012fbe2f48b60931f4b6c4c7825c97c33ff47978fdf215e3c425eac3c9095d2f4e3b78d188b7f16fc9ee4bd18cbe0b9a3abca11062511f623e8f948e331c643cc8756979f11ec71548fd8c7623f24e7c9cf052513e627c841a97932f2465c4bcd8456017c0174bcba8fa4f644274bc9994e111c65d4bc78dee17ca335c66b09612f161e592269787070c95884ee978351449588ebc977b3e6c7ce872d1f2d2eee7568ea305823ae25dbc2a10605) (q (ReplayFast.packedGroup 6 0x24a465c0011195231e00088c69407000492c48bf800222fa348c0010d211f0600087c090d3000443447e380021f8a3c2c0010f091e06000878084070004101450f8a1e19dc2f4800314060b1c01086770bc61e7433c87ab2b5e17a450b8bd700da2ce42f48bd71c320cd43b28c2a942f280c33b85e9142e2ca40358e28942f0b6c0368e0a94070b1c01086770bc61e7433c87ab2b5e17a45558003150e01bc70c83350eca2b2a287c2c7004219dc2f1879d0cf21eac82695af0bd2110428787650d711106555844517e90bfe17f84408a1f000c14342ff889e5462116c29300020bfc116850f0002169c04a89fb1b4a174434486870e8a0b1c0308d3f055625c402180c502960c0412182cd043e28da17fc001055602541168a1714060bfc37b8a3d017216ec27742ff812a36942e882ff06f64bba50bd0cf0dd20bfa501c0c51405283e0008a0e94070a7c14d82ab012a0bfc0008a03050e283e167888694071bdc1169567017216ec50142ff8b4e27ec4b885d10bda010c11082ff2b6e01824ecc001045a143e51e86a90f6d13b6287925d09da342428f8d04898700044d784b10406130c1e849af83f63ec204cc00101320aa24c8c9911562114460e48d197124e12441c6510969081e10394348e1300043cf80fd09ba27622cec015004a0d7a29dc0150a7512ae2ce84aa8e0b223c3f0888d1066283c5b945cf8f4a2c0a2d8ccc7056514ee01289ae86bf293444142e589b228c444888c90c822254446851f0a761e3c19c882d0d7a054c4689427254640e41af82e50b62173c3848704941f4b1c8db471986f21c6221fc405087d281e57784b91fc5280e7df8fbb07be387a38ec7550112125a180c0070b2a0aa438e8300930f018424b489f8e5a367a38cc0070d9603fc6be87c7049e1abc354898688bf111422f44318c9610c46aa44838d02120c08d932287030e0438c435f8736227a140c29b06be07d414043fb87f633cc76249ff849216ba4f9d2c5197927a63fd88af0e99256e4ad8b4c93cf0a448d28b1a8dcf1af437349cd9206052a4e5c5bd148d269e11587ab0c9a2e0c35c473b804e035400190dd0e75264e06f8438931703c454e42b9852a0ae2139c04b0b6a09ac9a2422984e6262c16e8ac304522ae24c5cad304522c32139ca1d05b60b8413948b3989e300c16d8ae888c722cc231497fa84223dca52480f9d120f947424447888e40ea139cbdd186640ec44888c909b21e44a1c86bd04e6491a389c5950e2623643ad46cd84f64ada006d2b7001a27fa342c6ad101d112e22586848b23164436647e780021f9a4b1c7a320991b463688bd48f070b3c3c14197832e289a4a6c98b175504ae1058aa0813704ac04d4023858e008a493c25b0b0608ac2bb8b7f04a909c69928270923b009c49343d58b060f5233ac22b0ce90b2610882c8854f00741534545804e247223cc4790a890e8e1d1894c86cb43541b24673874619ca3a5c78d0e95063e003818e92b3168c5ac49518c6a27324a7c25f14411b362c186cc886316ec2184865845a2192477c5a911dd25262978a4092573e7c149483f858e20fc15e48b18b86489a41fc0230565203e1c985168d0b1b2c42845ff8476358c46388f30ef5123e2598d3488b3147c1c5d1c30a8220ec4478615052a1f8440782b68523081c1048a86842746ec14840239256000c31c82af0c0e08b4a308b6f004e0ab40118461000602d4109432ba9ea4b6c6c2421380a608b418b830f0426048c56b89f285e312841e742ed804e042a150c0032a01084e11682a113d10636ac182928047181c11685a9055a24ac013800300ea18ec1578949047611646b187770eda1de434489570b8e20fc0c694970716084c011872525521384150832a831b24ac1568027000601d431d85a91292116411d8d630d12255c127824b107e171c3b682af031a452c27085a90d1208b4359894f08ee305c015418d92560ab4013800300ea18ec2d486071292116411d8d630d12255c127822d049620fc25987790b8e3614383853f055e097c031869b01d2143420986b3129e04cc1848477182e052c154802b035e044c1a184e126e6031c0c690f312a20bc41768ccd175e062466242f1974a32a40c48caa85db100422188f11efa22c411982070fea1fe4088881905e20bb417186850bfe123c660495196ae2d445a38809169906360c68cba929f28a41868025176d20fe3bc876d218a20fa4a4c92b004e118249dc213142d11662d4863b08b2255c2e085c7125608ec6b18027141a140c13e4459855a14fc11d8d630c76116457082cf11961aa43d444598d0e1a342c1892b000601cc03a825d08b20cba495c2af0215243642782649217548422685109213009c4a048f19da216747f348e98ca610dc2dd85c708c123961898c992591229612f80028013229445687ad0ffe002411b48db89ba5672366c6cd12fd23169f8857520c9151e2d4805f0b8e0f4c25083d125ba08ac37a88d90b2a1a2434685470cae23b2335c1fb065e268a195c74f0cd5057e0af832a917b3e747cb847f1f25220636c8aa68dff1e7437f4877866e10aa431cbaf11ca2a72420c00300c1040e021814b0206240a405c6f70e89040e0138102832306447c58f850e5a3e223e2d2eb05511eee3bd8862820704140818a37139611823a3ccc700a611821dac5a9076a) (ReplayFast.packedGroup 6 0x17dc05788e115b9102e21685e909321e943cb873d1a1a17940088635058e196c9509061051200fc48e8f9510b22b7ca938971202619ec1558f3882c310b42f484990f4a1e5c31a89250e7a17942ef8011058e00840b0858b08d2165406280b30186087ca3995990a72102c27c446988d22bc406280b30a6e13d420d458b924a18340b045238c660ada254cb7b089e2a52216c5e90c6a00442ef842d124a34345b089630f4619f40f584af277e513a216c0111ebd0ba625484ad03e607ac0fd85230a7102de7448de507be3a0a008c0110c6a17a43d88f64802302dc00882c18b1601820ecc72d05d1004616086350d263b6c00880b704be196c21281d90f561fe445482ab0c3a1d0480190691f81076631a8011058e0084349842d03b202dc76b8def132a3b74768872d01f22bfa160c6350d263b6c0ec8011016e097c32d8733115a1ffc40e87ab1bde3aac76880f90c360b9c1608ea08c37004412f80b70c6a1a4c76d865b0e6622b43ff87ab1dae3b743968995115622bc20d85e50bbe0b1c010861b0b2a19fc3524733a0d6187479a872d1e61186e2fb84070c36570445687ff0f5609ba349c5e903b2327434985e90e651eae11a93bb006e3792399c7970931076600880b704be196c7b08eb71c12168401b88b903b208d42fe87f91e3e22a430e873305563d3a349c5e90d251d0639687331f8d10ce01b934c87ab3fac7ed83db1c690d4605f80448023179431a85df058e008421987a312c6156458189252aea1eac29291b30a5e00443a083cd093614e41ea86992ab20d4415a47418bd202dc3a084328f631cf427444c3825e0c4a05bc5e909d20b1c45c8cc700a2179431a9061051200fc48e892508da17a42ef802107561e8c4b18499016e1ec44f7831706260e4420d83790d2e13940e38525098527be1d584152a8627cc7a147b1858e1ec245cc6350bd20adc274863512c62752401c34f11a91d06a52873d8f4612622c5c2890c6a1cf44b195c10b16529239ec091086717a427440918bd20a2446e8c9d0c6a0b1c010892509de4804ae0805f086602440218a23024a00ba219c5e90512237464e8b090bd20a2431a82c711ba13bc20f84992b8210243cb8405086610940108a2b0a6d1c5677e8cc688db1bdc2d3846d0dee06643d187150022289a38ac635124a177c16380210dee169c35587148d0f200c45c40118e7a1d0432585e9193a174434385a7259a4dd42ef825f02c245845f78f691ee63be479f80111e911d0632585e9193a174434385a7259a0a24ae0873d09522fbc7b487411ed91cf632586f7193a169c966937504be1cf41448d391e863cf47ae8ef500223d5a39ec9ef00c11a4e51387a309d113ce37b86930e7a2ee42794a2f945e300251ec3270515287e2038a1e94170b1c01087aa82530afc09487ca82d30a3414980531415019e03381688fd3019c3f447eb80ce1faa0f3c06703cd1ee603387b88fdb019c3f6489b80ce226a49cceb7007a39d22b6c9370ad922d651b922e91630144917487d859a22d2417c8f304b520ae2d388cb0b291cfe4da8b4e8c0720bc2d395ad0c0616520eec73f03ba3692301c6030fc51d9e2d1827527791bee26e86fa8e0b2ff416d8c488d7f09dc11a45cf8f2a44d414f9221114225a20fcc72d090a07e21eece4d0b9e0f7c1ee8e308b9f29a47eb432d94b2119c15f832c8aab1d9c2f49294891f310c52f848e89333274581448f8e0a317c59d84db065a2afc035820d091e31442228c5b09d21e442aa9247112230bc43e849911623162247cc5f091e1c142e78c5d1886317c62d832d157e1e4493988911192084459d84e900d626141dd86bf076e31649138c2e8d7f0cb455f806b089e1e4439b81550d361afc0998751870a0c5a2e7c64b0b9e310a382c3ab188515062e58034891f136c59d4447824e0c4a1c4c6150e090cb6196875124e2310c570832d0ea249c465c8c43088e03648688ba70712195c89a918b052a323c2478cbf105628c2247d13500461a1400180bd21110e269c4832d0ea249c462180d921a22e9c65c8cbf0a3e059c196875124e2310c65f82c71976111c65c820f179250dc44787e101d2068c05e83890c2a123c64787af24aa20ec8648244891f0de46b243898a820e24647444782ce123c26b8cb8865b496c36b8167058e310c65d80d90f1e174c26d832d147a31dcae3940d119a08ec44a9221194e111c49c8cb8947b0364123943f18f60b4401389c6865b0b1c53c85f3065a13a47d7432d84360cb23a8ccbd24be317a1dac751000e0ed251cc5a122d91c4e58881a888bf14bc31d95768787117c575416982d205b41e1400180021c4a3b5c0010ed523fe00088fe8f6300043d843b580020ed251bc00116bd268600089a0836b00040da44f3800213ca39fc0010e7d01ee000807a939f00044e74a2d80022ed2073c00101cd28ae0008b0683ff00040ff4a15800228520ddc001037528a60008a2c8d1f000434743d580020f52513c00114ed09c600082709443000455649b1800226c250cc0011491285e0008a3c824f00040934609800218224bcc00112f11d0e0008742939300044e44977800225da479c00111e522d600088b48a73000429c40d180020342443c001110d1c5600087148a07000428148d980022362310c0010c41235600088d4919f000446740938002)))) (q (q (ReplayFast.packedGroup 6 0xc5c192812712420e441bc83932b6e14a44e488150e7a4b242f3867f0d2a1bec0ae815b12e6141c276415b9cf60574283815b09da00f4763415d8a6e142c2028aef1f21056e28384ed1d8e4ab47db414d8c1a17ba04fc05b03d607cc04f816302ba56dc35389c8813f07ac02d809f2b6e07cc4e485a703f6204c2c485bd045602e42f8409f82b6027c98381eb0ee2016c84885c502b6169c08385bd0456053437b847d03ae02e4328860105d215547a1409f8b4e16f404f86f30be1027e19487810b7a08ac415860f0c12056c02d81d3005e02cc04f41d3820e074c1448a6c83a708ac2de83290f0220ac307805b03f60b020bcc01102cb18348bc414d8b7a17c2083c5bd00b603e48bc81070c1a4f940fd81eb226e1f9c12d863523ce107cad784e30849041e02d80f90b7a096c0b1810717423e549008612820f07ac07c8ba103f60534021810700b616f412d816322f205947a187232312010c2d2857b21be169c2f985690c420b2c2708467205a149445e416581f210ba0a6c05b023e03e42de9179045600bc2f785a51a0d03e61448e171d8207ac0fd8289021e03e47a1825f03d6016c08f8011051216f40e985e527ca3e742d182330ff220642598133029a149c72b82190bd6424c3998165064a091c9848719061e0e4c1c885f513ce262c0bc85210faa2b543f082448e6707ac0f9816309ba273c5328f908bd7004412f81eb03e656b42728f9b02c6273c15f8f910cc60b9a10cc1d31e86016c08f8011096604cc0a6823b15162bec10c8af907564a541238165159a1374a068afc81f33d0c07c8f908a4f08ac08f805b008602cc01741d39f2a074c14486130e663e720e9c28900b63e540e9816305874ac430941d380b6047c0b284910456074c017804304be395c018869b002216f43cb84a7151a3e4c34082c30dae17acad685970d362a347608f9b0466149c39787f51f02219c18292af1ef50b0e1618ec08f2f0a2430941d38512016c0fd81eb03a61f9c1e086e18dc248020e9c25f1cae020c7608b6703a51d065dc88148e7b1efca8947338b4e004402d85bd0bd64ac4253905b0ccd1a9e2de85e50b4e00442f5805b03f608ac123881302ca199c353868b03b91c8e2de864d285a1c8a0e0c129208906e60dc81c104051c1626e8cfe8d4b00f49eb46938b0215e42f8467d88e64fc4964467bab1e17ca337cdeb1c221c447014667a5b6283c5a7465991ae24422b2c76d0ac917c62f880110bd507de0fb8c9686434904190464ba3de1144a9046479f961cb47e4461d9386188230dca5f0be5186601f82bc8c1b186c061864d0c364e8c30c801120e21e943b78c290c1a3e5230dc6190022000c83887a518520b1c9c186711f29186683887a318523432306c337247620322fcc2ab1425079e0c381e710720d321ccc399072e31ca2b4d091212615a22f4c5bb0bc91546a4385508bcb199c00886188387000c0e144df8762137c243443f8b7622fc21f90bc8bbf1bb4304882a89bf4acc24d801f13621be426f458b872254d44a180bf10a115d69f8824f1189024631a80908ad70e4415941f783ee2d2227cc14923250d1680a872f202d05260088345072213e40a4800300c216f416380211116217c5a545398b7a16942ba45339836300a27fc2f7134d0d162b581490022000c03085bd09fe0d1429c82510a660a741a8887c8a671e7446186cb0bc616f400890450a6619aa29cc6cb002214e44e543458022000c030864d0c96191c33794ff003a0d122b5c5e30022000c03082c7004207ac27f8241137614e62f1879d0b7a230c299c5752ae913fe2f1879d0292004400180610b7a0b1c01082570d72295414f8391144216520a4c011000601840a485bd22262d2a0a4c011000601842de879d028e05243d984ff04ae1ae452a8a190fe20e4446a830e89ff004400180610d9605240a385bd00220314537839104b2272c00e8d3c89f325d419b44f5a7862ff20afc24d02bd12a69678c4c86ef0554106806b06ed12668f887ea826f2134071813686ef11141bb44718e0a2b8a234c02322b110c66f290e31c5510b602780511429102e13a92928427195c4f8955304250f36391806485d30b1c3df95132a061962160d04522f108561bc82fb06210586008856e81eb09443bd40afa00a0fa471940918cee0046008863501ea02bc048828b084a0b1c081d22f009e22c450a40f5818a02bc08182c1015f03d4057842d0bd212643cb8635124a1cf464e85df0022085406182e9082a1014276816085d30b1c010884d083610c4174895301bd085606280f482c310b42f4873d1a1a00447fb40f5815e10b42f484990f2e1cf468680110c6a0b1c0b0938120c20a2420f84252442101420380f482c310b42f484990f4a0b1c56e80af085a17a424c87a50f2e1cf40088635058e107c686894d04be10242028407042a05842058289084a488407a41619a1a08541e6806302c10f368098edf1cd60f34807440b9bbe37cc7218e3f079b16846c1853682c308546868ed502c2406c7368e990b4214cc0ed85f9027606942548a9101022a5a0b0c53709fe39840d1856a81eb542429b40af8bbe05841e6801109de18d42ef8161079a102c2168425083e17a424c87a50e7a179400882c704be240c14484711a1a0f347ca8925058e196c42c8fe313ea2b7c4fb80f5073a) (ReplayFast.packedGroup 6 0x90427281f282ef4bec1f582bd0c7210ac096d591085e245c52f835c814b005c05280cfa8ba0de453540a58086010400b80858b8602941e789f12442058c83294830bf2021443240a5802e05e40208043002a4bec182838520ca54c424b40858c720af200bc1790026010402181bd14be06543608017051e004c0208179037a297c0ca812d053e029402186c1002e006400a8193006205dc28680cf035602141c989ed094902167ce850d14be18bc70b8f8d1f020f841568f99177a02120d5ca5f0026006400a81930d5a0c2c3178f80819f143414f8a5f079e1b240e980cf03561bdc1498aaa819f3e540679387144a2df42908af88357297c24d88bd15b905de009804102f206f452f819500861b0400b81771f3a006402081790086004c0de8a5f032a1b0400b8015032605dc0d5812d053e02e4356830b0b7618bc9f441d38032004c3cf83650df60f2405c41ab8856184c7cb8f9d09e63e520bbc69b00260104052804302f206f452f81950d82005c15f80311d8200b42018238825b004c020804302f206f452f81950d82005c4f88f8d1c2e0f6c7c840a584be0a8a042c6d716c61edc33f89311d81005e09980170082004c00c8015032605e40de8a5f032a04b41cc82bf13ce010c018817715962a1c54e833502a62aac171828b0526179c40d88170f861fdc1188e4f030e029497680851d561fac14f83a3106a46dc57441778266005c0208013003200540c98179037a297c0ca812d13ce010c0bb8cbb16ae2ebc63f84d100d6061c3f480eb1bb905de02081bd14be1b5c01882e102ee2d1c19e806b106211441f9417785c204cc00b80410026006400a819302f206f452f8195025a279c0218031044a0bc42f381d302ce2e9c0358153030e07740bb87e90faa031c06680eb0fc2204c65381ab0d52173c3d741dd8032059c2f08a5f0966131426b8cb519721bec1dc80b90616180c67e41d394be0654096822505c20bc42f3828b068212cc26484d1096e2d545a883b90df604a42b086a70cce074c0ee434194be279c17086d706ae01ac078834110621fec1188e4e86af11442e582e10dae0d5c1a0883107e71fec1188df086af11440a981770fb2212c1f942f193ce56dc22e832d170a488403584d1030e2fd406687e8844b0b844f3829308ba0cb45c2845100d613440a981870a5a1fa427a80eb01fa0f3c4cb412d94be279c096828b191e2b545d18c73192a2d24228815300d613440bb852d0fb2324c42582931692134403584510b960fc41dd9241191a03344048c9111b61a9c37d412d825a2fb20dec1790026006400a81930082010c09982250526564434985a5265a0f5c15b82cb10b6279c14a81bd15da27cc4b6852111f207da0dec0430082004c0bc822505260a2c08381bd06ae3e520dec013002a0894149959108d61694349932d05160adc16682bd079a0f5c0de842507ae0af40e3820301a613f20dec2f1084a071c2ab81bd040508962f982a3044a0fe419b89fc87f30eac1c284e91a1a259c7ca825b910224640f8422584b6227412a8583044a1f74411838513f60fda112c5f310ed05e600980190082010c69f806106f618d415e8305061605e4adb889d044a21da0bcc06120ca05e436586ff114e13844e889ca82f3018490084e502f20f721bdc01105250d760fd871c854728d49d84195892e0a4c14585bd04b9056633386fa81c7298c7ca403b9da200ec72f407fa73e0884494403380fe00ca06dd5250042264a019d3151bde00cc72740d3a4820adc99682a3064101fe01c807f01b6034c071922e81a700846e980d281b701fc01c80270e020c2c41f407f80fe036c013803900620d7402a860507f20564a2386fd12aa21343cf84e1032a126c251837b060a1a64832846104ba2d3c2348d0f21f10dee6f481bb1275056606d86f50d521abc1858007109e243430480b907fe065410d81590ed50d7606d802706ba1aa4357830b000e06a203fc0390062008403c807f20c2240c4e6805516ba28dc920864f0ca64f642ca837b25f50d76a238d8480730d7472780391cdd15a644e8a5127d50b669e2829b05b1158606787950d5a0e4c3bb85b90b9912e625c84e71f290e261c48a308a534faca83843c84db10dc4c9812304d9149e2d085608a170f1c57744f793d22442236c46d178d138e2d385f082c30a240b04059a56a160c9f292b300b22852240c293002211f637b84678b4e5642223c5bb27c905be9c288d102dd0f8e2d285f086530ca4669844f15c90ca6228844d15c50ba67ca8f9107c63e62161d1fd277e27f2160ccef09b61172115c09d265905860b0842e843319ecad64127824e169c00f85bd0a52009400b822b0bca17c4376866728e607ce1618f9482bb16847cd41279d82049c7a18e7b005a007cadb825f0a5216f412e82bf1c2e044c3e793bb0ff2206403582e2824f057409341d38b4e16f411585f10cce180c37985df0fc6567427b842282bb007c2d385bd04ba027c115815d0f9617942f8866708fa1bcc3f1959d10f21a3a0aec5bd0d16179423e415b89023e5a093ce7b098653a204fc1eb013e041c0fd844702ba049c0ad809f020e1d020aec325013e041c189415b80b616f4008917904b6531c306412780b616f4093801122f2096c306816323ce1382093c6d7013e041c02d81fb03d607cc2de822b0626)) (q (ReplayFast.packedGroup 6 0xfce1fc816926fe03544818095240647f4200827d245e04bc15f825f07ba12cc5778f2d085623c49dd87f5100e207c1f9895b2a42144431f879324590fce06a8aef26fe0fe4481809511e2097c917812f08024eec3fd88af0ffa1f0c8798169056e0084315828d04960acc9018379027a25ba1eeca5f04fa0b0e1d584e8831702440014169a6fe03543a3413d870a00e406a937f120647f418392c906063c6c2cd867f025e04f47f38a4b06520ab44ea413d8dba4c643a689df07b23f82086c619021a0c5a097ce851d060f64746410d92d60c3206ac0bd28c24edc9bf800300e601d412f80e904fa0434011842b027a0f1c10d9373234642e406a812f083a149429885570e76062c82f828d0f7605a412e90bd06f2065a0c5c21b051a4a5c0c585ff12920de441f418b89ca4bcc1f984c3096104be074937f0006097c0868023085604f41e3937301aa468c9db8073058e104c402914b25be1db420186c321ba1cec161818b025e27ec189413da6fe000c879827d248236148ad87710ef2019441f9447137a05a2086c41f056e0274069937f0006437420f842500ea09f44e9809d027a04341ee442b880223c445d440387ba0fe49bf807504fa4dcc86e80d5138a13921fcc00326fd0fce3b787770efa1b54234816887bb13a413e43c98792113c2288b7887932a4c2268a90876b23945a743a392be25721bec53f000646621bdc5bb07c506862dc83e281a30684068437788ee005c225425b90e61c0a0cdca5f0a7e096a0afc37905e60e0c878815f0086066c3d3880c86cb0cdc7ca43618c8e3f321aed07f22f10b0e3b082c285ab0ce416a4357898a0dda1aac01316ed0d063c7886a812b004c4ff4015802a0252096c58702590cf601b86be85e346b428c40e78442039a15cc675108508be11784fa854f0094153418989760622133c26709550a3e3268b8c84a72c2c5b44225920a15220bec7ef02f901fe3cf8364809f00ac45a8041139900ae917805308c200ac37b84e3076a27ea015c041245e014c0018461002216942a2842d20c222c401582af0c0e0084187804f0f6e1a5434b82fb0552488403f8768809f16940018011009e181c56782a9145a0d6c467855d09d100ae020802b1399051e30e89ed0c4100ae917846f0006014c01584610022202a015c05300aa00740108041028e13a4270802b06c219f41874147828e007401082170f8206dc2b54157844a094c5c882f1184e152c52e815717e630041478c230572496c55a42b98e1a061c1b59157224a114c050861510760e1415c428f9802094c5c8815717e60bc4613899f133a196c3d28635051e0dfa0abcc0106ea26744cf82530a960bc452e833d17be14fc55a815714b6308a19ec82318010cd6591861f0da61b3c1be42f18fba3002147c2c7156a11248268c0c84a725d46004225983e0eac60041f3965e174c59841dd8d521abc40941d3862e00646f44095804a025447a40a79e1a029c7e741bd9c5a2f3c71a41ab889e334a0abc157216905e61068b5682130f8c15d408595de3d6a00cc0190086029418282bc803301040188043014a0adc00a80190c16271c9964019808200c4145837b0086029415b81ab010a091c16680190086005c0208f4311ba13a4084864b1eb5006602080310516010c05282b7010a0a7c149837b0032179c3db88a1003221cc00b88870b7a010402180150026064c0de862110f2074c37d817883a714dc2768f60837b49f45e0859127ee14dc7b04085808200c4149828b0b7a010c05282bd056e005c00a801304ba0d5483280850c422f02042c04100620a4c02180a5002a02120d5c043014a0f5a018c043014a0af4182804100621dcc14380132b6e41940bcc0132562005c02094a48063010c05282b7052a0af400b80410062006400a80130266064c1eb82cb06f20c141858f430216279c5c281ab02f229e45578b2b0dae01ac33741ab96662adc299806b1bd6380c4ac8e1082f306f45f640f9936a006a052c0130032005405285a5002e010402180f906f60a2cac885bd0c56221443980b902f21de425a81ab05660c1434c92b3294906ae156894b11bd05e605280410b4a0decac88019051616f431580b9110a005c0bc82ad061e1a5431088dc82f30294020828b06f61694ac880430026005c159830502f21be4a5285bd0b4a4ac44628b4e82f32f04a2889f111d903e600b80410c6a25fa052c0170082508200bc0410086042c00b40858d264cb200bc041008605e400b80f9010a0292083c9e7065a074c5b140a5808601040098015003205e400b80f9014a0c640c980310266041c182830b070a0e4c83281ab04be0fac94a93090bea077427286d7067a20c43fd823104dd0776268831927b63ff4970869f0ff620c419e41ab93ce419424b832d16c604b40d5942d056e0a540e9827504dd074e5f68b85037b148447c41ab87ba138427281778f3e238a096c5770b02094c529410781f20af497d83eb020e15dc36982530caa04b42e44107a85a041c0bb83ab14be25820bbc82708b5041ea9c862881f3053c1bc86c11afa03fc15e849706b2041a052c01702f2006400a80410086029407c82bd056605dc303829b029e211c6be849711de041e14987190e8903e6052801702f2010418280f9085617cc1208107003503e6182906500260104145829301f2) (q (ReplayFast.packedGroup 6 0xa3486e95c1021e035c5e580ad03d6043c06b9501004e0a8414692db04825704082826501d20adc291834f25c903a6a808027054202b40828ed104be3f9c41f8e5f01d20ab48a28f2c821f02b4a80810500763d6c76882a104be009c7f382370ff2206416380e9057e084c5e884691fd1035ea80802705420a3490095c121ba02b40828f5b107e086c0f580b524b60b1c96d80651916419413289c505e6520c1c9840f081a1c943d48780815b0a8405a84a5021652ec8f9810f213202b45018f91139e0a4ca6980d6894b02f401393b728c2280c251c0a92b82118206bc8210632044c7ad82a11c523b4424e87fd0f7a043c06b8037016a097c0748a011f9e13bc025801500e23fac2019313126e3df224ec33d0c46168423ecfeb034a3fa21c4ce6f09123b72105c20b071111b661c8b71192910c637484bc88233f8c7f584891d09102e7ad816f261102de05b83c102da10c209bcd350042075c09b4199964a21d453f4015887e11b400886db034a102c01086f70b4e17943498bb9293e13cc2de819908fa4904212841b002a104440981f503da1594283415b82b639ea23ec46d00221bdc3a2846d002211f40cc86f70d2606943a1927725e111f6059846d034a0044205802109e6109221fc5a70dee4b34345839308da004436d81a50816008423e849d084a02cc15a8611087e13a224ec46d0022102c01084f288fb11b400881a508160084279841a88ef1a94737446b9fba1924768445b970a0b6c54e443f83de1e64389841088170b1c013847c880738a40b68e84880304ec73d43f9885e0a1a1c0c5a5019d05263658842819f01dc0a48381019e091c4e089f1053e22842bd8400819f0e040a4839325b6145c15e82b50d26033c977438187f20524144839309de145c15e82b50d264bbc1c084e887f301dc0a4824713820fe45dc840187260fda1fcc685029301dc217846f0c6e0e4c18b830f024608848bc80191049027e0a4809e80ef0b1c010807686ff41ec11c435393c2278a16aca5f1971081e5b2837f08060d4c09e8cbb15f601a420584011a2610fc68883f9177e342c103869b05a9102e2008d13087e34441a9813d07f22efc2018afb190a2d9465d814f193e0dac0c3870d08b6340483282eb069620e444a83f50815116e3c485d926a50dfe1d58cba86a732ec1a987dd1a250d4e21f8d1119760d4c1fc8bbf147e290c5b283ab1a1644141bf8c85029e327a21fca5f197510b62f38d2e87f325d465d435388062bec1d583f8840f2d946888a3f1486342c9f3899b07ea327c448814f06e61f5c642882d06720d4c103442b830e079c963849888170eac6854403a4b632ea1c4c3890ac510063ee8cba87f3113c68543f38cfa0ec21eed3eb29490df62218e1c86db198c987432193e202a218ec93f0525096e54c8ab10a3e2ada12ac51b140904ae095893d13c9094641586f309c5075688488430f3a1d9450588c28337095402b8528800f1f7412d85770b02160c2c3800703aa213c0cd86e90f42424c128837503da10fa0cdc00703aa18d400185670be6066c3b985f3027a055ca0185d31eed066e31a85f30b0e160c2bb8567070a0e941d381eb03da1dbc36884b90352171c1e780350662066a0eac5670c6a0df45778a5f000617cc0ea87730be604f4a0185d32021096e0038635285a070a0eac77302ad001e3158639000e49c401081d4800f0e1431c86350ace001c29f83a503d607b412d8bb907c60dec4df81a9140d096e29f825b0c7218ec2308053245e25c212dc25b0c6a50cc0c6425ba866534c31581d584a206940ea42518f42096a0eac7a10a850696008863b034a07542f089fa83ab0f8c3548602834b008401394d282d307f4a9840bf817e02c43bd413d97fe04f40b48b2f182606941b58bff17e2053c5f594eb14be055a0d2cc13165e0a845598bff07564dbc60e416997fe1f74612413d92ea2e3a097c90320c2008403c885101be015424e41198c62215a086c6c50d31034e009801d04a221ba054d1fd025e0c6408693ad023249041fc83dd02d20354010827d26fe02a4069828d0c72013c02994f5131e234c20985831206192c19488150dea1c4a097c10d275a05a406980d5021a046492083dd04fa4dfc879804f18a60e0c190812e821b043408cc09107f104361fc83dd02d2035413e937f021a47f41468053245e02a4285812f23760464156863b108a0c5c18681d516d60e0c1ad85030c9504be0b483f901aa4dfc879828d00a648bc09783dd0ad64c2443183dd01aa04ec94a40a982d20fe4200825f01aa4dfc879828d00a648bc03e87fd0f8600e409783dd07e602a479692b9252a04ec98440a982d20fe4200825f01aa4dfc1468053245e01f43fd883d0ffa1f0c097863312360ab442281a501520db40418a5682332754285410d82d209f406a937f063a014c917803908020fe412f90f304621fec45787fd0f86046431982470496008403c829b021a0ab409e89d512de13a21f9c1691cbd0c7614683f883ef140c3594119857e0fe40b480d500424dfc8798903012a48bc15b828d056647f431586390496165433f920307e604643cf896928fa232a08cc12f0802102c3fd88af0ffa1f0c3fa8111100e0f740b480d50c9647bc4ad95211e5a18fc066839106f2207c57689e703ee0e6409e81871efa36a408c831d05dd) (ReplayFast.packedGroup 6 0x3b4413b85a51fc656e461489632805019e01d802b13e20a741e7804d006217a424d8fe100ce003c1e583191da23fac7ad802b009a3064714803704ee168c11a87f50222020c7c8808b1d0a100c44b408b803224da041cfeb0d023df408e82ee80cf00ac01d83cf09363f844f8829b053a3d6c0268c191c5200c42dd95c12b720f4478688f70eaa007c1aa826b1fd20c0c7c88ed11efa0c6c343404d9f2200ac01881690076019c89a829d053e411c32b80e5005600c40248e291eb6013476880d7067a1fd443385bb015a008424882511fd6020c5e6874f0116048c09287851efa3f84957847b08fe3f8c7f28559082606ec20a83d7043d022e026803b00ce44d414e802b01062f3408980311da216ec05680210cae0a7c1288feb0092097c7428403112e1f3c7f085130821020e0158031007601247ad801714d9019e01595c1009b00ac018803b00970a2c024c3a1279900ee0158031015a3d6c7c880490096004402681fd04024fc4629803b01f6438201dcf5b015a3e4402480310056012c008804d03fa08049f88f0d18a60c6c7be80630b960eec1f6884b11260154663922f26120454742803b120217d40b58307173e1becaa3404d80923d6c05680310056012c008930900563e447ad80ad0092012c14592db1c5200c42dd802102ea100c7f1801927ca05a4a419065138a0c144428942809730649f5898680930e144ba81d3070a0e940f583a70ede297c69f83ab0fba00c40568f5b002a169c7f18431259a12b2018d1931fce00ac0568f5b00620afc0248e5f009633d47c889f105063b4447882330ff2206417180f11c52306402a828d0c760b34156922f0a7a0774527404b80623f9c0248e5f057e3d6cadd8ed0809300ac056893f1da200c47f38f5b0056176c67a804904be3fa42cc82bf1c5200dc971404980563d6c60c813d050a38a2018c04900960af4018802b015a0c72025c0492a7e01247f482ab1e5a17f47688f5b19ea00c412f930e809300ac018828d25b648040b1824f015a008423a40319fce00ac0568f5b18324fac24b8e291e1a00d4024813d0cbe1f744ba83ab1da200dc13383e905be174c58083bf02ad00ae7ad802b009a00c47f3919319ea04f41418f9080633d6c05680310056012c015800309de0184015803122f200740268925139638a47c8865b1fd200547f580670af23b441f780370c461fe4454810480cf0134030802b006224944e588432aea0bdc50586210c890136015803101521694026862705722102026c0a9005600c40568f5b0097186c24b402b812202a476880670096097c0188fcf1eb6080406b8f0d046616d402687f510024d14796802b00760de415682ab2a5500ee7ad80ad062e00547f18901261100ae025803104023c340338f9104be3b447ad80d704661fd440080a706363df47e7804d0b6a4d1479680ad060a0c240918feb1162020c01582af1fc6254401d86df2a9e131401440839696492a033c04b04be00c47e78f5b12ea297c1c283a71da20e943b781eb0152080406b8f0d066208cc2da804d0fea20049a28f2d00ce12c42578c17087e2392033c3ab015a3d6c21884e71fc5012e025803100ce0284a97406784be012c7f48ed10b423d6c7148037046a1fe445487fb115e1fd440088070ffe088c05480111f9e00c40568d971cbe020c1b482ab1e5a17f41398f0d07be3f8c00a8feb01161ca4396872b00ce3f9416281cf011a297c43180e90d3a4a52074c6d7075e1a8c3f985b311361f7c0bf9308811b1c9c1c2885c81173d6c00880ad019e0e142fa408384be012c7f48ed11c5202a47de82b50b4200dc11a87f911521fec41e80311f9e0f7c7f180151fd61cbc1b7834325de17dc436404b815200447e78e290096097c01880ad00423d6ca1981a51f223fac768828b2b2200dc24e80d70b7a1b5c3fe87c307be3f8c37c86f111b2165433f84290106397c15884191f7a1cc47f240839f2238a47ad80f1028a141437581db0806020c79681a30032052c1568300806300c412f80e91da20afc7e780ad01161d1c06b828928263c32045cf911da20afc7ad8e29052612743fa880707be3f8c0458fe9055e105c796881f1fb9022e7c88ed1052600547f58f5b1c5212743fc88a90ff620f43fa880701ae0afc0338fbd0e5e0dc40d181d280cf0aac796881f1fba0aac7968415113e3f92018ced1000638a401b8f5b1f2209d407482bf1f9e043c7f485a1067a1fd4400933907be0f847868fe31fce005442d806705560b3c18783170426048c018875514a20c0a033c0ad000638a47c88ed101d23d6c13a810f1fd23f3c2d0833d07c23f9c01b83df1fc60afc3fa880126723c342de8807009602841d78d97056a3cb41b48385072217f404689e7052e022c033845d2b5e55d4492828f0486124a033c06713b5043e08780a884273d6c13a82bf0cb64b8a087d563055e16941698635085d041639a940708d503a672f8ed1057e3d6c7c8827501d2041405485f30cb6183400a8feb0ece1fe440c82e701e2000c71441059da23e4401d8e5f1f9e02a47ad8275057e0412074ced11eb63e4413a803b1cbe0afc7e780a901d2041606b82350fea1fe4400881926723c341448e2901e20b8a074ca5f1eb63b447c882751cbe02b40018e2901e22aaa06bc5a10b4611f2056d501004e0354a8080270542))))) (q (q (q (ReplayFast.packedGroup 6 0x52e00b814a83731ab41c740f58d82297c0d581b901e906fe099801f0546041a0dcc1330b4a558c21784c500060b4c14383ed052a041a07ac003056e0a54a9a86c10266297c0d580f5050e041a07ac2b7053a54d400b80f5044256da0dbc16505b62ce20d5c63514be143a084c00f0c6a111483f904d17b1032e1689045124e1df42b6409f83560992049c39b01961fb2021c019104a00942b64011802215bc03081090de21be40dc8257008616f400881bf036e027c417809311e615b212bc01104420d720dcc1090bc61be437880110ade018420f860907c219e427f86b8821300442b78061002a139427481b90212010c6f481cb236904263d185bd0d2600440dc907f0212095c12c945d14e106e62de830520ca56dc9f989a30372088202ec25f002a0a1c15b8a0f00b910ce1668812817b10cc23b4027804e02f2010c02111050f2601383c88a7f009c582453d804221520ccc0270331116e013845a88db009c23644d3804e134a205c027081504be013812e8207009c081412b804e04aa128c02104a106a601081a884b7009c12d4533804e21720a3c021028d013e013804e8a53009c56d415f8042057a042c0270109149e01389cc8a33009c4ed4107804e041a136c02104d9145e0108a1e8a0f00845e54195804e0652282c0210a8513f6013864a8653009c19444fb804e2daa25ac02109690b0601382c089ef009c38a44f38042162a238c02708e113b601385548787009c1e144e7804e16c2220c0270881133e010896e8993009c4f344c5804e1c720c9c02103250bfe01382fe8987009c45944bf804e24aa148c0270521000601080008453009c11444bd804e220225dc02710c512e60138b62896f009c29e44b1804e1d1a257c027129912b60138b928957009c5d940e7804e039a252c02116dd089601382248947009c481449d804e17d20cec0210339125e0108b5c8927008425f447f804e266223ec027164111ee0138a3a81bf008406f4475804e2642235c0270efd11a6013882688bb009c49e4457804228a221fc0270ce110c60138456847b009c11e41f1804e07c20e3c027038d10ae010891e885300844a340b9804202e20ebc02103ad106e013954a882f009c6524411804e332a207c02708b910360108884880700843db43ef804221ca1f6c02110e10f86010886087bf009c33643d1804e125a1e7c02718a50f2e0139294878f009c8f743bf804e4c221d7c0272a8d0e8601088508713009c6634381804e43821bfc02728a50dc6013906086df009c9c34367804e2bca1b0c0210f81087e013821e868b009c5454343804e2a4a19ec02715750cc601388fa80f3009c03c402f804200ba195c02715490c760138a988637009c5554303804e2b62180c02715a90bbe0138aa885db009c54242d580421652163c02715350ae60138ab88543009c5644297804e2af2147c02715850a160138af48507009c544427b804e2a5a139c027161d09ae0138adc84cf009c5864265804e2b92120c027156108fe0138a7e846f009c5684227804e2b02111c0271501086e0138ac68427009c54841f9804e2a0a0fbc0271529076e0138ab6839f009c54e41c1804e2a8a0d3c02714f9068e0138b1282ff009c5694175804e2c520b5c027158905960138a8682c7009c571414d804e2b9a0a4c02715d105160138a8e8043009c010413186fe28ca090c69f044d04767a18eb704f6382208acbe5180a2e1c6078617180d02f6549813b154502d60fe9201051901fe02a8023804648ba026c07f0b7a013203fc149139501d68c9813c80e7106c4838424804f5404011c02708c202f441f800304be01cc00780751e862504879851300fe008c7b18eb71ece394c7b286dd0cba149a03fc73f060a3d9c7b18e751eba1b7403f8eb680e702f441f802708c2000c03980b528c24edc08a80a906160de418385132402171c39f8131091a1e0c4b2411580ea2422089c1231799043e008828c8217550c4be94da80cf019c1b041058e1a1c3a07dd2010b8e1b845a78551095903ae17b825c81b3005418940d5840e113416a407f8b4613da03ac07522fe036400780bd26e60f1c32b84690596048203ac0bd107e035400780bd06ce042c03982ed058e01d4285807f015101d603a80d5017a51841b3810b05da02a407582650812101c14683ef04824b6a075cff1083d01d605e8367021601cc03a93b705da008c23080eb21ba45a4267832a81ab02f41b3810b00ea0bb486e80fb020a118407580d50812133c96d410581f602f433440fb817a0d9c032826501d702f408582ed094503a607581a70855035e69b87b4815b0e2476a40a7a4424cb2046c5d30bae055a043c11d0d6d020e0928b8a80cf244c1a2405d8b7a05942f6404d8dda1aa4507866b0381011e31a942c807747443c04031a17a07da015c08723fe4eba007cf5b0056013460c8e2900760afc01885bb13e20f3c14d80671fc605342cb857b0b4e16947f58fe91da200dc13b833d0fea1fec40088af010617cc36b86c9001e57041e894f91e1a011c02e823f063229cc7be81f90e223f9450a8410801f01347ad802b183200c42dd803b00ce053404185f30b4a3fa42d38feb0af627c414e83cf015a003c9108bc5208e416c05d838116c61cb47f2857114da1dea041cf5b0056013460c8e29006216ec01d8067029a) (ReplayFast.packedGroup 6 0x18d433b80250062004416d815700ba0b7c09e8a5b011218d45d880bf17c601dc60187890b961f3459440bf908e35f407f85bd04a1022602e803100220b6c16f813d0c6a0ad44a180250d260aa2008c03100ba00940088157066202fc85d8a5b074e57344ba808908f6096c09e876f0eda0c7423f82e509b212f43e3820b095502fe18d8011818e00940a680bf00ba059421f801109b63e52008c4170c6a00540088316818f02fc02e802514b617ca05fc05d004a02fc0ab823d14b6053205fc0bf0e4e00c402e80c70662464c18d813d21760e9c4ba83a508f61dbc3b6831d08fe07ac1fa82e5111a12f441987c7065e12ac23582eb24f1031e05f87890062017416e80c72176296c4ba826703821174001841b06860fd413f889106d6164c181814f02fd031e8c98416817f017404480bf082e04640a440bf94b65734218408983b61f7418d40318062017405f8a5b052d00c6001803100c202fa018c08900da02fc0638d3f040200c45cb84f91c2d00c602e80c70402387c0448025017e210c69f8077098628bc018836b1872517411283fd1671031e8c980be8063017406390bb017e18d401840c7817e017452d8470817f022402e83d1217602fc50e828e817f01741e890bb004a07c404480bf05c22d0403480c7045230cc22488eb18aa066c2a040c781120f44063805d000602fc04482e1168201a470f83d1029e25d461e836b129d02fe1e8897501120f4405f80c78fba10c205fc2c70446083c01281f109b2022419d816b0baa1e441e883f50a3e224444684ad0b2620cc3b186bb0572089c0a79065067a0bac0c3836b069502260448bdb06560174012815717ae296c09e845308fe40ec4468833016e1b643ee814f074e25d41d2847d09561dbc5c081eb0e1a061c1b59209069502de81d8891119220a426c87910672054c18f86e70a6a0eb2044c32b00ba42ec05f83d080bb0174044832b070a0f4405b8bdb017f1e8c08440b780ba02241c2839318060f7c4c18981018e02fc01280b702ad02261c280bf018e02241c984c2818f01741c28391170902fe1c2805d06f22fb2044c3850112009402e815705be04f431a898d13122ca4321847112c61104007408980ba0e1418d405d870a009420b83df0c6a0e441bc839300ba02245178b97098630e405f84710063258c0188c40817f26b44d480b789aa266a044c29700bb0e4422d837905b60c040c3839309861c34012814d06d206dc208805b8f120482021c70d073620cc44d82c5236d00c6222800e804b06ac0128a5f07a1009605b800300b6009402e8043276200c2021c6a90d5e0c1c246801b025a21941c3403183560174365805b0d521abc09480d3008600c428180250b0a230c52f832d081e23f400191c1074611a418d8bfd017e13349c1405d8062016c35486af0252140c52f802511fa02dc34d81ab113a031c29d80350f36022416c87870f3e0a54070805d0722064c91440b78062016c05b86ef0dea140c0a186510171031e67b8703134a0a7c1f740b7804a000c0d58a5f081e0cb42688e4c8063016c0128779006221ec05b84f1017102de0d580312442009401a877905ae07d486281ed13420eec3b69091081e0b4c0fd8673027a000c4fe8bf5063613d49bb879324565012018c77900620a6c1bc81971356030c1594031818e016c01280b70d5e1a2486287790e4a00c44ee829f208a037407089a30ef6030c15b40c780b6009438f80b90b8e02a205bc0252af1017623484b917da18b48148b8480b702dc0128701288e01741878317002e048c2b48a511356209414d805b259223543cf821c80bb06ac0128455016e297c20788fd0972511c4aa836906f20e445f68b850992061c0639045052a01748db40c78356038407289790f3e3c0c22c8bfc816f06ac52f840f004a23f425c8701288e255429d803505a60b5c16c813d052a031c0fd80e117da0f141cb870d009a0da41c88b850992079c06b815317ce13745f4404d861e022c18b402583560094026801702460c1405b89ab28620ad205bc025009a0c1418481ab053a0a6c04583550eaa0fda026c02514be06ac02680cb053e0a6c1558317002a283c05c832d0cfa000c20785bb016d032e01280cb0b4e1bcc354830702521e6c15a853914a9032e52f8025000644d40d589f100f61bec0d5832d08e60d4a03dc50b001d01360d58a5f009a0c5c1c984b906d2154c360802505d6103c06585bd285a0adc14a807b01d23254386834910721f945d7818709d6081a074c1ab05c2073c18093b9030e017203dca5f00f62e12065c04d0aa6297c00181ab062e0e4c25c83690d8200941438b8500f60a5415b956305a501ee52f81ab17da061c386840f05d60d2402ec8390fca13ac196404d8d82009452f81ab0b4e005435486ad060e04a415e82b3085e000c0e884690746103a012ca5f035606e40128313061a169c00a86f30d5201341b48379072204a4044879b10f6006c03d81fb01c20a5415582ad0732000c264840f0e0e115c02e897b17da041c5f3831b01d22e12012c1b914be06ac00b80f5004a169c354830b009a05f43cd82810036031414a8003037d00960dc80f5061e0aac89a83910006005c52f81ab0296009400f811f024a1dec065832d2b6e0a8c169813d0efa18f43b887790b6e16b44bb8271135e067408a8443001d)) (q (ReplayFast.packedGroup 6 0x3bfc12f82bf0092504c7c640099c2e3d0c7cc8ec104f2009c7cd865f001e464c09e828d01923e3c00483d9084e57047c640c99f323b0413c80271f36197c8c9813d051a1d4c05482e900fe144cae080b506e239ec24893bb0ff222a440c87f510ce39ec7c9811b1f363b0413c840720e615cc1d9815b082a4cb467282bf17a100262fd8279001241ca013c0070c6a3e647608279001e199409e828d01520ba403f92010a2639ec25084f7040e3394013853102b501d6149877300e9028e2f086c70e05024e26881e48057147c85a888f11821f8444688331132114c3c683971aba4ee40c38b730e1a20ec05187390d06054404987b9019200aa074c39301cb11bc35681d281c33a940f9405d86f2017206ec36b020900ce01983d6817715e405d401d803a0d5204ac01f0129035e31a892480cb019400840d58c6a55d2063c6c90e1102fe0b686cc8083010429340bb8b12145a052c1991659027e23994aa80af015c0ba844519f1015e2288443050900ce1d58007806613a400340338c6a00cc012863900063d6c23a804b8c6a0fe43b94033800e18d402580850c5618e4019828d0a0e0a4c0278f5b00ae104c06a80c72a85015e82388e92b0e10dc42992da806718d4025862b080619fc0d285e10c72021436b8007013e0ac401980570516013c189948729b601ee03d8f6680af18d40258085000e027c1569135056218e4315820100ae0294126877b081214f2052cb4f2949027e0d2862b080615f437c8317061e006402782f705fa1a4414580d301be1e0c02f8b1d087101ee9568eb68097297c00384e1009618d404f924100f5027e04f8007014a1bc437c88d9080618ec31a81a509660ebc24e86350c2a15f4236856301ba12ea04fc007014a1bc437c88d9080606942d282ad013e214c18b857d009e1e0c145409f8df206942d28575028d012e05280070de21be446c84030c7612cc0258a5f013e05a424d8cf10176195c02495c1051502ee31a8615075e12742df84bb035e158c236409f814a012c52f87790c7a001c22386f10df2236420181a502d2126c086809f01760abc05f8049138d02fe31a954d0b7e10d405f841d03760c5a05fc21f2ab2080a05dc2b313e2030c062841909da417c1d8409f895e172c31d8007096618d430a8369055a27c41d7849d077e13b412a849505f6328a025ca5f014a001c37886f911b2100c34880f9034a02ec04f80a50776012c31d8007014a18d42e584b3075e559405f854d112221241f88063051502fe31a83af093a146c1e5409f814a18d428580bf24420ebc226809e817f001c37886f911b2100c34880f9034a02ee39f82ad028d0296315828d014a511c2e080b8814b02a414680070a2648042e3805f0a8e570c2068bd301d60a3402f859d13e2022c48a4057814a29b2003c0bb017e035c02b828b00ae001cae084ee800f001c0708057017602fc06b81a50b5a18d4072840b02de411c920841309be059a072c01909de480402f80e481c3015c05d80bf01ae06942d685a50c6a142c277862b07de0384900805f01f60ab418b801901cb124c0928cfa81c3015c05d80bf0516035a02bc0e1017e169431a8161000e039402b800f0a16113c91083ae81cb02fc31a80070b4a05840708f95001e142c1e4922109ae0eba070c6351eb6001c19440d78b4a18d4012842f00063d6c1438474817f02ec05f80251eb618d422a8474817f035ca1f80bb0e0202fc13e40d781760a3438080a92b824b6c07281dc817718e400380d701c20a3411d80bb0c6a18546868f950a22242ca9083c70f260634408805306e2008c254824b01d22d3c1568957061a0134355937481d349043a440e1800e547400384af07c616f42e580bb0c6a18547ca80570a22242ca908875284a12a431f922112b5035e05d86350be6000c06b8007066e0d947a683e91c09035e31a80bb000e0b041b240d38cae53d205dc63901a602ec05440d38176070c146943f049e2824253862b0aa102fe146824f14121a2c20640bb8c6a16941f186930b7a286c0fd800f011341bc28540578b4a172c04486350c2a02fc02b81f7034617cc0d08007092a0f1c32082f10435015e2d2863500ae10bc0018007050e0c6a02bc0bb01a603840d285ad0bc2172c52f80e90516097402b843d01ad03a605d80d301c206942d685cb09460dc406b843d03ea07b41b080e881c317840d292db05160dc402a8007081a008c10a842b11c209aa069c1a50b5a167407089f100920ab406940e18b96490406bc6350a16022430a8007095e0994294863f06de509205dc0bb0b4a18d401288f7085e1d5404283c503f606a205dc6cb0b4a17849c580bb01f2035c1e940bb834a02ec365938b0c6a038403d80e98b5a10dc209848704d5038601184ee8043195401040bf8dae001c31a85f3034a0f8c2de8693034216941e3828b10a64e2c011875704d502260b18007017e09cc074808901c2058c07a82370526013c07f829307060e1425f837125f503fe139943f046e03d619c821281d3038431a8267017e09cc2e98f9881c302fc31a85a5002a02240c6804f0ea2058a044c0bf0c6a17cc04440dd818a15aa06bd05b0c56521a069c28b0197092402640c7851a151c05440bf94be058a044c43b048101de4a1808a80bb251439082d4806300942f940118062004416f82db027a) (q (ReplayFast.packedGroup 6 0x3443858111028a01b43cf813501ae062487a810e826b009407184d1000604440a2806d026901a608880d1021a05e40d0869f028a04440b780e301a2035c03484c682cb000c71c402b830e1e2c229851f0055051609e831b08a2003a09ac4dd1c1902be0578ffa82330ccc46340dd880a04a2042cc31076e03fa040c16501020eac1094081810a05141a287dd04f604640dc845d01020bb4411814f044607e41cd864114be07dc265813481031f7413d8085028a1c2c0dc81a708ba0e141b580810dd207da042c0dd010a037408c937b08860a0a06ec1bf02ca03741a2419fa386223c46087e1111a20cc28f870d06d64ee412290c305d604cc34d83850621037652f81c104f606e40d391c3112622dc44788c10a96001c0dd8223023207dc1a080dd047e0bb41c282b5033e251415e81d30ba212c411641bb837609ec0e0c7170a561f240b241bb837606fe10983ab02c906ee2a58085037211740d38a9f08b20bb20dcc97502c904e60038b4a826b1af43a5402b805604d42bf402ba16a223c3f08211005604e41224073871a0392000c63b01d245dc0f6855b0a5e06e43cc845f07261aac358875b23ba000403983ff09c906e631d839303dd06d60da83851285032e065800e836b06d464040cb99ea3d8c33280ca836f02a400a8858807b1cb401e86590ae628e20abcf5f0dbe3d9a046c50702ad01d61498067004a01d44fe8007075610fa03ac7730526019c03a8025011a001c1d584510a7e38e20dac76f0741019ea10806711b906be70b83e51f29019e033801500163d6c0d79543034211441a241afa94a06bc02c80151db6002c75b85570ab2047473a8f6712221fd43fd8867115e120c7ae849b03fd019e00580671c1106be7ad942111ba529475b800b002a3824033811d1cea3d9c44b81731eba144c145406780ce39d2044c1731eb5018603080888357018423341a980c208620d1c06108d906860308206827b018409e419d80c214ca070c06101c105e603081788337018427e419980c20ca20cbc0610785065603084628327018425d419180c206d20c6c0610e89062e0308bb882ff0184284417d80c2242a0bac061093905ce030847482df0184260416b80c20cb20b1c0612a410586030854482bb018414c415b80c2103a0abc0612375054603083ce829701841e5414980c20efa0a3c061075d050e03094cc82630184a8a412d80c20e02094c0610a1504860308366823f01842f7411b80c21ea208cc061068504560308c4a822701845a0411180c20992087c061175d04360308cd882130184666410780c231b2082c06102d5040e0308c3c81ff018463340fb80c22e6a07ac061186503ce03089b681cf01844d940e380c22d5a06bc061198903460308cda819f0184637405780c2015a065c65d1ec9027603085f2810f0344017408580c20f22038c0610109019e0b68f4280170054038806700163ada033c071002e00c40338425083e148c15b809d05160af415b8385265a0b340714067802a01c4018825f00ce0aac0658087002e108414581130e7d021e13783d5001e021c4fc866303b1032e033838500c201c400a8edb0062097c00b8067060a0aac145873f04de08cc3fc881907aa033c20a81c9038e003c04180e70a66179c06b408384be0afc3af80cb010603ae0308cae8197110c22282e680cf019c0e58017002a37a2033c0eb00ce00c6030803080cf0314030801500e21d74065849d00ce03cc5d8819102be15f420184fc819701c4065828a81e701843ae806709f6122a065c0151286032a075c6e904c5035e06d812504d9021e71783db1fa901c6030801500b201c41ea826f0b460864012825f002e001c1d58b1f046637a411083770ff20ac4007819510320afc0418b0b05cd020e22882e280e3529402cc0610b4a001cab681690432126c330400b9ece002c081800b084a128c5c5400b9eca002c7b0872d1c1200dc2cf81311e3e10941558f4f21661fec457850101063d72005cf651c12035c729912d0ff622bc3fe87c30f7a1fd4088850d0b3e04cc7ad80f321620f9c99890791ec6002ca5280591eba1a0415e8305023a3d0c79e80710d0e021c0b9833911f21a8206bc0371eca167c20a8f5b1eb217ec11c8a7b0fea1fe43d688a910da3d3c155837d1e3d035600a831680df0c6c0378164812316ec349825080c3024400180d50f3a2c0c06a80d70bc602443bc864d03aa018206bc1c501ab03aca53809100c2035c06a824307b903ae048801123261834274809123ce0042071c1cd038e23fa064ce17001200b4013c0c9004e003c071856f09c213a4992818b09460e2428585e70bc213dc02a80bb1716521c26740e381c6003c0038f9b0316081c3318f4281c73e547ce848501c62a34a458f968193001c7cd8ec1002a3d0c2e280031f2a3bfc087800f1146198c79289d927cd009e01385c50006043c00a8f9501923d0a013c0071f363d0c2e2800304c2009c0758663001d03ae72b8ec102ba4ef43fc88a9056e3e6c1ce906d0bee08ac7c740c9800e3e6c0078ce50cc6350c133402d9c2e0024007818b1d823d0c1d5800304be0a2477f802d034a00547cd88a31e4a0324910855f121e274c7c740c9802a3e544ec84d2805b3e7400183ab1e86062c01383cb005a2c7c02084bb08020efa016c45f0a65009e760802d0512) (ReplayFast.packedGroup 6 0x16b401a840701ba2db4043849680cb229400184a30bc21bb400a86f3017218240078035800e04a420f893503ae030c2494025806a000e01283ab00e2000c012806900ca04f41bf817301120044411807300d614640ed8241033e0bba039c031000e38ec09e407192ea0092034c7dd00490196012813d01020194596845301d624bc496806900e62ccc0388b172386067c593882306ea0b240154071804a56ac034c02500ca500c070806912ea2c5a034c025027a01940528823164e2cb4040845301d6067c3ee8b3280cb0eac001815b00cd00be0a188d4805700ac1d5848f005e00ac0008115052e01c40328c4d28ce01a46228737119a1f6c59c820d00d65192034c11500ca3134015829701ae01a40628b39076e30ac9f88391049a0302034c065052e2e5c1048115189a00ac000802f189e2ce41db8c2b28ba419453a80e280cb01940158069188a1b2426e8705003211e2034c29700e22ce4106802b0f3e0454228802f000201a4627407189a22ce2032c115052e1144017802b0002019462694670ba63a440c68e9680cb045414b8451005e00ac0008c4f0f3e2ce410684d100ca1374622806982aa024c3e9887f00d231049bd90f5188e450c5cb4069819a0ef2032ce95005f2ce42478133005604ec0808b9680570214017806506f200aa032c069010900be0428065005e1ba403880c5010a0194393802b005e035c038871918560a5c08a845301422e5c28f91c3111e1f8459c821f02a6123c793852d030202da038c00705790196042806500d2313a032c6e9010a019403840859892033c1ba86e900e22cfc147814f010901c66348071011d028e3cf80a3085a01740f49570816f018c4e74069872602da015c0cf189e038c034802b020a039c07980e48057033c07180f5135226b45cb836b00562ce207ac0cf2962038c163844d08b1033e07180f501f1023e04780ce81f303fc5a280f901f6539a07cc11301020eac84995ab167e081407c8b1881ff000459f807301f503d607a80ff0fba0eac63540ff94be03ee0328071019d03d64ba83ab025603d45cc8a5f005d03d61d58a5f005e31a426d802f0756038c07a8c6906d6061c3c5870d01ae001c1c28033056a030c14a81b5069a30c42a7883681eb041407380f301fe25d4072c1e301f5038e61c80e3187e039404783ab18750396071800100e230ea071ca5f1871030610b85310182063a067c02f18e102de0728071816e01c40328b3909b211bc7ca8b97091e04ec071407180e20004003846f0fba04545cb8b3909525474ad082cb066a223c0508c390fc2061c067851d091d033e793848e816f1f74626408f80ca00bc6274065805e1f745a280d700e200bc3ee80cf08a6152c0039105186e019406b4071805e0a843ee8296805f00bc10d829701021e3403482c701ae03ac2a5800707ea13644488c81070a00cc2a789430ede030c1d082b8805f00bc4ba8c4d016e045405b8b3909b2023c3938070816f25d4017408f805e25d408a80b7112223242e9808e816f1354ad0408f89aa00bc3c687270a9625d40ce80d712ea001c37186b50d7a13cc0a8402f8f1a00bc5ce80fb172e13542e99273016e023c58c40b78d3e123a047c89111921e342a5800701ae1b945ca80658066030c0da402f80ca0454032802f0e4e313426a80718ba6519cad14065805e1c9c032810700e2114c7ad407181ce03cc08986430205019606b854b029e0dcc0038c81056a00cc3b6877113d607a40f6836305f201c421e92db19be0a2a017c02f0422113c06b812d0a3e152c003838b03460de415e815f02a202dc0a4402f889e035c1c283a503d232043b7854b000e250c01980c3074202843b6851f04221e3439381950716224441480651686044c4998b37166a0d8c35e82eb09aa174c017869b062e04cc00593fd11ce1cbc0f081df030606147729409011e0c8a032c0d7070a0e940f68c810ede152c00389430066030c1d080a100ca084426b81090a9e03d4035898528120eec066843d1859042606b838519021dbc2a58007128600cc06183a1186a054c035852d091d041e083821b173a30fc638821101f3114c0cf40eb8422083c04040d78022035a071c00b1cf5025650b82b480830afc973400b8016297c161400b80820094005829280db0aa48e8951f0c421a4a027c73f00be171c07c843304b90106020804f169500be26a8624803b0c141bc82b1018602cc03682f5005e007403783f32a860934008406f8002052c7b38f651ec21cb465f406d85560c1496483b113e63d0c0a5816b00da02541c4406d829605ac04a828b0526049c01740698a9604e2012c06d004a01a40cc8f5a80db01a40cc800302fe02740368e3880d301a4036c14500da01ba034c0d100d1035e001806680d3035c034814d08a205fc04e816481af000c06b81450676385a06bc17f013a01a404084511c710346001802500cd01a60d0806901c6000c08681090a4a04440a2806d000203442688e3f0a42043c67f809d02fe3902034c10d02124dec075800100d2035c26e817e81af0444001810d02124dec0758135028a01b4000806909ba027471c406981c6044406b8069004a0d5a09ac111088a4dec075410d834204440a2806d0002034428a800301c6134409a810d02de02740bf87890d3e39140bd813b0a62043a09ac0e30002)))) (q (q (ReplayFast.packedGroup 6 0x34c7098e2d1c6a1a0c36f92ad037a0494249404380220004704403d802600a60148037801a002c06c4011806e004400980398096001c1dc8001051616f42064037801a004400981a500160c4a014c00109dd0046008802900020034187828b002616f40d582b5110e285c25a4011801a0004014801105560a2c39f84ee802300a41c88385002200041458019056e00dc1238249059e0b341af8785043e2f0c00780c7033606ba01bc01100520adc14a800105160de400692e7084600dc4dc9450806f14341c9837907220e1409981750326068c14888f88053002c008c001001a0c4c145801100520004057803b036500a6006831300020a2c0088039007a168401b825f002606ac01d86d700520f0201ed0a9279100ee006920120ca000433381aa8073203c008c001001a1204189400d801a004401c825f00021dcc00f8031050e16f40238943056a00ec507915080770004026805f28a100e6001805700220034000828b049600e434685a7034a33f416a403980ae003418b8123001a007c00880010516092400c807706be0084025401f80160352009c0010525004600880130002000c3b9871b008e2d2a009c0110026002c00082931696001c67f804a80270004149800d062e06942d3828b0b7a00441a88013007a026c15a4013864e0c941d084a501620a92008c00d0002004c008803900060c5c143800b27d65142009c00100860a4c14585bd0d1a169c16a81a5001a00ec12e82a70026007c5d8822e80770004021830905161a3401d4043801a0c5c0008293051616f4021822104b9016604d805d0751010e006831700020a2c14982f7147a09340218077009700040d4404380160004149800d01da16b4201927d000e025c045403d84ba017400f957c8077093c179800d00021034536803d016654ac15d400d860a0c1c00640398002000c3b9871b0b4e047a013c0271c2e38b40b88de48063000401c400d800200c40018393070a0e441bc800d124600ec05082eb0002003c03380430096480c0ba819303464ee441c87e50a42064c2648b7280974b245a789e0808700040338385001a02cc536803d169e052c9208196807b0c9c1d0403b80020a2c001403984ee09d470b400d80720034000803a801b003401c80070002000c149828b035216f41dc840c807300040188edb0002003405e8369046a1fec41880431db6000405e82350ffa1f4401c802701024e0c07880f715ee03bc7338e4b1a8e395c244803d017e04fc0a08117093100e676d8001017a00e411a40438002000c14584651e8639d40ab8f671ebe225c19f8b3d1eba0c641da403b84be1dcc2d2804a801b0004018800d000202f411887fd0f86010c01d405780020a4c0014043800201d4007805904a60f6c741808102da3e3201fc00100cd00ee00080bd1bba38240078cb3055a3802006c001001a00c612f877300620472006c03f1db6275c01d87f910320004007841f00ce094c1ed803105160034331834f056e0104173400d9db63e6c7478fd902da00342898774807f000414980cb027900ee00080bd007300047048e331bba1fe440c87fd0f86003c20f90ad1966094c70082e7069e0102013d0a927a1000601380010046002c1cf8220804f0004011800716960882004d2fb287e55f2002c039062500060138001000a229401d8009062e0c343468a0d09620af2004c00f06f2229400280270076018c00184610962002431582ad0c7202a49008853169d00261d582b7083e4b9ca1f819b001100ee07e8003016a02a201cd4470f3e05dc46a4027800a12c40134035828e04b40ba81930346135428f820a805f0adc46f85ab0626200c3488865064e00ea013c0072a6a0b2c0038425083e003c06e8536800b22940018027062e00bc14484a30316001430a800700020decaa882b1055a0eac2a98815062a01f416983190fea20042ee812d029205d40c981a30f12163c0a54005801e229400180271db608cc3fa8801005e062c349837109460c5c1b482890ea2154c40a83150726132418c93f103fa00d40948057024200143c480a1007e01a41d0802b0d6a17740a481930346010c0c3870d0fbe016c0d8850d00dd00d69108b6d025d009e01a85a7005e22940018289001e009c9f881fd00720bfc05d8a1b03f6018201cc039001d009e0078035004e00bc452800302fa00e609481a50946138c09885bb092e0e1430c4035805e00040c6402f914a000c2f080350f3e00bc37680150172069400785f70c1204dc9e6826906da27da017c8a5000600d437d80b506261e7c2f3800f005e141450880bb032d00be4528003062600d437d847307562c7c264800f016a0bac18b879f00020dc425185e10dae0a24378802f055a0de420682b10cfe1a54348803900fa1fe440c806500d648840a484ed032605d464d81a280d710a416881f50d86104c0414065821601ea017c0350f3e229400183710946179c2f0828900ca00bc43d800500d300fc49185ae805f0c5c1bc8313032200fc0b0802f1029019645280031db608cc3fd88af062600d437d8473016a0eac1b884a30dae0a2491080bb080619fc17b82fb07522db415b80db082a0ec427686a31ecd00d6452800306e2128c144800700ca0c5c00781292442297c5a58379043e00d403682b7007e0e2406f805526c221a201ac129000e) (ReplayFast.packedGroup 5 0x54010809b00360034145801909dd00560028009003e179c2f0801b07720b540148015003e17842f383b905aa00a41b880a3004a0e2402b40298f3e1b2c3ac809524f9006e0cc800e802b0a2c24f84ee801300140048015001a0a2c04b803b003305640b4400d8f3e00142f385e100920a2402d8065080602e4282803f0df612cc005800d034209ac63b8cb528ee329a00ac391043e0054145809700322d3c01d401985160e4415580310036006447f401b80520a2c2f0804500e2133a00ac28900ba04a40074009800a002400a828b0036127c01d401b802a006c0b4803a8037123437d40158bce178425183710512006c0128023071200dc0d2840d0df600541dc4037856e4cbc02c8a1706250096251805100aa236c03580158dae002c00a8815001a19fc026893900f5006e1bc85e10d96006c01b830705ee49f4206806d056d00261c8837901d20da410f80250516002405082ab006e2d3c03b94a509de06040238073010a12cc0d64009800e002415b40378166030c2254025800e0de40028289033201f415580098082107a002c005004a0a4c251837100a612c425b802309ce0af435786a9061a0024003895706b61e7c2c6400586d200941bc839105260dc402984b1004601e40028007056e0a54046804f005200c404d808b006e133c0cc842b0e020bac03784b3197206845d38347191d013e0038d0f05260e441bc80e900c21624041827d0e020c1c0274083800e0adc02084b30026108c0238073011e0214286820a800b0a4c01280530046128c07e8005016a0002013c0270126059a001c455000501a604c82f501050096146802480b30afc02c402b80d200aa052c321005501b615f806c806b0afc01a4001800206da04fc2bf0231026e1ca802a813310cc015409787d600aa010c0210055024e00080ac80930124015408f857e068a045c1dd0055022615f8098810f00041fd4085857e064a041c2bf0f8902060008ec080fb00045dd4077857e273a03ac9f1005501ce15f817480e32224015406f800252aa035c00110b1019ea1f802a80cb21ec0154061857e2db202ed2210055016e920802a80af0afc97d404d857e052a025c2bf0291011e15f814680870afc096403fa82a00aa01ec00127dd00ee000826e80730b4c0154037849600aa018c2cd005500a614f802a802f000476c401380023ada008c0011db90036000809f06250006000803f0062000a000c01300020a4c14585bd001a004418782b51432138a008c0010516003400882ab0e7e00a41494013802600dc01c401180020a2c01e805f002600dc98a80111c2e003401d95c124020c4c0219065002e)) (q (ReplayFast.packedGroup 3 0x16f400481c70849003618b839306f2154c002869302ba003c009800d0c2a554415680390086023c03980850f12012c2c7804c801b0adc1b880a713aa04a2004c313000a001c349818b00e2027c1928088800f0a4c003828d000202d400684b10011003600283590b5225c49ba82ad0e7d00260198013000a0af467a848d02c60202003c00700c6024c0098751000a0324043804300ce27ca003c4b1002e0c5c3a88063002600140048007055a00b400886dd00860292004c31707260a340298751000a0dc4004811b0aae1092004c2b7051a004c00283cd0b560c5c1bc8313005e1a44034400581a2297c0048005003e) (q (ReplayFast.packedGroup 2 0xa2a000c005000e00240988091000100263a880070012024c0138013009a0124035400980121d44003892300260034145803b0a2601d4037804c801b0c5c1c983790aa60c4c002815d001e00d4006801c801f128c015400d800a00d40268525015601ba004c751000e001418b8379001a06a4022828b056e) (ReplayFast.packedGroup 1 0x8005013a000a000c001000e002c0354007800e017c000800b004600f2003c00100fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33779 : (runProg 6 (evenMask 217) (s33779,get4 s33779 0) p33779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h32 h34 h36 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7764 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z4532 u32 32),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z5266 u32 32),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),(R (R Z6783 u34 34) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3735,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z987,(R Z4736 u76 76),Z987,Z987⟩,⟨Z2143,(R Z5606 u32 32),Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z7123,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z378,Z3998,Z378,Z378⟩,⟨Z1280,Z4889,Z1280,Z1280⟩,⟨Z2338,(R Z5840 u106 106),Z2338,Z2338⟩,⟨(R Z3121 u92 92),(R (R Z7336 u92 92) u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z618,Z4193,Z618,Z618⟩,⟨(R u86 Z1535 86),Z5058,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2530 113),(R (R (R Z6454 u34 34) u92 92) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7633 u34 34) u92 92) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3555,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z4628,Z811,Z811⟩,⟨(R (R u102 Z1974 102) u104 104),Z5309,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6834,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨(R u86 Z1057 86),Z4764,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2223,Z5694,Z2223,Z2223⟩,⟨(R Z2987 u26 26),(R (R (R Z7178 u34 34) u82 82) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R Z4917 u76 76),Z1366,Z1366⟩,⟨Z2367,Z5859,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4250,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5122,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6547 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),(R Z7655 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z939,(R Z4662 u106 106),Z939,Z939⟩,⟨(R u36 Z2035 36),(R Z5456 u32 32),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2815 63),Z6875,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3847,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1130,Z4807,Z1130,Z1130⟩,⟨Z2249,(R Z5738 u32 32),Z2249,Z2249⟩,⟨(R u63 Z3036 63),(R (R (R (R Z7228 u34 34) u82 82) u92 92) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4092 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4963 u76 76),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5990 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,(R (R Z7501 u88 88) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z709,(R Z4425 u32 32),Z709,Z709⟩,⟨(R u36 Z1772 36),(R Z5177 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2633 113),Z6587,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R (R Z7693 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z139,Z139⟩,⟨Z971,Z4698,Z971,Z971⟩,⟨Z2105,Z5495,Z2105,Z2105⟩,⟨Z2874,(R (R Z6996 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1201,(R Z4854 u32 32),Z1201,Z1201⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5819 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3091,(R (R Z7275 u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R (R Z5036 u76 76) u106 106),Z1495,Z1495⟩,⟨(R Z2502 u104 104),(R (R (R Z6195 u34 34) u82 82) u98 98),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3235 63),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4484,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1828 36),Z5221,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2682,(R Z6734 u88 88),Z2682,Z2682⟩,⟨Z3452,(R (R (R Z7748 u34 34) u98 98) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R (R Z7768 u34 34) u98 98),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),(R Z4540 u32 32),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z5288,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1006,(R Z4743 u76 76),Z1006,Z1006⟩,⟨Z2152,Z5644,Z2152,Z2152⟩,⟨(R u113 Z2943 113),(R (R Z7132 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4006 u32 32),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1324 90),Z4896,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2345,(R Z5846 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3126 63),(R Z7346 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4209 u32 32),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),(R Z5066 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2534 113),(R Z6479 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7641 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4638,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z5431,Z1978,Z1978⟩,⟨(R u86 Z2788 86),(R (R (R Z6841 u34 34) u98 98) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3813,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,Z4772,Z1075,Z1075⟩,⟨Z2236,(R Z5726 u32 32),Z2236,Z2236⟩,⟨(R u90 Z2995 90),(R Z7191 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R (R Z4926 u32 32) u76 76),Z1387,Z1387⟩,⟨Z2378,Z5866,Z2378,Z2378⟩,⟨Z3182,(R Z7430 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z691,(R Z4325 u32 32),Z691,Z691⟩,⟨(R Z1656 u88 88),(R Z5142 u32 32),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3316,(R (R Z7668 u92 92) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z949,(R Z4672 u106 106),Z949,Z949⟩,⟨Z2039,(R Z5460 u32 32),Z2039,Z2039⟩,⟨(R u127 Z2837 127),(R Z6889 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1154,Z4812,Z1154,Z1154⟩,⟨(R u36 Z2253 36),(R Z5742 u32 32),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3050 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4098 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1469,(R (R Z4991 u32 32) u76 76),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6062 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,(R (R Z7507 u88 88) u92 92),Z3215,Z3215⟩⟩,⟨⟨Z714,Z4438,Z714,Z714⟩,⟨Z1808,Z5184,Z1808,Z1808⟩,⟨Z2645,(R Z6652 u104 104),Z2645,Z2645⟩,⟨Z3395,(R Z7714 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3699,Z158,Z158⟩,⟨Z975,Z4706,Z975,Z975⟩,⟨Z2121,Z5504,Z2121,Z2121⟩,⟨Z2881,(R (R Z7000 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4858 u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5824,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3096,(R Z7291 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z573,Z4160,Z573,Z573⟩,⟨Z1500,(R (R Z5041 u76 76) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z6311 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),(R Z7534 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4496,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1838 36),Z5243,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2691,(R Z6748 u82 82),Z2691,Z2691⟩,⟨Z3460,(R (R (R Z7752 u34 34) u98 98) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7824 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4546 u32 32),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R Z5294 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6805 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4747 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2189,(R Z5657 u32 32),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4022 u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4900,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2351,(R Z5850 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R (R Z7357 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4224,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5071,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2538 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7645 u34 34) u92 92) u98 98) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨(R (R Z885 u22 22) u26 26),Z4648,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2015,Z5439,Z2015,Z2015⟩,⟨(R u102 Z2793 102),(R (R Z6845 u34 34) u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3826,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1122 86),Z4780,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2241,(R Z5730 u32 32),Z2241,Z2241⟩,⟨(R u90 Z3009 90),(R (R Z7202 u82 82) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z455,(R Z4062 u76 76),Z455,Z455⟩,⟨(R Z1392 u92 92),(R Z4935 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2389 102),Z5870,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3196,(R (R Z7449 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z695,Z4354,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5146 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6556 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3323,(R Z7680 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨(R u36 Z2049 36),(R Z5481 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2847 127),(R (R Z6947 u88 88) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),Z4834,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2257 36),(R Z5746 u32 32),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7250 u34 34) u82 82) u98 98) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4112 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1479,(R (R Z5006 u32 32) u76 76),Z1479,Z1479⟩,⟨Z2477,Z6127,Z2477,Z2477⟩,⟨Z3221,(R (R Z7515 u88 88) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z718,Z4448,Z718,Z718⟩,⟨(R Z1814 u100 100),Z5189,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2661 36),Z6670,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3418,(R (R Z7735 u34 34) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z162,Z3706,Z162,Z162⟩,⟨Z979,Z4714,Z979,Z979⟩,⟨(R Z2131 u106 106),Z5508,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2896,(R (R Z7058 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨Z365,Z3951,Z365,Z365⟩,⟨(R Z1260 u26 26),Z4880,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,Z5832,Z2318,Z2318⟩,⟨Z3105,(R (R Z7308 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z581,Z4170,Z581,Z581⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5047 u76 76),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2515 49),(R (R (R Z6363 u34 34) u88 88) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4504,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1843 36),Z5255,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2697 u100 100),(R (R Z6757 u82 82) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3465,(R (R Z7756 u34 34) u98 98),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7832 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R Z4552 u32 32),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1970 102),Z5304,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2774 u38 38),(R (R Z6822 u92 92) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z4751,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2214,(R Z5662 u32 32),Z2214,Z2214⟩,⟨Z2961,Z7163,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4030,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z4906 u76 76),Z1341,Z1341⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R (R Z7361 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4242,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R (R (R Z6542 u34 34) u98 98) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7649 u34 34) u92 92) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4656 u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2025 u104 104),(R Z5443 u32 32),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6866 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u86 Z287 86),Z3830,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4800,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2245,(R (R Z5734 u32 32) u106 106),Z2245,Z2245⟩,⟨(R u63 Z3023 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z470,(R (R Z4077 u32 32) u76 76),Z470,Z470⟩,⟨Z1404,(R (R Z4955 u32 32) u76 76),Z1404,Z1404⟩,⟨Z2401,(R (R Z5915 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3200,(R Z7469 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z703,Z4362,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,(R Z7687 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z966,Z4692,Z966,Z966⟩,⟨Z2084,(R Z5488 u106 106),Z2084,Z2084⟩,⟨Z2855,(R (R Z6975 u92 92) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1181,Z4846,Z1181,Z1181⟩,⟨Z2261,(R Z5750 u32 32),Z2261,Z2261⟩,⟨Z3075,(R (R (R Z7254 u34 34) u82 82) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z531 15),Z4122,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R (R Z5010 u32 32) u76 76),Z1490,Z1490⟩,⟨Z2493,Z6151,Z2493,Z2493⟩,⟨Z3226,(R (R (R Z7523 u34 34) u88 88) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1824 36),Z5214,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2667 36),Z6713,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3436,(R (R Z7739 u34 34) u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3716,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z983,Z4726,Z983,Z983⟩,⟨Z2137,(R Z5602 u32 32),Z2137,Z2137⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7107 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z372,Z3982,Z372,Z372⟩,⟨(R u90 Z1267 90),(R Z4885 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2328,Z5836,Z2328,Z2328⟩,⟨Z3114,(R Z7315 u88 88),Z3114,Z3114⟩⟩,⟨⟨Z588,Z4180,Z588,Z588⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5051 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2526 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7560 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4524 u32 32),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R Z5262 u32 32),Z1886,Z1886⟩,⟨(R u49 Z2705 49),(R Z6767 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R (R Z7760 u34 34) u98 98),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7765 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R Z4534 u32 32),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,(R Z5267 u32 32),Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R Z6793 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨Z988,(R Z4738 u76 76),Z988,Z988⟩,⟨Z2146,(R Z5607 u32 32),Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R (R Z7128 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,Z4000,Z380,Z380⟩,⟨Z1287,Z4890,Z1287,Z1287⟩,⟨Z2342,(R Z5841 u106 106),Z2342,Z2342⟩,⟨(R Z3122 u92 92),(R Z7340 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z619 15),Z4195,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1536,Z5061,Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R (R (R Z6455 u34 34) u92 92) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z7638 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4630,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5310,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2781,Z6835,Z2781,Z2781⟩⟩,⟨⟨Z249,Z3794,Z249,Z249⟩,⟨(R u86 Z1058 86),Z4765,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2224,Z5699,Z2224,Z2224⟩,⟨(R Z2989 u26 26),(R (R Z7181 u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,(R Z4920 u76 76),Z1367,Z1367⟩,⟨(R Z2369 u38 38),Z5863,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3166 127),Z7419,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5127 u32 32),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R Z7656 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z4663 u106 106),Z940,Z940⟩,⟨(R u36 Z2036 36),(R (R Z5457 u32 32) u106 106),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2824 63),Z6876,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3849,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1132,Z4809,Z1132,Z1132⟩,⟨(R u36 Z2250 36),(R Z5739 u32 32),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3037 63),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4093 u76 76) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,(R Z4964 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5991 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,(R (R (R (R Z7502 u34 34) u88 88) u92 92) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z710,(R Z4426 u32 32),Z710,Z710⟩,⟨(R u36 Z1773 36),Z5178,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2634 113),Z6611,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R (R Z7694 u34 34) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z972,Z4699,Z972,Z972⟩,⟨Z2107,Z5497,Z2107,Z2107⟩,⟨Z2875,(R (R Z6997 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4855 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5820 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3092,(R Z7284 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),Z4142,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R (R Z5038 u76 76) u106 106),Z1496,Z1496⟩,⟨Z2503,(R (R Z6254 u34 34) u98 98),Z2503,Z2503⟩,⟨(R u63 Z3237 63),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4486 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1835 36),(R Z5236 u32 32),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2684,Z6737,Z2684,Z2684⟩,⟨Z3455,(R (R (R Z7749 u34 34) u98 98) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z7770,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R Z4542 u32 32),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),Z5289,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4744 u76 76) u106 106),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2155,Z5647,Z2155,Z2155⟩,⟨(R u113 Z2946 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4008 u32 32),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),Z4897,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,(R Z5847 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z7349,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4210 u32 32),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1540 86),Z5068,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2535 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z7642 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4640,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R Z5432 u32 32),Z1990,Z1990⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6842 u34 34) u98 98),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3814,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),(R Z4773 u32 32),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2237,(R Z5727 u32 32),Z2237,Z2237⟩,⟨(R u90 Z2998 90),(R (R (R Z7192 u34 34) u82 82) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1388 u92 92),(R (R Z4930 u76 76) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2382 102),Z5867,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3188,Z7440,Z3188,Z3188⟩⟩,⟨⟨Z692,(R Z4326 u32 32),Z692,Z692⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5143 u32 32),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6553 u34 34) u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3317,(R (R Z7671 u92 92) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z950,Z4678,Z950,Z950⟩,⟨Z2040,(R Z5461 u32 32),Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R (R Z6891 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1155,(R Z4827 u32 32),Z1155,Z1155⟩,⟨Z2254,(R Z5743 u32 32),Z2254,Z2254⟩,⟨(R u127 Z3051 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4100 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1470,(R (R Z4995 u76 76) u106 106),Z1470,Z1470⟩,⟨Z2454,(R (R Z6063 u34 34) u98 98),Z2454,Z2454⟩,⟨Z3216,(R (R Z7508 u88 88) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z715,Z4440,Z715,Z715⟩,⟨Z1809,Z5185,Z1809,Z1809⟩,⟨Z2647,Z6655,Z2647,Z2647⟩,⟨Z3399,(R Z7716 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3701,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z976,Z4708,Z976,Z976⟩,⟨Z2122,Z5505,Z2122,Z2122⟩,⟨Z2883,(R Z7017 u104 104),Z2883,Z2883⟩⟩,⟨⟨Z356,Z3907,Z356,Z356⟩,⟨Z1235,(R Z4876 u106 106),Z1235,Z1235⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨Z3097,(R Z7293 u88 88),Z3097,Z3097⟩⟩,⟨⟨Z577,(R Z4162 u106 106),Z577,Z577⟩,⟨Z1510,(R Z5042 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6331,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z7541 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4498,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 (R Z1840 u34 34) 36),Z5244,(R u36 (R Z1840 u34 34) 36),(R u36 (R Z1840 u34 34) 36)⟩,⟨(R Z2694 u100 100),(R (R Z6750 u82 82) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3462,(R (R (R Z7753 u34 34) u98 98) u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z7825 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4547 u32 32),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1958 102),(R Z5295 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2750,(R (R Z6808 u34 34) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4748 u76 76),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2203,(R Z5659 u32 32),Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z7141,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R Z4024 u106 106),Z406,Z406⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4901,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2352,(R Z5851 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R (R Z7358 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4234,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5072,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2539 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7646 u34 34) u92 92) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4650 u106 106),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2016,Z5440,Z2016,Z2016⟩,⟨(R u86 Z2794 86),(R (R Z6846 u34 34) u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3827,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4781,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2242,(R Z5731 u32 32),Z2242,Z2242⟩,⟨(R Z3012 u106 106),(R (R (R Z7203 u82 82) u88 88) u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z459,(R Z4063 u76 76),Z459,Z459⟩,⟨Z1393,(R Z4936 u76 76),Z1393,Z1393⟩,⟨Z2390,Z5872,Z2390,Z2390⟩,⟨Z3197,(R (R Z7450 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z696,Z4357,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5147 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,(R Z7681 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z961,Z4686,Z961,Z961⟩,⟨Z2050,Z5484,Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R (R (R Z6949 u34 34) u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),Z4835,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2258,(R Z5747 u32 32),Z2258,Z2258⟩,⟨(R u127 Z3062 127),(R (R (R Z7251 u34 34) u82 82) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4114 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R (R Z5007 u32 32) u76 76),Z1480,Z1480⟩,⟨Z2478,(R (R Z6130 u34 34) u98 98),Z2478,Z2478⟩,⟨Z3222,(R Z7517 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z721,Z4456,Z721,Z721⟩,⟨(R Z1815 u100 100),Z5209,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2664 36),Z6675,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3432,(R (R Z7736 u34 34) u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,Z3707,Z173,Z173⟩,⟨Z980,Z4718,Z980,Z980⟩,⟨(R Z2133 u106 106),(R Z5587 u32 32),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2906 u104 104),(R (R Z7083 u88 88) u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z366,Z3955,Z366,Z366⟩,⟨(R u90 Z1262 90),Z4881,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,Z5833,Z2319,Z2319⟩,⟨Z3108,(R Z7309 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z582,Z4172,Z582,Z582⟩,⟨(R u90 Z1527 90),(R Z5048 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2518 49),(R Z6371 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z7552 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4510,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 (R Z1844 u34 34) 36),Z5256,(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,⟨(R Z2698 u100 100),(R Z6759 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3467,(R (R Z7757 u34 34) u98 98),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7844,(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R Z4622 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5305,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6824 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1051 86),Z4753,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2217,Z5683,Z2217,Z2217⟩,⟨Z2965,(R (R Z7174 u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4032,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z4910 u32 32) u76 76),Z1343,Z1343⟩,⟨Z2360,Z5856,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R Z7380 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4244,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5099,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R (R (R Z6543 u34 34) u98 98) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7650 u34 34) u92 92) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z4658 u106 106),Z917,Z917⟩,⟨(R Z2027 u104 104),Z5450,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6867 u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3831,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4801,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2246,(R (R Z5735 u32 32) u106 106),Z2246,Z2246⟩,⟨(R u63 Z3024 63),(R (R Z7210 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z472,(R (R Z4078 u32 32) u76 76),Z472,Z472⟩,⟨Z1414,(R (R Z4959 u76 76) u106 106),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5931,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z7485,Z3201,Z3201⟩⟩,⟨⟨Z704,Z4366,Z704,Z704⟩,⟨Z1765,(R Z5173 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R (R Z7688 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z4694,Z967,Z967⟩,⟨Z2087,(R Z5490 u106 106),Z2087,Z2087⟩,⟨Z2859,(R Z6977 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,(R Z4851 u32 32),Z1188,Z1188⟩,⟨(R u36 Z2262 36),(R Z5751 u32 32),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3085,(R (R (R Z7255 u34 34) u82 82) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),Z4124,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5011 u32 32) u76 76),Z1491,Z1491⟩,⟨Z2496,Z6155,Z2496,Z2496⟩,⟨Z3227,(R (R (R (R Z7524 u34 34) u88 88) u98 98) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z727 15),(R Z4470 u32 32),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1825 36),Z5218,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2669,(R Z6719 u92 92),Z2669,Z2669⟩,⟨Z3437,(R (R Z7740 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3718,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z984,Z4728,Z984,Z984⟩,⟨Z2139,(R Z5603 u32 32),Z2139,Z2139⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7108 u34 34) u92 92) u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z374,Z3983,Z374,Z374⟩,⟨(R u90 Z1268 90),(R Z4886 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2329,Z5837,Z2329,Z2329⟩,⟨Z3118,(R Z7316 u88 88),Z3118,Z3118⟩⟩,⟨⟨Z589,Z4184,Z589,Z589⟩,⟨(R u90 Z1532 90),(R Z5052 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2527 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7568 u34 34) u92 92) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4526 u32 32) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1891,(R Z5263 u32 32),Z1891,Z1891⟩,⟨(R u49 Z2706 49),Z6768,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R Z7761 u34 34) u98 98),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R (R Z7766 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z758,(R Z4536 u32 32),Z758,Z758⟩,⟨(R u102 Z1899 102),Z5286,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z989,(R Z4739 u76 76),Z989,Z989⟩,⟨Z2148,(R Z5635 u106 106),Z2148,Z2148⟩,⟨(R u49 Z2932 49),(R (R (R Z7130 u34 34) u98 98) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,Z4002,Z390,Z390⟩,⟨(R u90 Z1320 90),Z4892,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2343,(R Z5843 u106 106),Z2343,Z2343⟩,⟨(R Z3123 u92 92),Z7344,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z620 15),Z4206,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5062 u32 32),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2532 113),(R Z6471 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z7639 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4634,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5311,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u102 Z2782 102),Z6836,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3810,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),Z4769,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2229,Z5702,Z2229,Z2229⟩,⟨(R Z2990 u26 26),(R Z7185 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z4922 u76 76),Z1381,Z1381⟩,⟨(R u102 Z2376 102),Z5864,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3175,(R (R (R Z7424 u34 34) u92 92) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z688,Z4318,Z688,Z688⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5140 u32 32),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2568 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),(R Z7662 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3651,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z941,(R Z4664 u106 106),Z941,Z941⟩,⟨(R u36 Z2037 36),(R Z5458 u32 32),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2826 63),Z6878,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3854,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1133,Z4810,Z1133,Z1133⟩,⟨(R u36 Z2251 36),(R Z5740 u32 32),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3045 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4095 u76 76) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1452,(R Z4965 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6011,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,(R (R Z7504 u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z711,(R Z4427 u32 32),Z711,Z711⟩,⟨(R u36 Z1774 36),Z5179,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2635 113),Z6619,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R (R Z7695 u34 34) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3694,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z973,Z4700,Z973,Z973⟩,⟨Z2108,Z5499,Z2108,Z2108⟩,⟨Z2878,(R (R Z6998 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4856 u32 32),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5821 u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3093,(R Z7285 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z562 u76 76),(R Z4146 u32 32),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R (R Z5039 u76 76) u106 106),Z1497,Z1497⟩,⟨(R Z2504 u104 104),(R (R Z6255 u34 34) u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3239 63),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4490,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1836 36),Z5239,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2686,(R (R Z6738 u34 34) u98 98),Z2686,Z2686⟩,⟨Z3456,(R (R (R Z7750 u34 34) u98 98) u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R Z7799 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4544 u32 32),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,Z5290,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z6801 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3758,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4745 u76 76),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z2157 u34 34),(R Z5655 u32 32),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2947 113),(R (R Z7134 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4018,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4898,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2348,(R Z5848 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R (R (R Z7355 u34 34) u98 98) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4211 u32 32),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1541 86),Z5069,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2536 113),(R (R Z6495 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7643 u34 34) u92 92) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,Z5435,Z2001,Z2001⟩,⟨(R u102 Z2791 102),(R (R Z6843 u34 34) u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3817,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1111 86),Z4776,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2238,(R Z5728 u32 32),Z2238,Z2238⟩,⟨(R u90 Z3004 90),(R (R Z7195 u82 82) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4053 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1389 u92 92),(R Z4933 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2383 102),Z5868,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,(R (R (R Z7446 u34 34) u98 98) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z693,(R Z4327 u32 32),Z693,Z693⟩,⟨Z1659,(R Z5144 u32 32),Z1659,Z1659⟩,⟨Z2594,(R (R Z6554 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3318,(R Z7674 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z951,Z4680,Z951,Z951⟩,⟨(R u36 Z2047 36),(R Z5462 u32 32),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2841 127),Z6896,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R Z4831 u106 106),Z1167,Z1167⟩,⟨Z2255,(R Z5744 u32 32),Z2255,Z2255⟩,⟨(R u127 Z3056 127),(R Z7244 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,(R Z4106 u76 76),Z512,Z512⟩,⟨Z1471,(R (R Z5004 u32 32) u76 76),Z1471,Z1471⟩,⟨Z2475,Z6083,Z2475,Z2475⟩,⟨Z3217,(R (R Z7509 u88 88) u92 92),Z3217,Z3217⟩⟩,⟨⟨Z716,(R Z4442 u106 106),Z716,Z716⟩,⟨(R Z1812 u100 100),Z5186,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2655 36),Z6659,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3412,(R Z7717 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3703,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z977,Z4710,Z977,Z977⟩,⟨Z2125,Z5506,Z2125,Z2125⟩,⟨Z2884,Z7027,Z2884,Z2884⟩⟩,⟨⟨Z357,(R Z3930 u32 32),Z357,Z357⟩,⟨(R Z1256 u26 26),Z4878,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,Z5830,Z2300,Z2300⟩,⟨Z3099,Z7303,Z3099,Z3099⟩⟩,⟨⟨Z579,(R Z4164 u106 106),Z579,Z579⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5043 u76 76),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2511 49),Z6339,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R (R Z7547 u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z5247 u32 32),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨Z2695,(R (R Z6752 u82 82) u92 92),Z2695,Z2695⟩,⟨Z3463,(R (R Z7754 u34 34) u98 98),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7828 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4548 u32 32),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1959 102),(R Z5297 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2753,(R Z6818 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R Z4749 u76 76),Z1023,Z1023⟩,⟨Z2209,(R Z5660 u32 32),Z2209,Z2209⟩,⟨(R u113 Z2956 113),(R Z7153 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4026,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4902,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨(R u127 Z3152 127),(R (R Z7359 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4238,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1546 86),Z5089,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7647 u34 34) u92 92) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u22 22),(R Z4652 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2022,Z5441,Z2022,Z2022⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6847 u34 34) u98 98),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u86 Z285 86),Z3828,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4782,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2243,(R (R Z5732 u32 32) u106 106),Z2243,Z2243⟩,⟨Z3018,(R (R Z7204 u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z460,(R Z4072 u76 76),Z460,Z460⟩,⟨Z1402,(R Z4953 u76 76),Z1402,Z1402⟩,⟨(R u102 Z2394 102),Z5903,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3198,(R (R Z7452 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z697,Z4358,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5167,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z7683 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z964,Z4688,Z964,Z964⟩,⟨(R Z2054 u38 38),Z5485,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6954 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),(R Z4838 u32 32),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2259 36),(R Z5748 u32 32),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3063 127),(R (R (R Z7252 u34 34) u82 82) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4116 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,(R (R Z5008 u32 32) u76 76),Z1482,Z1482⟩,⟨Z2479,(R (R Z6131 u34 34) u98 98),Z2479,Z2479⟩,⟨Z3224,(R Z7518 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z722,Z4458,Z722,Z722⟩,⟨Z1817,Z5210,Z1817,Z1817⟩,⟨Z2665,Z6679,Z2665,Z2665⟩,⟨Z3433,(R (R Z7737 u34 34) u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z179,Z3713,Z179,Z179⟩,⟨Z981,Z4720,Z981,Z981⟩,⟨(R Z2134 u106 106),(R Z5600 u32 32),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2907 u88 88),(R (R (R Z7085 u34 34) u88 88) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z369,(R Z3976 u76 76),Z369,Z369⟩,⟨(R u90 Z1264 90),Z4882,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,Z5834,Z2326,Z2326⟩,⟨Z3109,(R (R (R Z7310 u34 34) u88 88) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z585,Z4174,Z585,Z585⟩,⟨(R u86 Z1528 86),(R Z5049 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2524 49),(R Z6387 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R Z7557 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5260 u32 32),Z1871,Z1871⟩,⟨(R Z2699 u100 100),(R Z6761 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3488,(R (R Z7758 u34 34) u98 98),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4624 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5307,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6826 u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1052 86),(R Z4757 u32 32),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2218,(R Z5689 u106 106),Z2218,Z2218⟩,⟨Z2971,(R (R Z7176 u82 82) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1344,(R (R Z4914 u76 76) u106 106),Z1344,Z1344⟩,⟨Z2361,Z5857,Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R (R Z7399 u88 88) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4245,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5100,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),(R (R (R Z6544 u34 34) u98 98) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7651 u34 34) u92 92) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R Z4660 u106 106),Z922,Z922⟩,⟨(R Z2028 u104 104),Z5451,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,Z6871,Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3832,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4802 u32 32),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u36 Z2247 36),(R (R Z5736 u32 32) u106 106),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3025 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z477,(R (R Z4079 u32 32) u76 76),Z477,Z477⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z4960 u76 76),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5935,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,(R (R (R Z7491 u34 34) u88 88) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z707,Z4422,Z707,Z707⟩,⟨(R u36 Z1770 36),(R Z5174 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2624 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R (R (R Z7690 u34 34) u98 98) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,Z4696,Z969,Z969⟩,⟨Z2093,(R Z5491 u106 106),Z2093,Z2093⟩,⟨Z2871,(R (R Z6992 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,(R (R Z4852 u32 32) u106 106),Z1189,Z1189⟩,⟨Z2274,(R Z5752 u32 32),Z2274,Z2274⟩,⟨Z3086,(R (R (R Z7256 u34 34) u82 82) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4130,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5031 u76 76),Z1493,Z1493⟩,⟨Z2499,Z6159,Z2499,Z2499⟩,⟨Z3228,(R (R (R Z7525 u34 34) u88 88) u98 98),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z730 15),(R Z4472 u32 32),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1826 36),Z5219,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2678,(R (R Z6721 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3439,(R (R (R Z7741 u34 34) u98 98) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3719,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z985,(R Z4733 u76 76),Z985,Z985⟩,⟨Z2140,(R Z5604 u32 32),Z2140,Z2140⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7111 u92 92) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z375,Z3984,Z375,Z375⟩,⟨(R u90 Z1271 90),(R Z4887 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2330,(R Z5838 u106 106),Z2330,Z2330⟩,⟨(R Z3119 u92 92),(R Z7317 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z590,Z4186,Z590,Z590⟩,⟨(R u90 Z1533 90),(R Z5053 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2528 113),Z6431,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7590 u34 34) u98 98) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4528 u32 32) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),(R Z5264 u32 32),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),Z6776,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R (R Z7762 u34 34) u98 98),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R (R Z7767 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4538 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z5287,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),(R Z6795 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z990,(R (R Z4740 u32 32) u76 76),Z990,Z990⟩,⟨Z2149,Z5643,Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4004,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1321 90),Z4894,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2344,(R Z5844 u106 106),Z2344,Z2344⟩,⟨Z3124,Z7345,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4208,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),Z5065,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2533 113),(R Z6477 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z7640 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5312,Z1977,Z1977⟩,⟨(R u86 Z2783 86),(R (R Z6839 u34 34) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3811,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1063,Z4771,Z1063,Z1063⟩,⟨Z2230,(R (R Z5725 u32 32) u106 106),Z2230,Z2230⟩,⟨Z2992,(R (R Z7188 u82 82) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4046,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z4925 u76 76),Z1382,Z1382⟩,⟨Z2377,Z5865,Z2377,Z2377⟩,⟨Z3177,(R Z7429 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z689,Z4322,Z689,Z689⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5141 u32 32) u106 106),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),(R (R Z6551 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),(R Z7663 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z88,Z88⟩,⟨Z948,(R Z4668 u106 106),Z948,Z948⟩,⟨Z2038,(R Z5459 u32 32),Z2038,Z2038⟩,⟨(R u127 Z2834 127),Z6881,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1153,Z4811,Z1153,Z1153⟩,⟨Z2252,(R Z5741 u32 32),Z2252,Z2252⟩,⟨(R u127 Z3049 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4096 u76 76) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1468,(R (R Z4980 u32 32) u76 76),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6061 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,(R (R (R Z7505 u88 88) u92 92) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z713,(R Z4428 u32 32),Z713,Z713⟩,⟨Z1791,Z5183,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6632 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,(R (R Z7696 u34 34) u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3697,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z974,Z4702,Z974,Z974⟩,⟨Z2109,Z5503,Z2109,Z2109⟩,⟨Z2880,(R (R Z6999 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨(R Z1205 u22 22),(R Z4857 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5823,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3094,(R Z7286 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z569,(R Z4148 u32 32),Z569,Z569⟩,⟨Z1499,(R (R Z5040 u76 76) u106 106),Z1499,Z1499⟩,⟨(R Z2505 u104 104),(R (R Z6310 u34 34) u98 98),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3241 63),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4494,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1837 36),Z5241,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2688,(R Z6741 u104 104),Z2688,Z2688⟩,⟨Z3458,(R (R (R Z7751 u34 34) u98 98) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R Z7823 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z4545 u32 32),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,Z5291,Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R Z6803 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4746 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2159,(R (R Z5656 u32 32) u106 106),Z2159,Z2159⟩,⟨(R u113 Z2952 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4020,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4899,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2349,(R Z5849 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3136 63),(R (R Z7356 u34 34) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4212 u32 32),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,Z5070,Z1542,Z1542⟩,⟨(R u113 Z2537 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7644 u34 34) u92 92) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4646,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R Z5436 u106 106),Z2002,Z2002⟩,⟨(R u86 Z2792 86),(R (R Z6844 u34 34) u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u102 Z277 102),Z3823,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u86 Z1112 86),(R Z4777 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2240,(R Z5729 u32 32),Z2240,Z2240⟩,⟨(R u90 Z3006 90),(R Z7198 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4055 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u92 92),(R Z4934 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2388 102),Z5869,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3195,(R (R Z7448 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4328 u32 32),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5145 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6555 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z7679 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z952,Z4682,Z952,Z952⟩,⟨(R u36 Z2048 36),(R Z5463 u32 32),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2846 127),(R (R (R Z6907 u34 34) u82 82) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,Z4833,Z1168,Z1168⟩,⟨(R u36 Z2256 36),(R Z5745 u32 32),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3057 127),(R (R (R Z7248 u34 34) u82 82) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4108 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,(R (R (R Z5005 u32 32) u76 76) u106 106),Z1478,Z1478⟩,⟨Z2476,Z6091,Z2476,Z2476⟩,⟨Z3220,(R (R (R Z7512 u34 34) u88 88) u98 98),Z3220,Z3220⟩⟩,⟨⟨Z717,(R Z4444 u106 106),Z717,Z717⟩,⟨(R Z1813 u100 100),Z5187,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z6663,Z2658,Z2658⟩,⟨Z3417,(R (R (R Z7734 u34 34) u98 98) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3704,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z978,Z4712,Z978,Z978⟩,⟨(R Z2130 u106 106),Z5507,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2886,(R (R (R Z7043 u34 34) u82 82) u98 98),Z2886,Z2886⟩⟩,⟨⟨Z359,(R Z3931 u32 32),Z359,Z359⟩,⟨(R Z1259 u26 26),Z4879,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,Z5831,Z2312,Z2312⟩,⟨Z3100,(R Z7307 u88 88),Z3100,Z3100⟩⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5045 u76 76),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2514 49),(R (R (R Z6362 u34 34) u88 88) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4502,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 (R Z1842 u34 34) 36),Z5253,(R u36 (R Z1842 u34 34) 36),(R u36 (R Z1842 u34 34) 36)⟩,⟨(R Z2696 u100 100),(R (R (R Z6754 u34 34) u82 82) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3464,(R (R Z7755 u34 34) u98 98),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7829 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z4550 u32 32),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1960 102),Z5303,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2764,(R (R (R Z6819 u34 34) u92 92) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),(R Z4750 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2212,(R Z5661 u32 32),Z2212,Z2212⟩,⟨(R u113 Z2958 113),(R Z7155 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4028,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4904 u76 76),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2355,Z5854,Z2355,Z2355⟩,⟨(R u127 Z3153 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4240,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5091 u32 32),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R (R (R Z6541 u34 34) u98 98) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3292 127),(R (R (R Z7648 u34 34) u92 92) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R Z4654 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2024 u104 104),Z5442,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2797 86),(R Z6864 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u102 Z286 102),Z3829,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4783,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u36 Z2244 36),(R (R Z5733 u32 32) u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3019 63),(R (R (R (R Z7205 u34 34) u82 82) u88 88) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z466,(R Z4076 u76 76),Z466,Z466⟩,⟨Z1403,(R Z4954 u76 76),Z1403,Z1403⟩,⟨(R Z2397 u106 106),(R Z5907 u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3199,Z7463,Z3199,Z3199⟩⟩,⟨⟨Z702,Z4359,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R Z7684 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z965,Z4690,Z965,Z965⟩,⟨Z2083,Z5486,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R (R (R Z6972 u34 34) u92 92) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),Z4845,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2260 36),(R Z5749 u32 32),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3071,(R (R (R Z7253 u34 34) u82 82) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),(R Z4120 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1483,(R (R Z5009 u32 32) u76 76),Z1483,Z1483⟩,⟨Z2492,(R (R Z6132 u34 34) u98 98),Z2492,Z2492⟩,⟨Z3225,(R (R (R Z7522 u34 34) u88 88) u98 98),Z3225,Z3225⟩⟩,⟨⟨Z723,Z4466,Z723,Z723⟩,⟨(R u36 Z1823 36),(R Z5211 u32 32),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2666 36),Z6703,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3434,(R (R Z7738 u34 34) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3715,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z982,Z4724,Z982,Z982⟩,⟨Z2135,(R (R Z5601 u32 32) u106 106),Z2135,Z2135⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7090 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z370,Z3980,Z370,Z370⟩,⟨(R u90 Z1265 90),(R Z4884 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,Z5835,Z2327,Z2327⟩,⟨Z3111,(R (R Z7313 u88 88) u104 104),Z3111,Z3111⟩⟩,⟨⟨Z587,Z4176,Z587,Z587⟩,⟨Z1529,(R Z5050 u76 76),Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R Z6395 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7558 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4522 u32 32),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R (R Z5261 u32 32) u106 106),Z1885,Z1885⟩,⟨Z2700,(R Z6765 u88 88),Z2700,Z2700⟩,⟨Z3489,(R (R Z7759 u34 34) u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),Z4626,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5308,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6829 u34 34) u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨(R u86 Z1053 86),Z4763,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2219,(R Z5690 u106 106),Z2219,Z2219⟩,⟨Z2977,(R Z7177 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z4916 u76 76),Z1364,Z1364⟩,⟨Z2364,Z5858,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4247,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5116 u32 32),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6546 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R (R Z7653 u92 92) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z4661 u106 106),Z938,Z938⟩,⟨Z2029,Z5452,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6874,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3842,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1129,(R Z4806 u106 106),Z1129,Z1129⟩,⟨Z2248,(R (R Z5737 u32 32) u106 106),Z2248,Z2248⟩,⟨(R u63 Z3031 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4080 u32 32) u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1418 u26 26),(R Z4962 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5939,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,(R Z7496 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z708,Z4424,Z708,Z708⟩,⟨(R u36 Z1771 36),(R Z5175 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),Z6583,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R (R Z7692 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,Z4697,Z970,Z970⟩,⟨Z2104,(R Z5492 u106 106),Z2104,Z2104⟩,⟨Z2872,(R (R (R Z6994 u34 34) u98 98) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,(R Z4853 u32 32),Z1192,Z1192⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5818 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3087,(R (R Z7273 u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),Z4138,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5032 u76 76),Z1494,Z1494⟩,⟨(R Z2501 u104 104),(R (R (R Z6194 u34 34) u82 82) u98 98),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3229,(R (R (R Z7526 u34 34) u88 88) u98 98),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z731 15),Z4482,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1827 36),Z5220,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2680,Z6726,Z2680,Z2680⟩,⟨Z3451,(R (R Z7743 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3733,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z986,(R Z4734 u76 76),Z986,Z986⟩,⟨Z2142,(R Z5605 u32 32),Z2142,Z2142⟩,⟨Z2912,(R Z7114 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z377,Z3990,Z377,Z377⟩,⟨Z1277,(R Z4888 u106 106),Z1277,Z1277⟩,⟨Z2331,(R Z5839 u106 106),Z2331,Z2331⟩,⟨(R Z3120 u92 92),(R (R (R Z7333 u34 34) u92 92) u98 98),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z591,Z4188,Z591,Z591⟩,⟨(R u86 Z1534 86),(R Z5054 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2529 113),Z6439,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R (R Z7592 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4530 u32 32),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z5265 u32 32),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6779 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R (R Z7763 u34 34) u98 98),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33779 ok33779)
