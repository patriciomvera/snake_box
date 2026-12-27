import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8707773011286746021908) (lf 57349)) (node (lf 15906218155) (lf 123151745450012) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 1080963973643927606) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 882810542271004722) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171595) (lf 3506545) (lf 9002839868166017318962) (lf 1171595)) (node (lf 100617327796375) (lf 1135012667535654952) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 8265123235300205346880) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440295481) (lf 1062957277017636932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159251) (lf 864786790262095888) (lf 1098999263142838332) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 1080958476085788716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 860261) (lf 1080981565829988436) (lf 860261) (lf 860261)) (node (lf 1139548161054703836) (lf 1062970465587028060) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4362346513) (lf 109962705862684) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 981886985428484154) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960235) (lf 1004413777510744084) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 8560172030501967134728) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3162451) (lf 9003074038853966594068) (lf 1597579)) (node (lf 16174817455) (lf 819750793317302312) (lf 16174817455) (lf 16174817455)) (node (lf 103367511432038939215151174) (lf 1117002671233892410) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 882810542673657912) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 3391869) (lf 101160975827000) (lf 1140973579)) (node (lf 12416639157) (lf 138546787221544) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 136352864600140) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 1044957722384859206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101165808402568) (lf 117659824472080) (lf 1062957271447437380) (lf 101165808402568)) (node (lf 1613893) (lf 9297978763947629002798) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 12818571352) (lf 7047274567) (lf 7047274567)) (node (lf 2056439) (lf 7453151213295266594824) (lf 2056439) (lf 2056439))) (node (node (lf 56628540153895) (lf 13423247388) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495245658989871172) (lf 13423247444) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 68727060930605) (lf 1098983322371915796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 8707908112678497615880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 8707745999584586399782) (lf 1006706695)) (node (lf 102816619602099) (lf 113261777895464) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 927851487286640704) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936101522781798484) (lf 107758515421244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 149535729000456) (lf 123157382692931) (lf 8560199078488010473528) (lf 149535729000456)) (node (lf 94905178124557991190806554) (lf 1080983764853276712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 1080981571735781462) (lf 1827031) (lf 1827031)) (node (lf 8255266907) (lf 1062960569982378058) (lf 8255266907) (lf 8255266907))) (node (node (lf 10478164982626875818004) (lf 963875879145439248) (lf 990902974870650954) (lf 10478164982626875818004)) (node (lf 12027736550504384708614) (lf 1008916279371497518) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 1004413776705437704) (lf 62129454243881) (lf 62129454243881)) (node (lf 8658034753) (lf 9002758780282980319240) (lf 8658034753) (lf 8658034753))) (node (node (lf 31338833174537) (lf 1116994970222805020) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079631) (lf 1117005969366122574) (lf 16175079631) (lf 16175079631)) (node (lf 1080994218402152620) (lf 945860936248999974) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162419) (lf 9002812830075578630164) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 1044928579018129450) (lf 7305658333200028598407)) (node (lf 101167217918100) (lf 109963645501480) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 7896134310629814681664) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 909834889686761540) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509573) (lf 95660598951952) (lf 990899676335603772) (lf 46731190509573)) (node (lf 68723839311917) (lf 1008905284121002028) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 136347495596108) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 1098993765584724050) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 94560953106460) (lf 1098999263142838360) (lf 1319055)) (node (lf 13490512009) (lf 9150666020136072118318) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 1004393986301149204) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075))) (node (node (lf 102815948431499) (lf 131954818023452) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 1135043457619820664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 882810541734133802) (lf 16040714415) (lf 16040714415)) (node (lf 3326269) (lf 1062930883168141332) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 8560235087493820203028) (lf 155655)) (node (lf 61026049810471) (lf 1008926169741606940) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076869) (lf 864793388137316410) (lf 51133264076869) (lf 51133264076869)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3309941) (lf 8707746006181656166450) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 119860189937704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 8855446067257749012544) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528305946681) (lf 1098986069003329604) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 95663149137936) (lf 891820484265033796) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 864790096179101742) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 1117012562409111636) (lf 7852564549) (lf 7852564549)) (node (lf 1056879) (lf 1062977068226936936) (lf 1056879) (lf 1056879))) (node (node (lf 1843361) (lf 864786790262095900) (lf 1843361) (lf 1843361)) (node (lf 120410416439435) (lf 1135009372759359546) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 105013293285396) (lf 16040943819) (lf 16040943819)) (node (lf 3277077) (lf 8117477194329896861704) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73733) (lf 3293523) (lf 828753594928267302) (lf 73733)) (node (lf 16107552940) (lf 95662612267048) (lf 16107552940) (lf 16107552940)) (node (lf 103367511432038389123694614) (lf 963872580610654266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315699) (lf 909828286174543928) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 3359103) (lf 1098979471933276216) (lf 3154239499)) (node (lf 16711622839) (lf 1117005965339246632) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295962) (lf 981897981886939214) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410315284712) (lf 1098987168514957382) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 138550545711120) (lf 8707908145663846449220) (lf 6107144219)) (node (lf 97926681115943859833552900) (lf 8264979110216524578862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1004393985495842824) (lf 16040927463) (lf 16040927463)) (node (lf 2023663) (lf 8707529810309797806088) (lf 2023663) (lf 2023663))) (node (node (lf 10847144912192706764806) (lf 117659824472092) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695823) (lf 138551888347260) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 1004400584578973734) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309861) (lf 7231871355800711905300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 8560199068592405823526) (lf 4764852231)) (node (lf 133603213615283) (lf 131953475846184) (lf 133603213615283) (lf 133603213615283)) (node (lf 12691900407449987498068) (lf 1080973874617516096) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104664576181) (lf 12818513980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570453523) (lf 105558753960000) (lf 990893079266000952) (lf 5570453523)) (node (lf 855786745484361882) (lf 1135030259721961512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 1080987069293920352) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980599003) (lf 1099000918181838922) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020239958036) (lf 1116998268757737488) (lf 8707908148962381332554) (lf 10478164998020239958036)) (node (lf 127008023060679) (lf 1080959575597350958) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 990896930509520904) (lf 66527500738601) (lf 66527500738601)) (node (lf 17249050873) (lf 8560054936911655288840) (lf 17249050873) (lf 17249050873))) (node (node (lf 7046897705) (lf 105558753935388) (lf 7046897705) (lf 7046897705)) (node (lf 16107815112) (lf 123157382692948) (lf 16107815112) (lf 16107815112)) (node (lf 7584211047) (lf 122606687289382) (lf 7584211047) (lf 7584211047)) (node (lf 3326259) (lf 7748461254658811691028) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1188959098322862084) (lf 3211625) (lf 8560172049193664806954) (lf 1188959098322862084)) (node (lf 1499191) (lf 1080966172666970152) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 9150512907644345892928) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130803) (lf 945863680263340100) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678052057092) (lf 105557411561488) (lf 1044943972181000252) (lf 1243039678052057092)) (node (lf 11658900736126696767532) (lf 900822191598682156) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1990885) (lf 1117010363385823308) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658288700) (lf 122610311200856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 102258474024988) (lf 8707908158857985982556) (lf 1269903)) (node (lf 128106595131529) (lf 109963378065462) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1004400583371014164) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3285391) (lf 891787497708158984) (lf 3285391) (lf 3285391))) (node (node (lf 129204361715851) (lf 5637767196) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361344659) (lf 864791189114060854) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926084186217) (lf 1004411579963850794) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440961) (lf 7748515297854340235284) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1044916484390453268) (lf 1138821)) (node (lf 16040452267) (lf 98967589584936) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8265006138411358617658) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 122607492595762) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3424633) (lf 1044932977064869938) (lf 13624500363)) (node (lf 1515577) (lf 138551887888424) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 9298239982621621616704) (lf 53332555767885) (lf 53332555767885)) (node (lf 113643749955258445950943288) (lf 1004418178912763974) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805747849) (lf 1116988373152940048) (lf 8707773037675025088580) (lf 10805747849)) (node (lf 565315) (lf 98967724130350) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1117024657037197396) (lf 16443580645) (lf 16443580645)) (node (lf 974959) (lf 1099005860212703327) (lf 974959) (lf 974959))) (node (node (lf 1466531) (lf 95663149137948) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 105565196550208) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 990873288258060308) (lf 15772246187) (lf 15772246187)) (node (lf 3391773) (lf 8117513223126915891208) (lf 3391773) (lf 3391773)))) (node (node (node (lf 565253) (lf 3490135) (lf 8707691956389057855526) (lf 565253)) (node (lf 1466419) (lf 1080959575597105192) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1135009369000869946) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415253) (lf 101161445818424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222791) (lf 3506559) (lf 882806687940509752) (lf 11745222791)) (node (lf 16711688377) (lf 131948912214056) (lf 16711688377) (lf 16711688377)) (node (lf 16913244378) (lf 1135020369217814606) (lf 16913244378) (lf 16913244378)) (node (lf 1153058410315186360) (lf 111063492919370) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 864793387331960848) (lf 8560199086184591867974) (lf 12550627467)) (node (lf 1026930679425286276) (lf 864786791604420654) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 882810539452432392) (lf 16040911047) (lf 16040911047)) (node (lf 1958079) (lf 747672308961034248) (lf 1958079) (lf 1958079))) (node (node (lf 819750800901554310) (lf 136351522422812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 123157382692940) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016824881924623227781164) (lf 122606687060006) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3244331) (lf 747678907909849108) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 8560280133385698639910) (lf 10134560903)) (node (lf 8929061901273753084066) (lf 864791188308672552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 105558754033728) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664461493) (lf 127550328922172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 2684583952) (lf 8560280143281303289912) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 6862972516317008347180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821469) (lf 1135039060915486832) (lf 17248821469) (lf 17248821469)) (node (lf 16846250203) (lf 1004423677276291154) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 117661166649360) (lf 1062964968028831826) (lf 778273)) (node (lf 7896134315035445444742) (lf 981880382318870574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040680) (lf 1044940126038065160) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249018097) (lf 9002812823478508863496) (lf 17249018097) (lf 17249018097))) (node (node (lf 32438747504683) (lf 1080969471201902620) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 1008923976355545174) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 1062954526560845862) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 9002839851673342902292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490004103) (lf 3244397) (lf 8560199070791429079082) (lf 13490004103)) (node (lf 65424633258023) (lf 105558217064488) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 1008911876090396736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880279) (lf 122608700555332) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147925125) (lf 5637472272) (lf 115454627168316) (lf 12147925125)) (node (lf 516155) (lf 7896071249239915102252) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1135030259721961548) (lf 1990887) (lf 1990887)) (node (lf 139105067245789) (lf 129755190755416) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564823) (lf 113254932480028) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 1008906384169500726) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 122605479100436) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 990866690986704904) (lf 3482023) (lf 3482023))) (node (node (lf 8633913991695749628042) (lf 131948912148508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 9150449851752004452406) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723048) (lf 990896932791222314) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3547567) (lf 8707745989688981749780) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 8707854076080038838292) (lf 1138823)) (node (lf 96218744414351) (lf 1080958476085461032) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 109963645648954) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 1062954527366152242) (lf 7718199347) (lf 7718199347))) (node (node (lf 1409162) (lf 3539321) (lf 9003056040948131495986) (lf 1409162)) (node (lf 66524816023593) (lf 119852807847976) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555702301) (lf 117661166649420) (lf 53332555702301) (lf 53332555702301)) (node (lf 113643749955257345633878072) (lf 1004423676470984774) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 828750302433935496) (lf 105565196386320) (lf 8707809066472044118084) (lf 828750302433935496)) (node (lf 1614019) (lf 1135006073821823022) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9150666047623862812768) (lf 16443547845) (lf 16443547845)) (node (lf 2105591) (lf 6124985639985762959368) (lf 2105591) (lf 2105591))) (node (node (lf 160535408869380) (lf 1135002771930857500) (lf 160535408869380) (lf 160535408869380)) (node (lf 51132458688581) (lf 1080969475765698624) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 1044957719029415956) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359007) (lf 1098953083654438920) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1220741) (lf 3293529) (lf 7305793449980110340134) (lf 1220741)) (node (lf 1378133375436873746) (lf 102266661453864) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1108007568553853078) (lf 1135009369000935482) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582389332) (lf 1044940129259290680) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784712) (lf 95662008287272) (lf 9002893914660080746552) (lf 1224996691971784712)) (node (lf 67624059232299) (lf 1080981565829988392) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 131954818023508) (lf 778327) (lf 778327)) (node (lf 8389615707) (lf 1004423676739420234) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 109964048203792) (lf 8707908146763358076998) (lf 33537051025429)) (node (lf 56630687883271) (lf 9150449847353957941294) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 891787499385962504) (lf 15503777959) (lf 15503777959)) (node (lf 8658067553) (lf 747672310840082440) (lf 8658067553) (lf 8658067553))) (node (node (lf 8486322024707295297670) (lf 109963645501468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 113261777944654) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091565) (lf 891817740720455718) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359023) (lf 765693304540315668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 9002812842170206535722) (lf 13355835527)) (node (lf 101716973740181) (lf 1008906378532012072) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 1080969471202000960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1117027414004498612) (lf 134148203995196) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161240211) (lf 105557411463184) (lf 9003056044246666379320) (lf 14161240211)) (node (lf 33539064438813) (lf 864790096044884012) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 117653516222540) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 1062964973599031378) (lf 2072701) (lf 2072701))) (node (node (lf 778255) (lf 138551887888400) (lf 9003056058540317540434) (lf 778255)) (node (lf 13490512069) (lf 1135002771931168814) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1062972116733624328) (lf 132506789404873) (lf 132506789404873)) (node (lf 17248952513) (lf 7453313342881852227592) (lf 17248952513) (lf 17248952513))) (node (node (lf 10994736881380184383498) (lf 113263120072732) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 63227623530515) (lf 1117015864970772576) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 945837291111677972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885804043) (lf 3408241) (lf 8707908131370195288106) (lf 2885804043)) (node (lf 101717107957911) (lf 981890277923356712) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 8265105220901695832128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 1044942872669356095) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237139) (lf 138546786926608) (lf 127550328864828) (lf 1237139)) (node (lf 1564859) (lf 963880282963492908) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1008919572671791182) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 1044956066809086015) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 136347495235612) (lf 1318945) (lf 1318945)) (node (lf 50032947060747) (lf 109963646500922) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449960491) (lf 891794096455729172) (lf 7449960491) (lf 7449960491)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 59927477723179) (lf 1008919572671741980) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610195) (lf 1117002670965456950) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175177961) (lf 1098983323848310826) (lf 16175177961) (lf 16175177961)) (node (lf 3260741) (lf 7748542319452104507412) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 9002920916466635718676) (lf 90117)) (node (lf 1941677) (lf 131948912214044) (lf 1941677) (lf 1941677)) (node (lf 64327135158341) (lf 1116992771199762486) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952553) (lf 882803389875388466) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269899) (lf 3539313) (lf 1044932977064640562) (lf 1269899)) (node (lf 135801968418983) (lf 13422395432) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 8855419045659984740416) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122649) (lf 1062957271447494724) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14429642899) (lf 109962840096784) (lf 1062977062656868412) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 9298276000423524368428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 1117010363385823316) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609204256988) (lf 1062972122370768988) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6509830161) (lf 94563100622876) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1008908583192756282) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 945860935041040404) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 8707745983091911983112) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 7231889380094826070054) (lf 7158066364012550996100)) (node (lf 16174817453) (lf 837765192095219752) (lf 16174817453) (lf 16174817453)) (node (lf 103366625961301253300994070) (lf 1135017069743407162) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 882806688410271800) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 3416479) (lf 990893079265771576) (lf 1140973575)) (node (lf 136901614297269) (lf 113255335444520) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718491165) (lf 138551887888460) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956283577) (lf 1062958376529264710) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101165808386184) (lf 123157382692880) (lf 1098986069003272260) (lf 101165808386184)) (node (lf 11953940565911115702338) (lf 837765193303277614) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274535) (lf 666607518017028104) (lf 7047274535) (lf 7047274535)) (node (lf 2056431) (lf 7748299118475156291592) (lf 2056431) (lf 2056431))) (node (node (lf 30239724199943) (lf 12080218140) (lf 30239724199943) (lf 30239724199943)) (node (lf 1495254455082893380) (lf 123158725558368) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129722466349) (lf 1099000914557960212) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195173) (lf 9003056017858387312648) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 9002893904764476096550) (lf 1543577607)) (node (lf 100617462112403) (lf 12080283688) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769429) (lf 109964048367680) (lf 66526963769429) (lf 66526963769429)) (node (lf 13724936103172250566740) (lf 122608700391484) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 138550545711171) (lf 945857082723811384) (lf 1204243)) (node (lf 102816351084699) (lf 1117012562409111592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1117010368754810966) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 1062972121162809418) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 981890277923356688) (lf 1044946171204403274) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 1135017068938100782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 945860934235734024) (lf 66527500754985) (lf 66527500754985)) (node (lf 8657969249) (lf 765686707470549000) (lf 8657969249) (lf 8657969249))) (node (node (lf 57728185999399) (lf 109964048203804) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079625) (lf 1135020367875637326) (lf 16175079625) (lf 16175079625)) (node (lf 1135037413930598572) (lf 1004418176765280294) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227955) (lf 828743699323617300) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3309923) (lf 7305793452179133595690) (lf 1122313)) (node (lf 134152768102578) (lf 102259682132008) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439131) (lf 8043708263219759530048) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 12079923216) (lf 1044942872669356092) (lf 1243008891726479364)) (node (lf 68723839311901) (lf 1116991675178090540) (lf 68723839311901) (lf 68723839311901)) (node (lf 13060808272824844976194) (lf 138546787287116) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 68727329235005) (lf 1099000918718709842) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564833) (lf 95660598951964) (lf 1062977062656868440) (lf 1564833)) (node (lf 128106595147913) (lf 9298276001523035996206) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 860280997248581652) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195139) (lf 8707691939896383438856) (lf 3195139) (lf 3195139))) (node (node (lf 129205167038635) (lf 136352864600092) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 837769591349788726) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 882798991828877354) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3350935) (lf 1098959680723976212) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8707809040083765051412) (lf 155659)) (node (lf 11142328850567594852366) (lf 1135026961187029020) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 7600923351756606799930) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986913395) (lf 1004418177570586674) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 3342709) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 123158724870184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 9150593972437638709312) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926621024345) (lf 1099000917779185732) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10134659209) (lf 963865983540641808) (lf 8560181070686570725444) (lf 10134659209)) (node (lf 12953526433) (lf 109963243798574) (lf 12953526433) (lf 12953526433)) (node (lf 958565) (lf 1135026961187029076) (lf 958565) (lf 958565)) (node (lf 1056863) (lf 1062977062656868447) (lf 1056863) (lf 1056863))) (node (node (lf 15101075617) (lf 109962840096796) (lf 15101075617) (lf 15101075617)) (node (lf 129206509461643) (lf 109964049154112) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 81370236518420) (lf 16040943787) (lf 16040943787)) (node (lf 3293461) (lf 8560199052099731406856) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 7231952430489609371686) (lf 4630585349)) (node (lf 131954281660588) (lf 927837185984806952) (lf 131954281660588) (lf 131954281660588)) (node (lf 135804116164807) (lf 1008908577555447866) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1004413779926663224) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3383707) (lf 7305793459875714990136) (lf 5301985295)) (node (lf 12953526453) (lf 1135020364117164072) (lf 12953526453) (lf 12953526453)) (node (lf 15034196186) (lf 1008919579651211342) (lf 15034196186) (lf 15034196186)) (node (lf 9445854497302812360888) (lf 1099000917913403462) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 864791188308672528) (lf 9003056050843736145988) (lf 6107389979)) (node (lf 125907571875973) (lf 9297996778346138517550) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 860280996443275272) (lf 16577798375) (lf 16577798375)) (node (lf 2023647) (lf 9002677715489687502856) (lf 2023647) (lf 2023647))) (node (node (lf 100617059360903) (lf 119858847760412) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 113261777895500) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016382146554406048989228) (lf 860288695038050342) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326245) (lf 7305658332095684329492) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 8560235097389424853030) (lf 4764917767)) (node (lf 133603213631667) (lf 136351522422824) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510676) (lf 1117002671636545600) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 139104933028069) (lf 6376063036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1008911876090257472) (lf 1044936275599753272) (lf 10134659219)) (node (lf 1126004372998078634) (lf 1117024657037197352) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537184) (lf 1117015866312949856) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980598971) (lf 115461539430482) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 1135012667535654928) (lf 9003056054142271029322) (lf 270363)) (node (lf 127008023109831) (lf 1116988373153185838) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 990866691188293640) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050865) (lf 8707628889501600137224) (lf 17249050865) (lf 17249050865))) (node (node (lf 7046766601) (lf 963875879145439260) (lf 7046766601) (lf 7046766601)) (node (lf 16107962574) (lf 131953475846228) (lf 16107962574) (lf 16107962574)) (node (lf 7584211023) (lf 990896932522786854) (lf 7584211023) (lf 7584211023)) (node (lf 3359031) (lf 828743701202665492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292462395396) (lf 3309929) (lf 8707746001783609655338) (lf 1188972292462395396)) (node (lf 31339772796967) (lf 1116994970222805032) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 9298086860234290741312) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 13422100496) (lf 990902974870536252) (lf 10182981046450943836164)) (node (lf 11658900734477227884572) (lf 837764093791649836) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1876163) (lf 1008926169741606988) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672121417788) (lf 127556167467096) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564827) (lf 105557411561500) (lf 9003056064037875679324) (lf 1564827)) (node (lf 15638012041) (lf 100067638345782) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 828743701672427540) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293443) (lf 909801896486076424) (lf 3293443) (lf 3293443))) (node (node (lf 6862972516324592599178) (lf 117653516156956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089990970954113218) (lf 864791189650931766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132323242088) (lf 945860936517435434) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473729) (lf 882786896731209748) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1062930883168370708) (lf 1204357)) (node (lf 11745419407) (lf 837764092583575592) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610133) (lf 8855301948771138011194) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896979) (lf 1004423675128807474) (lf 7986896979) (lf 7986896979))) (node (node (lf 11543855236) (lf 3449251) (lf 1098976173398622258) (lf 11543855236)) (node (lf 35737953558569) (lf 113254932774952) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 9298276011418640646208) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950812216) (lf 108864469663814) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416458901) (lf 1135002771930857488) (lf 945863679793578052) (lf 12416458901)) (node (lf 581699) (lf 1008905284255219758) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1135039055815114836) (lf 15638241477) (lf 15638241477)) (node (lf 909407) (lf 1099005867393450088) (lf 909407) (lf 909407))) (node (node (lf 160531650772996) (lf 1008901980485435420) (lf 160531650772996) (lf 160531650772996)) (node (lf 1053955576127045770) (lf 963875885453852736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 1004423673115541524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473693) (lf 8560235080896750436360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122437) (lf 3178841) (lf 882796790993616934) (lf 1122437)) (node (lf 63225878470707) (lf 1116988373152940072) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 1008908577555513402) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867109) (lf 122607895248952) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706439) (lf 3539327) (lf 8117450199120411656248) (lf 13892706439)) (node (lf 1116998273120780468) (lf 136347495596072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16913268957) (lf 117661166649428) (lf 16913268957) (lf 16913268957)) (node (lf 1153058410180968632) (lf 111057050468426) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111115) (lf 102259682131984) (lf 8560235114981610897478) (lf 14698111115)) (node (lf 1026930679425286276) (lf 7896071250339426730030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 882780300131205128) (lf 16040911015) (lf 16040911015)) (node (lf 9445859000902036996286) (lf 7231871349203642138632) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1035927981531652258) (lf 138550545711132) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198023) (lf 131953475846220) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091627) (lf 882810541465698342) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260715) (lf 8560036929110215540756) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 8707908129171172032550) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 109963377033256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033349713947) (lf 963875879145537600) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135043461982863588) (lf 127558314950716) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 95660598853648) (lf 8707854095871248138296) (lf 12013723795)) (node (lf 35738222026797) (lf 783720898799976492) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304993) (lf 1135043458961997944) (lf 15101304993) (lf 15101304993)) (node (lf 16846250171) (lf 1044950575089516626) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 123158724870160) (lf 1098993765584666706) (lf 221207)) (node (lf 8486430125394151096454) (lf 1008901980485746734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 1044909887320743944) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249018081) (lf 828737102253850632) (lf 17249018081) (lf 17249018081))) (node (node (lf 10994520702001000833034) (lf 1116998268757737500) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 63227757764691) (lf 1080981570393604182) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194347) (lf 1062940778773078054) (lf 16175194347) (lf 16175194347)) (node (lf 3277113) (lf 882786895388966932) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13490004101) (lf 3342701) (lf 1044928579018358826) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 927847081589604392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1080969471202066496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880247) (lf 990899682979577924) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966046916740) (lf 123151745089552) (lf 1044950569250865212) (lf 98966046916740)) (node (lf 516151) (lf 8265006130714777223212) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1135039055815114828) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 129749620613208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826967) (lf 5637472284) (lf 1826967) (lf 1826967)) (node (lf 58829174317131) (lf 1116992775226589238) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255283307) (lf 882810540257738772) (lf 8255283307) (lf 8255283307)) (node (lf 3178761) (lf 1044909887320457224) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 136347495530524) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 9298023804341949300790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200706664) (lf 1004423674591936554) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3178821) (lf 9002893894868871446548) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 9003001981259928535060) (lf 1204359)) (node (lf 8781505959233624260750) (lf 1116987273641295912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 927851486883987514) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1098983324385181746) (lf 16577896691) (lf 16577896691))) (node (node (lf 11543855236) (lf 3187075) (lf 9003074055346641010738) (lf 11543855236)) (node (lf 1405189058262908968) (lf 123151745384488) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057693) (lf 119860189937740) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554793) (lf 1044943972181000255) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970997764232) (lf 13423247376) (lf 9002956971651933814852) (lf 87970997764232)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 105013293342740) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105583) (lf 666607515668217864) (lf 2105583) (lf 2105583))) (node (node (lf 160535408902148) (lf 100067638165532) (lf 160535408902148) (lf 160535408902148)) (node (lf 59928551710789) (lf 1116998272784728128) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 1062954525352886292) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440927) (lf 8560280116893024223240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1613957) (lf 3342681) (lf 7748515307749944885286) (lf 1613957)) (node (lf 1378164162030911539) (lf 105565196386344) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681444) (lf 1062972119954849848) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 149534722342920) (lf 105557613084712) (lf 891813887195267128) (lf 149534722342920)) (node (lf 67623924949035) (lf 1117010363385823272) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 136352864600148) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 1044946177043005514) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477269) (lf 105558217064464) (lf 9003056051943247773766) (lf 33537319477269)) (node (lf 12027736550504854511682) (lf 9298023799943902789678) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 1004411577682149384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067521) (lf 8117315064743311228936) (lf 8658067521) (lf 8658067521))) (node (node (lf 3825541159) (lf 102259682131996) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 981897980544761934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 1004411579695415334) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440943) (lf 8560054943508725055508) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 7231952432688632627242) (lf 11208417415)) (node (lf 134702591025331) (lf 1080963973643681832) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 1116998268757835840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135041812513980596) (lf 891820491177246788) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161436819) (lf 5100503056) (lf 9003074058645175894072) (lf 14161436819)) (node (lf 68723570860077) (lf 109963243782188) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 119852807913548) (lf 942181) (lf 942181)) (node (lf 68727732084845) (lf 1062964968028889170) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 5637767184) (lf 9003074072938827055186) (lf 86441664369572614215221262)) (node (lf 128106595147973) (lf 8855446057362144362542) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1098983321566609416) (lf 136904835915977) (lf 136904835915977)) (node (lf 17248821441) (lf 7748461248061741924360) (lf 17248821441) (lf 17248821441))) (node (node (lf 102816082665643) (lf 13422460956) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026183699) (lf 1135030263480287328) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943791) (lf 860285396771553322) (lf 16040943791) (lf 16040943791)) (node (lf 3178813) (lf 81369766526996) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2885902347) (lf 3441009) (lf 9003056036550084984874) (lf 2885902347)) (node (lf 135802102669491) (lf 1008911876090232872) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 8855401031261475225664) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 1044942878508122180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237127) (lf 98967589584912) (lf 134148203937852) (lf 1237127)) (node (lf 1564855) (lf 1008916279237279788) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 1080977167783460942) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606975724) (lf 1044956066809110620) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214830097) (lf 138546786926620) (lf 2214830097) (lf 2214830097)) (node (lf 58829040082955) (lf 102266661601338) (lf 58829040082955) (lf 58829040082955)) (node (lf 8255266891) (lf 1004411578487455764) (lf 8255266891) (lf 8255266891)) (node (lf 3457291) (lf 7748515291257270468616) (lf 3457291) (lf 3457291))) (node (node (lf 7315365933) (lf 1117005965339246620) (lf 7315365933) (lf 7315365933)) (node (lf 48933972369429) (lf 1135017069474971702) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177961) (lf 860288695843356722) (lf 16175177961) (lf 16175177961)) (node (lf 3293509) (lf 909808494495481876) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 945837291514511380) (lf 155653)) (node (lf 1433647) (lf 136347495596060) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150593966940080570422) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974505) (lf 1004410480989077554) (lf 1974505) (lf 1974505))) (node (node (lf 1400971) (lf 3178869) (lf 1098976173398392882) (lf 1400971)) (node (lf 135801968320663) (lf 13422460968) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 9150566950839874437184) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528306077785) (lf 1062972120760156228) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 95662612267024) (lf 1099005860212703292) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 819754099905314862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1008926169741606996) (lf 7315693637) (lf 7315693637)) (node (lf 1056891) (lf 1098999263142862940) (lf 1056891) (lf 1056891))) (node (node (lf 6510092321) (lf 1116987273641295900) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1080966177230815290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 945837291984273428) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 9002893888271801679880) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3227987) (lf 8560054953404329705510) (lf 1089541)) (node (lf 12886327468) (lf 864786790262095912) (lf 12886327468) (lf 12886327468)) (node (lf 103367511432038939215151126) (lf 927843783054819386) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1004410481391730744) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3506557) (lf 1044936275599523896) (lf 3154255887)) (node (lf 12953526455) (lf 1008919572671741992) (lf 12953526455) (lf 12953526455)) (node (lf 105181121531399715726983244) (lf 113263120121934) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 136905641238713) (lf 1062958370959122502) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 131953475846160) (lf 8560280149878373056580) (lf 1269787)) (node (lf 11953940561512599404548) (lf 7600896323561772761134) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 1004384089891045384) (lf 7986798631) (lf 7986798631)) (node (lf 2056415) (lf 666607517547266056) (lf 2056415) (lf 2056415))) (node (node (lf 56628540203047) (lf 113261777895452) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254456089550922) (lf 131954818580592) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 68726792233005) (lf 860280998456541222) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227941) (lf 9003074032256896827400) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 8707755006783841157158) (lf 2617319431)) (node (lf 133602945179827) (lf 119858847760424) (lf 133602945179827) (lf 133602945179827)) (node (lf 12691900407449987498068) (lf 963880284305670208) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104933028083) (lf 122608834625596) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 1135009369000796218) (lf 8117513249515194957880) (lf 3422724115)) (node (lf 138001260109979) (lf 1080987063388209192) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843297) (lf 1117012567778066522) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 1098989372571549770) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164998020239958042) (lf 1008911876090232848) (lf 1062960569982320714) (lf 10478164998020239958042)) (node (lf 118211393167559) (lf 95663149383726) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 945830694914506760) (lf 66528037642341) (lf 66528037642341)) (node (lf 8657969217) (lf 7231889363602151653384) (lf 8657969217) (lf 8657969217))) (node (node (lf 57727112241161) (lf 105558217064476) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429406408) (lf 117659824472148) (lf 131956429406408) (lf 131956429406408)) (node (lf 1957999) (lf 105014501244966) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 7231952420594004721684) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293831) (lf 3342691) (lf 7453367404769078444074) (lf 22541129293831)) (node (lf 134152566751380) (lf 102260219002920) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139083) (lf 8265069192104676802624) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986896983) (lf 1004413780731969604) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981046450943836164) (lf 100059182333968) (lf 1062957271447273532) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 1135006073687605292) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 981902372551442508) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 120959097602136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826977) (lf 12079923228) (lf 1099005860212703320) (lf 1826977)) (node (lf 15638012101) (lf 837769598329110582) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1004396185324437524) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 9002839845076273135624) (lf 3219847) (lf 3219847))) (node (node (lf 129204227498123) (lf 138551887888412) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020456222074355730) (lf 837769591886659638) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 1004410480452206634) (lf 1974385) (lf 1974385)) (node (lf 3375425) (lf 7305793440084505690132) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244363) (lf 9002956945263654748180) (lf 9518817189505810874372)) (node (lf 11142328850567594819598) (lf 1135030259721961500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076821) (lf 864793388674187322) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255348851) (lf 105015306551346) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476885643) (lf 3252619) (lf 9002902918560800620594) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 131954818023464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 9298167925027583557696) (lf 51133398229021) (lf 51133398229021)) (node (lf 66527500640313) (lf 909835989198389318) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416376981) (lf 1008901980485435408) (lf 909834882774548548) (lf 12416376981)) (node (lf 17248559289) (lf 98967724064814) (lf 17248559289) (lf 17248559289)) (node (lf 827461) (lf 1080987063388209236) (lf 827461) (lf 827461)) (node (lf 1007735) (lf 1062977070374420584) (lf 1007735) (lf 1007735))) (node (node (lf 1368227) (lf 95662612267036) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 105565196484672) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 122605479329812) (lf 16846250187) (lf 16846250187)) (node (lf 3326229) (lf 8707773004689676255240) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3408215) (lf 828753596807315494) (lf 172037)) (node (lf 16107700398) (lf 95663149137960) (lf 16107700398) (lf 16107700398)) (node (lf 118211661586583) (lf 1080966172667117626) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1004418177973239864) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 3408255) (lf 7453367412465659838520) (lf 11745222795)) (node (lf 136902151184565) (lf 117653516222504) (lf 136902151184565) (lf 136902151184565)) (node (lf 138553499295962) (lf 1080977173689270350) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410315284664) (lf 945866978798223434) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 963870381587218448) (lf 9003074065242245660740) (lf 12550627475)) (node (lf 125357748953282) (lf 900825490267832366) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257863) (lf 860285394489851912) (lf 15638257863) (lf 15638257863)) (node (lf 2023615) (lf 6272640657369000624136) (lf 2023615) (lf 2023615))) (node (node (lf 127005875364007) (lf 123157382692892) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322848423038629232654) (lf 12080283724) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110016824881924623630434348) (lf 1004403883113906214) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3162407) (lf 7453232284685629177876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1044926379995103270) (lf 4765048839)) (node (lf 133603213598867) (lf 138550545711144) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297302) (lf 1135017070146060352) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139104933028021) (lf 122610311200828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403094675) (lf 1116998268757762112) (lf 1062950674377670712) (lf 10403094675)) (node (lf 1126004372998078618) (lf 1135039055815114792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 1135030264822464608) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846315739) (lf 115455096979538) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 13422395408) (lf 990907372917162066) (lf 270359)) (node (lf 118211393151111) (lf 1135002771931103278) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 1004423672310235144) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050849) (lf 801715504489578504) (lf 17249050849) (lf 17249050849))) (node (node (lf 57728185999369) (lf 981890277923356700) (lf 57728185999369) (lf 57728185999369)) (node (lf 16107962568) (lf 136351522422868) (lf 16107962568) (lf 16107962568)) (node (lf 7584210991) (lf 1004423674323501094) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 8560117993903508357140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292932182022) (lf 3342697) (lf 8560181056392919564330) (lf 1188972292932182022)) (node (lf 65424767508531) (lf 1135009369000722472) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407855771) (lf 963875879145603136) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130775) (lf 107764958036036) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243039678521843716) (lf 5100601360) (lf 1044946171204288572) (lf 1243039678521843716)) (node (lf 1564735) (lf 900825490133614636) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1135026961187029068) (lf 1876131) (lf 1876131)) (node (lf 114852675792886373586534460) (lf 127550328922200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 13422100508) (lf 9003074085033454960744) (lf 1826971)) (node (lf 1044945627757707400) (lf 100067638411318) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 1004403881905946644) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3318163) (lf 945830694041911304) (lf 3318163) (lf 3318163))) (node (node (lf 8633913991695816810658) (lf 119852807847964) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 981902380672499858) (lf 8265006136212335362102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657386792662171752) (lf 105014769680426) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3506497) (lf 8117450179329202356244) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1098959680724205588) (lf 1335429)) (node (lf 16040452263) (lf 864785690750451752) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045637) (lf 9150449853951027707962) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896947) (lf 1044940128856637490) (lf 7986896947) (lf 7986896947))) (node (node (lf 1130628) (lf 3473785) (lf 8560280139982768406578) (lf 1130628)) (node (lf 66524816023607) (lf 5637767208) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 113263120072780) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643491687329514818043960) (lf 108858027212870) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416360585) (lf 100067638165520) (lf 8117513256112264724548) (lf 12416360585)) (node (lf 614467) (lf 1080962878293278766) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8265123247394833252438) (lf 16443613413) (lf 16443613413)) (node (lf 115457138689183988937637950) (lf 1099008064269221996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 160535408902184) (lf 1080959575597105180) (lf 160535408902184) (lf 160535408902184)) (node (lf 1053962173196812426) (lf 981890283963367488) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1044940126843371540) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 9002956938666584981512) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 891803990382575654) (lf 10000343173)) (node (lf 63225610002451) (lf 1135002771930857512) (lf 63225610002451) (lf 63225610002451)) (node (lf 999917328870719638) (lf 1080966172667183162) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867093) (lf 990896933730746424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 105557613084688) (lf 8560172056890246201400) (lf 13892968591)) (node (lf 1531963) (lf 138546787287080) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 119860189937748) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 122609103208522) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 981886979388424208) (lf 1044943972181147718) (lf 14698373275)) (node (lf 125357547602052) (lf 8265006131814288850990) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 1004410478170505224) (lf 16577781959) (lf 16577781959)) (node (lf 8658067577) (lf 7305658325498614562824) (lf 8658067577) (lf 8658067577))) (node (node (lf 1035923583015338118) (lf 864791188308672540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 136351522422860) (lf 16040714443) (lf 16040714443)) (node (lf 139104127639725) (lf 882796792805621798) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309867) (lf 9002758786880050085908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 9003056034351061729318) (lf 13355786375)) (node (lf 8929061900174174208146) (lf 100060658843688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961290) (lf 981890277923455040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298276040563618513076) (lf 129749620613180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 12079824912) (lf 9003002001051137835064) (lf 14161207443)) (node (lf 35738222026781) (lf 819754099771097132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 113255335444556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846119099) (lf 1044950569250971730) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 131954818023440) (lf 8560280157574954451026) (lf 221199)) (node (lf 8486466154191170060422) (lf 1080959575597416494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028456) (lf 1062954524547579912) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17249018049) (lf 7231952413996934955016) (lf 17249018049) (lf 17249018049))) (node (node (lf 10994736881380318609451) (lf 1135012667535654940) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 63228026200147) (lf 1008926175378800730) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194343) (lf 1062972118746890278) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 891794094777925652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960357789828) (lf 3285391) (lf 8560280135584721895466) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 105558753935400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1116998268757901376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 990899676537126980) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 131948911853584) (lf 1098993765584617532) (lf 1237015)) (node (lf 516143) (lf 9150449846254446313516) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 963883575726997582) (lf 1990851) (lf 1990851)) (node (lf 141304224719069) (lf 129757338239064) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 123151745089564) (lf 1564815) (lf 1564815)) (node (lf 43435877294091) (lf 1135007173736103990) (lf 43435877294091) (lf 43435877294091)) (node (lf 7315742795) (lf 882786897200971796) (lf 7315742795) (lf 7315742795)) (node (lf 3211529) (lf 1062924286098374664) (lf 3211529) (lf 3211529))) (node (node (lf 4094009387) (lf 138546787221532) (lf 4094009387) (lf 4094009387)) (node (lf 51133264076883) (lf 109963377279030) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194345) (lf 1044940128319766570) (lf 16175194345) (lf 16175194345)) (node (lf 3195205) (lf 8560181044298291658772) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 8707908119275567382548) (lf 1204363)) (node (lf 12953444525) (lf 1135001672419213352) (lf 12953444525) (lf 12953444525)) (node (lf 1761367) (lf 1008916280176803898) (lf 1761367) (lf 1761367)) (node (lf 16846332147) (lf 1099000916571226162) (lf 16846332147) (lf 16846332147))) (node (node (lf 1409156) (lf 3219847) (lf 882806686598266936) (lf 1409156)) (node (lf 1405189058732695592) (lf 131948912148520) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725718556749) (lf 123158724870220) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905775554745) (lf 1044943978019749958) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101165808402580) (lf 12080218128) (lf 990899676335767620) (lf 101165808402580)) (node (lf 1663171) (lf 8855256906177794457646) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 105014769737770) (lf 1892455) (lf 1892455)) (node (lf 2105567) (lf 7231790284410349322248) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 102266661453852) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 1135012671294242880) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722662989) (lf 1062930883168428052) (lf 62129722662989) (lf 62129722662989)) (node (lf 3473695) (lf 8707854069482969071624) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 882796792335859750) (lf 13221666949)) (node (lf 1378164161762451474) (lf 13423247400) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 53332287348821) (lf 9298276008120105762874) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936103172250681428) (lf 1098983324787834936) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 149535729000462) (lf 136350381572136) (lf 8560181064089500958776) (lf 149535729000462)) (node (lf 94905178124558541550665754) (lf 1135024762163740712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 138551887888468) (lf 1843423) (lf 1843423)) (node (lf 8255332443) (lf 1044957722653294666) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569877) (lf 927847081589604368) (lf 945866978328461386) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 927851486078681134) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 909832137216704520) (lf 1908841) (lf 1908841)) (node (lf 8658034801) (lf 8560036922513145774088) (lf 8658034801) (lf 8658034801))) (node (node (lf 2751782921) (lf 102260219002908) (lf 2751782921) (lf 2751782921)) (node (lf 15101190345) (lf 1008919578309034062) (lf 15101190345) (lf 15101190345)) (node (lf 1135039063399416036) (lf 909832139229970470) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506479) (lf 8707628896098669903892) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 7453313361573549899818) (lf 13355901063)) (node (lf 134702322573461) (lf 1135007169977434152) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825607806998102042) (lf 1135012667535753280) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1135043461982748852) (lf 891820484734795844) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1220629) (lf 123151744991248) (lf 909834881834975292) (lf 1220629)) (node (lf 68723570860061) (lf 98967589847084) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 123151745450060) (lf 876647) (lf 876647)) (node (lf 68727732019261) (lf 1062972121699680338) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319067) (lf 123151745450000) (lf 1044956066809086040) (lf 1319067)) (node (lf 110514274869385) (lf 9150593962542034059310) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 1098953083654496264) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482761497348356702400) (lf 828737104132898824) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 96218878664843) (lf 119860189937692) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222141603906) (lf 1117024661063794800) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 860288695306485802) (lf 16040911055) (lf 16040911055)) (node (lf 3244349) (lf 990873288056471572) (lf 3244349) (lf 3244349)))) (node (node (node (lf 5033517067) (lf 3457393) (lf 7231952437086679138354) (lf 5033517067)) (node (lf 101717107859607) (lf 1080969471201902632) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 9150548936441364922432) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 1044942872669577284) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 864785690750451728) (lf 1044956066809086012) (lf 1499287)) (node (lf 1564847) (lf 1135017068803883052) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1135020364117213262) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975708) (lf 1044957723861254236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4362346525) (lf 98967589584924) (lf 4362346525) (lf 4362346525)) (node (lf 58829174300683) (lf 102266661666874) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255266859) (lf 909832138022010900) (lf 8255266859) (lf 8255266859)) (node (lf 3375377) (lf 882780299661443080) (lf 3375377) (lf 3375377))) (node (node (lf 1417387) (lf 117653516222492) (lf 1417387) (lf 1417387)) (node (lf 51132995625029) (lf 100061195894838) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 1004403883919212594) (lf 17248952557) (lf 17248952557)) (node (lf 3342661) (lf 8117477200926966628372) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 8117513229723985657876) (lf 90119)) (node (lf 25841409253391) (lf 138546787287068) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 900825491073138746) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105585) (lf 891817741525762098) (lf 2105585) (lf 2105585))) (node (node (lf 1663115) (lf 3277173) (lf 8560172053591711318066) (lf 1663115)) (node (lf 7010591510958326464662) (lf 117661166649384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 9298140903429819285568) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528306077753) (lf 1098986074036666436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 927837185984806928) (lf 7453376426261984362564) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 837768498414829614) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 893029) (lf 1080983764853276756) (lf 893029) (lf 893029)) (node (lf 1056887) (lf 1099000919389798492) (lf 1056887) (lf 1056887))) (node (node (lf 1581217) (lf 98967723819036) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 1116994974249844794) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1004418175557320724) (lf 15906726059) (lf 15906726059)) (node (lf 3178773) (lf 8560181037701221892104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 9002812839971183280166) (lf 1409359877)) (node (lf 131954281660588) (lf 109962840096808) (lf 131954281660588) (lf 131954281660588)) (node (lf 103367511432038939215052822) (lf 102260219150394) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 1004411580903374904) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3539325) (lf 1062950674377441336) (lf 5301739535)) (node (lf 136902151184567) (lf 1080977167783411752) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218715) (lf 963883583377424462) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 1062972120894373958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 136351522422800) (lf 9003002007648207601732) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 837765193840148526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 860278797419986952) (lf 6912794663) (lf 6912794663)) (node (lf 2056383) (lf 8559955857719852957704) (lf 2056383) (lf 2056383))) (node (node (lf 10847144907794660253702) (lf 12080283676) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495254456089550916) (lf 136352865091704) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 110016824881924623630630988) (lf 860285396503117862) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260709) (lf 747678906030800916) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 909818390100131878) (lf 4764803079)) (node (lf 102816485367955) (lf 123157382692904) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977364) (lf 1008916280579457088) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641320629) (lf 111057050353724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 105558217089088) (lf 9002956965054864048184) (lf 5570207763)) (node (lf 138001260044443) (lf 1117015860944044072) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695256) (lf 1135026966287581274) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980599019) (lf 1098989367538212938) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020038606868) (lf 1080969471201902608) (lf 1098989367538155594) (lf 10478164998020038606868)) (node (lf 127007486189767) (lf 1008901980485681198) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227497) (lf 74773166751752) (lf 62129454227497) (lf 62129454227497)) (node (lf 8657838145) (lf 8117333079141820743688) (lf 8657838145) (lf 8657838145))) (node (node (lf 3825541129) (lf 927847081589604380) (lf 3825541129) (lf 3825541129)) (node (lf 15034073288) (lf 119858847760468) (lf 15034073288) (lf 15034073288)) (node (lf 7584211051) (lf 91265841168422) (lf 7584211051) (lf 7584211051)) (node (lf 3309875) (lf 7453313349478921994260) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541129293829) (lf 3178857) (lf 882798991359115306) (lf 22541129293829)) (node (lf 134152768102548) (lf 1008908577555300392) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733373595) (lf 8855365002464456196160) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986667575) (lf 945863686705791044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678521843730) (lf 102258474024976) (lf 1098986069003108412) (lf 1243039678521843730)) (node (lf 11658630518499585654812) (lf 6863008545114027376684) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1925349) (lf 1008923970718318668) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 120952655151192) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 100059182333980) (lf 1099008059235991640) (lf 1269911)) (node (lf 13490495625) (lf 864791196093382710) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465828) (lf 860285395295158292) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3252619) (lf 882780298319200264) (lf 3252619) (lf 3252619))) (node (node (lf 102816082649227) (lf 113254932774940) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 900825490804703286) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946281) (lf 891817740988891178) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 990873288056700948) (lf 1106053)) (node (lf 11745452199) (lf 1135043453861691420) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610181) (lf 7896071256936496496698) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 97862910935090) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3375481) (lf 9002920932959310135346) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 136352864600104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 9150666030031676768320) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943320) (lf 1004413780866187334) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416376969) (lf 1080959575597105168) (lf 8560199085085080240196) (lf 12416376969)) (node (lf 1153027620231119008) (lf 927840490962403374) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906709733) (lf 1135030259721961556) (lf 15906709733) (lf 15906709733)) (node (lf 1007727) (lf 1099005865245966440) (lf 1007727) (lf 1007727))) (node (node (lf 1400995) (lf 927837185984806940) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 927847088434823232) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 990896931314827284) (lf 16846250155) (lf 16846250155)) (node (lf 3375389) (lf 945830694444744712) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 8560118003799113007142) (lf 4630683653)) (node (lf 16107700396) (lf 1008901980485435432) (lf 16107700396) (lf 16107700396)) (node (lf 135804116164759) (lf 1116994970222952506) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306159701) (lf 105015709204536) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706443) (lf 3473791) (lf 7748515317645549535288) (lf 13892706443)) (node (lf 16711622837) (lf 123151745450024) (lf 16711622837) (lf 16711622837)) (node (lf 138553499295962) (lf 1117005970708299854) (lf 138553499295962) (lf 138553499295962)) (node (lf 1121531563521933496) (lf 1004418179181199434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 1116992771199516688) (lf 909835982286176326) (lf 14698111123)) (node (lf 109964384813188) (lf 864786791067549742) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257831) (lf 74771019038728) (lf 15638257831) (lf 15638257831)) (node (lf 1958111) (lf 6789149491433807593480) (lf 1958111) (lf 1958111))) (node (node (lf 127005338427527) (lf 131953475846172) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 119858847760460) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824868412175078228012) (lf 105014501015590) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162411) (lf 7748380189865518874644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1098969576328855590) (lf 9597689991)) (node (lf 6863008549520194945170) (lf 837769590141796392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 927847081589702720) (lf 1794139) (lf 1794139)) (node (lf 136905641205941) (lf 127556167467068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 131948912214083) (lf 1098979471933505592) (lf 12013707411)) (node (lf 1126004372998013082) (lf 1135043453861691432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450662432) (lf 1117024662405972080) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846315707) (lf 122609640079442) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 13422460944) (lf 1044950569250914386) (lf 270351)) (node (lf 8486466157489772093634) (lf 927837186387722286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820840) (lf 1044909887320481800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17249050817) (lf 8117369107938839773192) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400875) (lf 1008911876090232860) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 138550545711188) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 1044940128051331110) (lf 7449960495) (lf 7449960495)) (node (lf 3506487) (lf 8707691946493453205524) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188972292932182020) (lf 3178861) (lf 909820589123387434) (lf 1188972292932182020)) (node (lf 30239992635415) (lf 109964048203816) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 981890277923520576) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130743) (lf 107758515585092) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925139) (lf 113254932480016) (lf 1062960569982206012) (lf 12147925139)) (node (lf 532543) (lf 864785691555921964) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1117015860944044108) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 127558314950744) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237135) (lf 5100601372) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 963870387895713846) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 105013293056020) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326211) (lf 74772696760328) (lf 3326211) (lf 3326211))) (node (node (lf 8633859947400709554314) (lf 123151745384476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771729391762) (lf 8855301946572114755638) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723052) (lf 93464864423978) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3522881) (lf 8560172037099036901396) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 8560280123490093989908) (lf 1597573)) (node (lf 16040452239) (lf 94563100622888) (lf 16040452239) (lf 16040452239)) (node (lf 51132995510293) (lf 9298023806540972556346) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332403) (lf 1044957721042681906) (lf 8255332403) (lf 8255332403))) (node (node (lf 11543855236) (lf 3506553) (lf 8707908135768241799218) (lf 11543855236)) (node (lf 66524279136297) (lf 117653516156968) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057741) (lf 13422461004) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643749955258445145505848) (lf 122608834773062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416458889) (lf 102266661453840) (lf 8560235113882099269700) (lf 12416458889)) (node (lf 680003) (lf 1116991675312308270) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 9298167939321234718810) (lf 15906676933) (lf 15906676933)) (node (lf 2105595) (lf 1099008059235991647) (lf 2105595) (lf 2105595))) (node (node (lf 1315106069726691332) (lf 1116988373152940060) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 8634058124478159274122) (lf 1008911881727639616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 1044916484390510612) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522845) (lf 1044909887320686600) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 1044926379994873894) (lf 13221568645)) (node (lf 63225878437907) (lf 100067638165544) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 1116994970223018042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306045013) (lf 1004423675531460664) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 927837190347636870) (lf 10939367452) (lf 8707746009480191049784) (lf 927837190347636870)) (node (lf 33539064487979) (lf 1008923970718318632) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 123158724870228) (lf 778331) (lf 778331)) (node (lf 8389615731) (lf 990902975072010314) (lf 8389615731) (lf 8389615731))) (node (node (lf 981886983751221386) (lf 1135009369000722448) (lf 8560280150977884684358) (lf 981886983751221386)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 891817738707189768) (lf 16577781927) (lf 16577781927)) (node (lf 8658067569) (lf 7453232278088559411208) (lf 8658067569) (lf 8658067569))) (node (node (lf 1035927981061849222) (lf 100060658843676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197967) (lf 138550545711180) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091621) (lf 1004410480183771174) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326251) (lf 6789167512429386874900) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 9003074048749571244070) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 100061195714600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 1008911876090331200) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1135043461982863540) (lf 134153237332028) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013756563) (lf 102258473926672) (lf 8707908139066776682552) (lf 12013756563)) (node (lf 68723839311931) (lf 837768498280611884) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 1008919572671742028) (lf 843877) (lf 843877)) (node (lf 9298289549712696230074) (lf 1044957723190165586) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 188431) (lf 136352864600080) (lf 9003002015344788996178) (lf 188431)) (node (lf 8486466157489704943750) (lf 1116988373153251374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 1062924286098661384) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952545) (lf 7305739390291907379208) (lf 17248952545) (lf 17248952545))) (node (node (lf 10994736874783114616842) (lf 13422395420) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 50033483997203) (lf 1080987067951743072) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194319) (lf 1098983323579875366) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 909808493555843092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3375473) (lf 8707854088174666743850) (lf 1138699)) (node (lf 101717107957927) (lf 963875879145439272) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1135012667535818816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 1004423676336767044) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 136347495235600) (lf 120952453791804) (lf 5838921751)) (node (lf 1581247) (lf 9298023798844391161900) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 981897974504915022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 134153237332056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627507527822) (lf 131948911853596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979623499) (lf 864793395116638266) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742763) (lf 1004410478975811604) (lf 7315742763) (lf 7315742763)) (node (lf 3293449) (lf 1098953083654209544) (lf 3293449) (lf 3293449))) (node (node (lf 7315234859) (lf 113255335444508) (lf 7315234859) (lf 7315234859)) (node (lf 48933972369477) (lf 1080973873946427446) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974511) (lf 1062942977796333610) (lf 1974511) (lf 1974511)) (node (lf 3227973) (lf 9002902902068126203924) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 9003056024455457079316) (lf 1335435)) (node (lf 16174669997) (lf 98967723819048) (lf 16174669997) (lf 16174669997)) (node (lf 48934106587207) (lf 1080973874214862906) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 105015708975160) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3375485) (lf 909828284765143096) (lf 1171471)) (node (lf 106115288719541) (lf 136347495530536) (lf 106115288719541) (lf 106115288719541)) (node (lf 51132995575837) (lf 131954818023500) (lf 51132995575837) (lf 51132995575837)) (node (lf 136905775456441) (lf 1044943972181205062) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165137297544) (lf 12080283664) (lf 1044942872669519940) (lf 101165137297544)) (node (lf 1728707) (lf 9150404811357684154414) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 107764958093380) (lf 7986815079) (lf 7986815079)) (node (lf 2105535) (lf 7305577260705321746440) (lf 2105535) (lf 2105535))) (node (node (lf 30239724216359) (lf 105565196386332) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 13423247436) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 1062972117538930708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 9003001974662858768392) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3391835) (lf 8560172046994641551398) (lf 1105927)) (node (lf 1378164162030886930) (lf 12080218152) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 66526426882133) (lf 109964048302144) (lf 66526426882133) (lf 66526426882133)) (node (lf 13724918087124272316500) (lf 107764957872188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224996691971784712) (lf 837764093187670060) (lf 909828285704781880) (lf 1224996691971784712)) (node (lf 94905178124558541550600218) (lf 1008926169741606952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1008923977697722454) (lf 1827035) (lf 1827035)) (node (lf 8255332411) (lf 1062960575552520266) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478020867438799962132) (lf 105558753935376) (lf 8560235117180634153034) (lf 10478020867438799962132)) (node (lf 12027736546106338197510) (lf 109962840408110) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 909801897895477256) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034785) (lf 8707610875103090622472) (lf 8658034785) (lf 8658034785))) (node (node (lf 7046766631) (lf 1008908577555300380) (lf 7046766631) (lf 7046766631)) (node (lf 16174932169) (lf 1080977172347093070) (lf 16174932169) (lf 16174932169)) (node (lf 9298240007368016167084) (lf 1004413778718703654) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522863) (lf 9002776801278559600660) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 828755795830571050) (lf 13356032135)) (node (lf 134702591025301) (lf 864793387331960872) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 927847081992372288) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 138546786828304) (lf 107758045659196) (lf 46731190509587)) (node (lf 35738221912093) (lf 98967589912620) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 131948912214092) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 1098993770618060882) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 131948912214032) (lf 1062970465587003480) (lf 1319063)) (node (lf 15638012103) (lf 9298167915131978907694) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 860278798225293332) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162371) (lf 8117396129536604045320) (lf 3162371) (lf 3162371))) (node (node (lf 129204361732267) (lf 123158724870172) (lf 129204361732267) (lf 129204361732267)) (node (lf 102157552558725185994768402) (lf 1135039059573309552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 93464864194602) (lf 16040911023) (lf 16040911023)) (node (lf 3277117) (lf 1044916484390223892) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9814001136677396004875) (lf 3482023) (lf 828760193877082162) (lf 9814001136677396004875)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 9298122889031309770816) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440295513) (lf 1044957722250641476) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1761431) (lf 98967723819024) (lf 1062970465587003452) (lf 1761431)) (node (lf 1581121) (lf 1008900880974118956) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 981902372551442516) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606910172) (lf 1062970471157170268) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6509830173) (lf 837764092583575580) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 963872586918969402) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 909808494965243924) (lf 7181262891) (lf 7181262891)) (node (lf 3408145) (lf 8117450172732132589576) (lf 3408145) (lf 3408145))) (node (node (lf 15906218155) (lf 119852807913500) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045651) (lf 1116992771199696950) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974509) (lf 105015306321970) (lf 1974509) (lf 1974509)) (node (lf 3162439) (lf 8560199058696801173524) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p33468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145c866832f1eba1ffc81680450a46072c01484ed09ce07cc0fb91eb20be483c0f787a1040a470e3b087ad034d1ffe1978f5d00521ffc28b90cd09f2072c8e1819700761e8c3b28775012a47a41ac90bb241b011c03551c389da139c0f981f723d6470c82f47ff865e3d740e5802909f20664906832f1eba42c429e91f90a3600a48ee90bf062a433c27c87a90eda1fec19283270732106c20187ff21923f2c8618039085a04840c484b30b760272906c32f1eba42c48fc802923ba42fc18a90cf09f213ac274920d0f521db43fd83270836100c7e590c3243e0fba906c32f1eba072c01484f903311ffe1978f5d039600a427c92090ec21ffa904c7a103311ffe1978f5d2176011c29e836d23f2146c01491dd217e0c543ff91a1075217fc1e451ff8a46071402281a724221542359c6cb0e651abe35987190d5d477604384eb09ce477418990bb07660e4a8eec087065e3d7427c84eb09ce47748588517219a072c1c992090f421d843ff91fea403484c3d251fd807e01aa8eed1f9219e021c1978f5d23ba1fcc3b087ff09d6139c90051f3883610542018fcb2192430c06891f2a3bb13e427584e7064e105420191dd072947be0e58196a35f46d43f9432fa3de43341978011235d47ce27584e9080647ca8f7c595065e47e429e851b06ce47a2413c4e30f1321bc44d885c865f47e486784f909da13ac273920d0f1242c428b8037219a008c8fe8fcb005a481c197902d0a46483c3d087a70ec21da442e88270f5f0c542ba84e2865f47e4867920d09da13ac3c490b1006e008c90391fd1f9600b428b90cd09f2139c272832f23de06d482f82050aee07dc0cd87a10f4e1d843b487af03ae01f4413c827217d481e30786112186036c83f51ed8dbe1064320432fa3fa3f2c01691f9219e13e40cc87a10ec221743d3876909d61e2485880370a2e43348f6905f0aee481c85f831509c61484197520789f213ac2738827904e0e528f6d20d09da13948f651fda41a13b427591f9219e1e2485880370046030c28b90cd09f2139c067907f0c2247f490387a10ec21f0411f82b52442417c0f89223041e40b2911c4e723f2433c90684ed09d61e2485880370046033c83f80c30c2213e428b90cd23fa481c3d087610f8208fc15a922120be07c410287ad0a46069c026832fa1760d741975221a3f2433c90684ed09d61e2485880370046033c83f8611018613e428b90cd23fa481c3d087610f8208f413480d12186217418b84e50aee138c29181b72059481e9038194a3fb483427684e51c5e38cc0df902d036a084c8fe521d8aea16aa3c4c033243a1e9c3b48789006248348fc90cf09da13ac01180c3243e3f2c20d80e8a43f1ea43b687fb062247e486784f901a2430c2018326a43b00c427c921b833607cc90cc033012d485e0fa819aa42b1fdc909c88d10e1484610285e50451483e27c8517219a06fc904520d801e0252902c6e10c8147e628a90cd240a47e428c90b1006213e4906819aa3e347c43d751fd89da13ac01a91fca41b1454905d207219948260cb920783f642828f7c4ed09ca06fc8f752058a3242c401883110a2a433427c91f5064a145486691eb00ee006428c90b1006213e427684e50fe61fec3b0876d0f5e1ea40cb81bf205a06d41078205234e417a8fac39b23e947e68fc8fcb240700e404a5201872647fe1d483b321761484023833ea3fb008c08880caa3f31ea43b687fb0a3242c4018831109f247e485f839b064947ee0198094a3f3146485884eb09ce47ec8fc8394a3f714648588031062213e419351f9880a105c8ee4827904e106420391dda192117c8614827904e221c8ee86410dbe43228fbc67902120a2a8fac087217d47ce861845f07e1202e40591f191361fca8f7d02d23db083c0da51eb83ee021482f51e98042004419751e78032004403a51e59016226c3d051e38222042c0bb44f58a1200bc20d8328866b13d42748334a3c3142c0cd51df8cf2042421b51dd889e117c86191db862e183c06383e2a3b31e9c8ebc8750f11475634d86a10e65474e3e588ab111d47463648474a39f021404951cb863a472a2d8c52f04fa016c0db45ad8b6213642d651cd822604340bb51cb8b2202441c951c98da60b2a8e3c4dd0aa1471604291c3841e07ba065c0cd019605da8d9d1b30f59470626185e107751c0e18c832e8e031c0438b8702a37f021c04a517b832209748bd4807909a201a8dec20f045146ee38a85f1115246e64558876a36f226c40551b58ec21ffa8d9c89b10cd46c644d87aea35f080c04e51ad803a03ca8d5c517066946a600191a78aee075a8d2c0ff02ed41962bb857520c9468e3b48826a343148419f519f8aa646763b288688f8b1da43e248018eca2002412c80d111a20928cdc3190665466618c8334a32f203c3da51958e6e17c28c9c51306320d9419851918632146419a518f8c0a15a28c6c0cf01e5203e3b6880e8f87226c3d647b18f8622343d8518b81a203ca8c4c0c1230f21543c0c87f0f01461608181070045460e08281010045460607d80f9004545fe05280be8ee3017c0db430785de0c1a32ec8550ee21e0405e46578cba13a432b517da2fa0fd420490aea2fb42c41fe90c2a2f7033c3108252a2f310541fe90c6a2ef015c02d8176a2eb00ec19a5173807203ca8b8c3f70812401a8b7c1850609) (ReplayFast.packedGroup 6 0xcd2198c3190661472617c91c884370bf410d43bb89860eea0f5c18f03d507be0c781ee83db063c0f652ef863a45d2238c4bf08e10cb618c832c872f0c741cb4391863a0e421c7c31d071d0a2617d8288851b0bec146428f85f60a3a1f5c31f07d50b4617c82d085970be416542c985f20b220dbc18d036d06ce0c681b2837306340dc424f8322093a129c19104a50fb618f83ec836306340d8435586360d5221dc4c1087510e62608438886f130421b428785f60a1a145c2fb0515095e0c8825684a306441284255832209520f8c18f03e10d5e18d835686a70c6c1a9434f86360d3a1a8c31b06a10e4e18e8392872b0c741ca43f1863e0fc2219c4c1086510d6260843489ab12f426a4479897e11e223ac4bf08e911ce25f847288ef12fc23b52dd86364b7296cc2a925b14a4618f9290a3bf13048ef477583221dd28fbc2fb23ed464e01d91928b6306342d852ed807a4642975c0572421413e3b881b70a5e0db20dac53903693ea67d48fb5209e104482152e9805e0c9a32ac4f10ca920c642c88308f9b224c3e652e783b60b22444c63f064e1fec44452e5818a496a971c78b11114b860c481208b6f16cc2db84f6a5bf014c02f836ca5bb017c29c8356a5b702c40568022864f0c4419352d985f619bc07e828aa5af12d43a384ca9f633ec41fc8413081e3fa296ac2d525a13ec67d8840708063faa7d8d0050836444a1f7c31f07dd3ea67d4903d08363ec27d4c413081e3ea2969c2df25a3125495252ad81fe4ab2967c17d05aa4b360938142a597106c2039116a58f1cfc25c92c507a220f441f88ab1146213c41692c724ad4b2609384b9258a0f4441e883f1156228c3c7882d02864b1e0a684248f2f1fc43cb52a5830a4a92962c12b0d860f4422c52c38d960b2a960c443087e31e2267c4b5099d2ade221843f156d0cce01b83328bab14bc2b545d38baa174c27b52bf85f603f414352bd82fe125495dc4b50e7e495c34792b990a622464498890a56f12d40bf849509954ad66398c7b07a2320a959c52f0acd446e7f9912307f6446a958c7190e421be292dc311005e03a492d832687df18ac1f752af8e9616e437d52ad898219d41a48438a557368c77184051d154aa60c4811c87df036c1f752a786da0ecc1ab52a5896a1d1c2658871060d115e09483d108ad4a8e01c92a183fa473a94fc4bd03121d3426a42cd85f20b3294ec15d02ce046294dc18909a91ede3f187b6a53303441f85297a51e4a4a0f3c2570046079c94ac131059d4a4e02981b6a52312fc26083eaa51f14dc2998732a51b076c1654c3787f610147be4a05940a30dc16a8c74a5170c7c06883eea5131b2c1664c2f98b627cc16a8c2e8f131d2c3c4430f8e9e0c3a943c31f07dd4a1629080470aa64a0e035886b0eef21343bb528181fa0a3293fc18d0a5e06ca8dcc2f7030e0c3a3dcd1b90f7149f6052820c859f0be4167527b85f21b2c167527989fe154a888c5770afe444293bc5df0bb613da93ac41f089549ce1b683b906ad49c627f8326a4df1c8438b86b0a4db1cdc374526b81fe10da934c15d02ce046a933c07d03b1499628283288ff721343fd526382ba059c0905261818e00b420391e124bf4764074478b909a1e2a92ec6030bea1cca92dc7fd0f1b1f8c3c64f9f9f223e7c2018f7e8ee314e43b852598a1e14bc04e41af8e4e1c8c0d7821aa4af110c265525585ee1d6c0c5830ea4a71d3c37f52518306493e052865ca49b173417a80a50415492e39d8304a49312d43a184cca48f140c01484eaa48b140c37085aea48746c43d052418f821e1a91fc09d0e921cca91ec31b098613041ab523b8d3e1a9c3995239882603a291bc07d03ad1f0644d87c0a057071c0de902a8247142c283912c823f047c0af812287e7036c1f9427385e609ca3ffc2ef0ffd48d60158324a4670c6c02c80b506ad06d60c6805f042a06d2918c2770ee148be0438390a45b22ac3dc522b896a13340a0922990a21e464518790a44f03fc09052258cc61f72911c743096a172c1d892218be2487e8dc8816813b1b1c36284f681330264008809ca42306340da520f810e0e4a3b8c18d0ee1481e2c68393071e007c36684f6a3ff0bdc18751f98a221a942b351f582aa02f28f9c12908b547ae2e685f0a3d317340cf820ca3bb021c1ca45c18b0a170283fc4b5030a1ffc26688718fda215e42c885690d30bcc14987ff830a0c223eec2f3033e1734106815704e91ebe07e8187054a04823d6c2f90da61e262e98732866300f419847758c56036c129476d89c61e242d747698a0206623b3c527009a0d023b2c7a30ec322743ba432f86d601d20d4c4f90352432c28790cd0a2642c4018832f214213ae0fd819a865f42843d4876d0ff61e9c3b488870f4a1d9c43881a92196144c858831100621444867850f219a13e437081fb065e0ca42d791f30aea42fa197c1a92196144486785132162143c86684f909d6139c1cd91f5073e42fc86491f3072a481422f860f218506a627c853d23f20cbc7ae802903961ffc81681a90a3648243b087ad03321e8c3b28869040647fa0d4c32f1eba1ffc81680450a46072c01491dd217e47e486784f909da13a428b90cd0aea47a40cb87a10f4a42843b087670dc21eb442e87dd10e216a40d381a90f5e179410282690c22481c83f8257045a0ad417f82e8a3d3)) (q (ReplayFast.packedGroup 6 0x4bfc99f5391814a1734963538f824e0b540a2533f85c64cfa9c5d30f01792f6649389b1176a05ec5ec8499271e2f7430385f727222e6c3a392fd05be13345718855043e4e2a9c8c17b05ee08841118b1714962b8c05280bd0efa1e049168855270e13345f08709041622c40e781d1033e2e1c5b986cb24f60b2c0ae816d061e09ec399538f893205ec3a1926725ce214442a80630f221e048fa80bd02aa02949128b1701ba4e3c5cd938320fe0b7c16a8be105222b8c5c381db253a49ea9c7c17b0932499c42a8781017a029458b815710a21e448fa887d10a61f349738743043a292c57185a305ca17bc2f68be1030e1c440e281cd061e09d49c6c2a516e54e2e58b878127114d7616e935ca713029405e538789361ce4266538590aa21f43c0884f245a02942e691eb1162071405f538385c64d929c0c6bb057d4dfe2c381eca34b13048d2537d8e760c1c37588870fcd4dee0c09354a6f3061497e537780761c0a9a9c74526a54dd60aa9354a6e71eac3fe5371a30e133a9b7d22d0ef94db6361837108b54dae0ef8592a6d302ac1d85345a6661fb43ca817d268a2ed29b3d2c501794d960be849b25f94d8e36a8478a6c3199c9afc0f7084d4d76093849b02fe48a29adc79102894d6607e828aa64b172c9925357814a4d56183932d01794bfe9a987e70e1e4bfa9a9d333110617ba9a8c6eb269f1e5c453534d828a1e4e3c980bca69704ac22d534982c205bc08d534780a64842981d30309994d165e68144a68714bc9085341a65a0c1a99fc73b060d4cf62e583aea67714e41aa53398252123c99bc6b908b54cd609a86d508ed17ce39484388bdb17cc38485eca66705f4998c745060d4cbe375870f0bdd4cb63c187eca6571d1c1835229a4520512994c8570f794bf63a392fca64f03f41595325814e0eba991c87d0be14c86043809aa63f051491484cca63b1b2423b4bc1877a2f0405e48838fde220a5e6c49f17994c6e0278074a63304a435c931787a2116298ac5cb0be14c4e266931190ae2202987c8170ef94c362e8820ca61714bc9495309817e4b142f847938f021e4a983d1a30ff14c160b78120a6071bac980c88710a14bfe44386ea9783029c5e052fd860e4bee3f68857099946263db879c80a34624266404f809e01440bb52f98ed61e6a97bc50f0acd47d68fa8144a5eb037408c52e7a312499a964c15b10c14b1e05e85ef258b1e1444152bd8a12222295dc50f25654a9e1a28438a52f1ae444e528d814e02fa940c7390936132a93ec87d0bdd49c606d862b04a94996007801b01e5496637485030dd5079e0c881e6a4af1424904524b89124b22049c03901250c7618e92a6a09f063482752398cc24b1a91bc443257548d617d9280a457063494b522582fe48aa90bc2972449481e22192bca2373ec488d4457896e115a8f9c027247147b639f9256a3c3140c8f651c58a16481283fc2ef20fd46860bd80b8a2ff0be4973516f896e4b12459c02b24e11e26363878891630bd493e48af85fa4a32456c18d24b122ae177924a91530c4493248a3862248d2450c57f246d227625b91f291370c4c8d04893805a4782446c50b242d21a63a3886890ff0c74903485980660cba426c18f23890c26177830884170bd41054385862a0e12421c18122fd133625a84cc86770c4c19d434186260d0213ac2f304e9083617a820c8fe30bbc8b7430585de0c12181c2ef06050c061778300864b0c44192432386220c8a194c31106510f8618b83e0867b0c4c19e433f86260cfa1a1c31306850f7618b83dc87cb0c5c1f243df862e0f7a22dc4b708b50ebe25d83ae88ab12dc22a47ef8fe21fba3e8c7f10fa11efe3f887be8f0b1fc43c2415b90b2056a3cac8590f29205642c8814903b216440e47e390b2210a3c1c8590f0500363f1800c8fc31f8c3f047ab8fc61eaa3bcc7e30ef11f263f187c88ed721343b54839909a20e2414c84d105101fe43f807e90fb21fc43e481b90fe206a417c893105d221e45188a0907f228c41f48139146204a3ebc8a30fad217e455885e8edf22ac3b7483d915620f240bc8ab102d1f5645587d48f9722ac3e5487590ea221a425c875109520de43a88368fbf21d43ef47d390ea1f4a424c88d10912036446880c906b227441a479f91361e7a3afc89b0ebd208644d88208e2b22bc38a486591661c52431c8ad0e292186458871490bf22a438a44e390c2138a42ec85f09c51e7e42e84e28f3b2194271479b90c6138a0adc79f02b51e663ce815a8ef71e6c0ad476f8f32056a03fc77b00fd00363b7800c8ed71dac00647638ec600323afc75f001913ae28184eaa5e700f48cc42c185e20b0215ec2f105790afe17882be88bb12dc22e4459896e1162210c4b90841109625c8424885312e421444238972108a213c4b9084d0eb625d83ac876312ec1d84381862a0e021c1c31507050dfe18a837e87c70c5c1f144cb896a132a263c4b5098d132625a84c8a2e310448b851ab863246aa96bc18525ad4b0e17c92c286670c6419951d1897e4742187c2f7061d4a6e25e929aa52706349495175863245d2935c4c124d54a2617c9288a5330c7c94c52f1855646e2918c5392461499e0c192488fff1d1c3ff41af8afe499a058c0b1035d48be18e922e87e718ac1f951dd863a477227ac31109e9483e18e920e8ecf0c4c3b343358076) (ReplayFast.packedGroup 6 0x18141e254638766472a6dcd4631b8214f46d283331abe05c438f872d1b8a10dca3d8db3007a4bb43818dd70d520d6434283f91b72107c681547b8a0200c41fb93990335518e280853d1b4a0ccc6af81d10e3e1cb4a3192f31b6600c40cd87a90ff637141938325081e375c12f861f0d624a64329845f0dee36f41cd8dd0a8cf148419d54638666357c2808da509d24a2c94c845f1b7a518c6d9803103361ea43fd8dc5006214041938325081e0e6c6eb85151ba1518e0b8872d007a1c0c1ac843886670ccca3394631bad51e622f91dca8ef01541aa547580fa15fc1c15467866637142088daf1b650ccea33833328e700b492f4c3985aa0b8c61c43339b4a00b40cd84f90a1a14046d983331b9d51c66d2819aa8df497c0cd546d88be12a2a35d3eb1a4d51a634284130c7d36be28c91748c771e9c43a863a9b4b36946d7433381ba05c40b183330235516e30f86529b4f1844a2d8da6a8cf031c0628dc128be369aa32c02d01d1518e2098dc4a8c3144c196545f85f20beca2ec0db0c56095a199c3650665516e17c82fb0c12183c12b80db1b81516690985a8a8af000c00281d90f6208fa6d2c1f303f607d46d2545583fe4dfa3dfc7bf10c950be17c82fd285d36966e88da526ff0be417e937ea8a71884128545185aa2e22a27c6d90cb5513630f86f70cb5512e4cf899d05ae26caa24c685124d511e29080470681511601691d981d247640cc54438a4249e2a20c52d06a9089e30c80c907c1074617c82fb044e369c128877527ae18846e08d5f03a2375c0f99260a86b066c31f942990ea1e9a582c1f30449089ea1481d185f60bf41138b0505f22d9456a81d11b4a50be04281eaa853089c6d782fb05f22d9415b81fd1b49509e3c580e88aab0da4a1a4227a85250bc6e28227022a357ca2085550a02142ca1354418822104c6d98dd7287f1464a1ec03723311556a178227022a357c2aa802d01d2475c3d3943b833607cca1cc2fd05ee08922aac2f905f6030c062824f1b4d089e6e282fb05ee50bca14867d02e20be40b182fd1a4e046c01493d71b4e15546e786a51bae142c30894390c7e222c3d5819b03e618141135439881e36cca1bc51325e5155601482f7285219f417e850103961da43d1919d27361552a1ac513066550be6d5942f0392373ca19c2fd05ee50c6302822ca85f50a40b8871f02c61cb4358812106d628f2a16c61f253150ae8c393fca8530bec17b8927056636ac14a82971475509e6e786a51bad509617d82fd2847014c0d854218b9a17baa0fc2f10d76217aa0ec74526f5506e3f78864a8334dcc0cb46258c521892375c6bb0dd5505e0168192a82b05ec0a254138a320cb2a08c18901fe135438c8438a81f03fc08d540d8052071c285940b80d61d940cc4475826a1b5423a53d18e724f42a04c7530d59501e9968308a80b049ca01c6bb0579500633b828ea7ff060c9ce53fd8306133a9fdc66701ee09d29a8c4a326a14fe63d5879ca7ef126c55a53018a1a0c9a376d3010dd94d4616e93508fa31f4442d5183a306008c121828aa7eb172c2f75229a452132a9f9c66304e94fc69f890d70d1245b29f8c6850d1a436a98ac54b26294fbe3308692a7db036406a8176a7d70d9c9da53e986d615b29f3c4970932124450353e5855604629e6c0f727990afe15f87d78fae1f9a9f1c085270f161c0f7532b830a4caa9aac6c326954c0e3108658a4fb128c2cf873702fe4e1c93e9302a68b05ec39b93548adf217c9a2456d8ada13942b751f582f61e0c3ca91f4a7c3029c9efc17b0cba4e1a9eec1db059d4e469c880bca7b705fc9c353d98d721baa3ecc7d90285206e40d8854a7af033c12753d5821210e29e9c0ff08714f4626593010dd14f3e3e88864a6071ce498153cd8cce09ca9e5c73702f6168496353c984aa0a2a9a7d34f02891f663ca87d8a6a3049c35d9351028949f642a870f24f94f1e07f92a6a78b04a422c53c38ed61ed29e0c70f0dd54efe8ce87f4a77b00ec8d553bb8da6078c1674ba785f22e9a9dcc035009e008a9dbd0fb1fb6106c86f53b5806e1c0a9d9c53506a94ec607e811ca75f139c2798658a75b20bc42953ab839e0b3a9d4c5110cb1493e92784cca74f20fc42853a5854a49529d1c307274305149cfc7950fd94e7605380bca73717941165399a6e60c9a9cbc1db24f54e0609382dd27014e5630f928aa7231e043cc4819907e20629aac59f27214d1643b85eea5ff0cdc29e806306d92f8619b83b097bb1c6439086fe97b31d3436586fe979b205c1d74bc18ce21cca5dac3710ba20eba5d3c6cf059a18963128732973717441054b878aa62dce8ce87a2962f1fb442b84ce95c71b4c167492797b2249c1e18ba69497087c04c49b18d92129c37f492793622ed45e68bdd17b2249c4d8817b25fe2f8458b938d17361d145258ae305be4d540aa934494971d140bd8a4b17821dfc3c087910fd64e3c1848b8705220a4c36581db16e60b3c0c480fd024a4e525e0c17b17822e9a9c6c21d01312c5e97f8be117ba249c4d8817b162e029405e877d0efe1e0491687910fd649340e7938d17361d149c78309170e0a4493d812502ba059c9cac1412727037408e538d962e2f7449389b117b249540bd80a5017a1df491682f5149647a49c652ff97ba249c4d88bb502f61cdc2cf9391162e026410e8b9b05c6))) (q (q (ReplayFast.packedGroup 6 0xbe417e8d488c7f517c17d917b1d460be49eb82591a56182431f8e5705f21c7c39682f70d5a2812751cea3081e100c7654ea39dbe0fdc77b4db38c0a0f32698c59f258d153e0e882f905f606fc2a780311a6245ec9eb82590ed21e8c8ce81d10a4614f46d992789a63153ca2f8d311b063a8c1fb8d889d4700c40e881bf27321da2698c54f006207440df87690f521fec698841b064d34c6698948705f20bec6fc8dcb8c423a8a698c03103a206fc3b48d311d1a372a698c1d10a460be417d80c7080a34c4751c2571d1b004c00e80949a63182431083110f4220843cf83e30aee15fc2278f1506663b122a7d45f1cce0c5c0e88523037e08c417c82fb05fa153c12793d704a23554061801d1ae61824279802d080e07c43b48de10f4220843cf83e30aee15fc2278e81066639822a7c1d1037e153c0ca81f31a5b50bc696454f85fa0bdc3d387a310ea46747518d311b564e6c74081d10a4606fc17c82fb0a9e3a34743862104ae00748fd4ea39d4636ac7404ea383a206fc29180630f4646743d388751d46153c2f28e9c9d4705c40b18e8d1d0e097412d81189d1b517c73386870c1e388412c8e3f1d1a35ca74ec2fd05ee08b2746c4072389396e90085aa9c7b0adca2b4e198a42154270ac765282d381e30f92869bf70bec71e917b1bf5369e15b8de0846b52540cc41d183a2369c11a4de7818e372e17c82fb28be095c3108ede9b7b201c3cd4d43a3e20c9211acdcb046a34f6280850d1cf534de27785bc9a5b37840fa8e3e846b07446e58dab046934ae17c82fb1a4f033c12b4c038dc619023b9c29318051cc628a86f70ca508de01681c7281508d66de82fd05ee08d472d8e7b0a42509469881cb005206643d1919d2736154211ac2371b7a34b430882350ee63a8c39881cb1d191cc66de8ea30e62524c69e85772916379a3b9c2351a56350c01885210c220c4402381cb0ee652448da879f064e0c9419f841508060ea41b98eff1db23afc22f8d269a5708d430882f905f60bf469b81cb036206cca129493003213bc2bb81f11a5534b66968ddb1c2934b66ed8d2c9beb4e640cc4ddb85f20bec17e8df5036134de01885210622066492b87a90f461fec8ce8327064a510c2a8862f0b321e7a11bc2f905f60bf411b8d371a5a376c6fac01b04ae13c40d94ddb85f60bf40d84d2d9b7a0bec17e8e011c0e38640d88df509de00c417c82fd0032014c0f88d2d1bb6072ca4781f7032d37d617d82fd0365355617c82fb1d0e514c7004d3785f20bec73d8f0f1e123854018945f0c42094412b825d1da6030c6ca8e4f080a07eca374237846e39ec11acf09284a35446de8e9d008e00c417d82fd1a6e3aec0d982f905fa13bc28e82351bea352604281f09a6f36f474e80470062522c6fa81f71b7a3a7417d82fd036634dc40487ab033534de277851d241e0ea419f4237846e34dca128d309a6f34dc6a1d4251aa934de3988d3d291634dc2bb91fc9a6f1cc469e94930c3234da69ed4251a7934de01882fb05fa06c40d994251a6e00642778d43236a0e543f9845f064a0e7c6a454938e620c44a49885d100234de6de82fb05fa06c40d99425007e00642778d371a7a0e4c1d4889a8e630dbc3989498a92736f417d82fd0a3a14840dc80531a6d1cc639382f90e620bec17e81f3292613bc2c981b9003207aaa4cc39b0062525e0cd94958f521fec192549385f20bf40f981f703da47f6a128d2a846f072c8fe42358aee0c4417c82fb073601f419287f30f3e1d7c11b823517c547f66de948d1cb63a8c746c03123fa3a341cd83250ffa1eac3b451fd806236f417e82f72916379c0fb81970f521e8c3bb919d27360bec17e85510a3a47f40dc5481808e5202a47c02b291d5246014852105fa0bdc3fe87f50f5646740cb855103e61794115548f808e50daa46c029008e50dc3b447738052011c3b9806aa9170be417e94898b2202440f85487810a0be417e81fd03d552163bc806aa90750dc0cb54818eee01aa6e5c1d105f60bf46e584e5036551fe0148768a8fb2dcc2a854718aee1e7aa35c4ef0725372e6e581d09ba313f46e84b878a022e1c3b454378eca01aa6ebc765032d37463089468905320a43d44dcf8c321e7a6e5c2fb05fa466400781b09b8b1dac3d44dbd85f60bf429c805f037136ce6d98dbd1dee1a1c7754dbd8d1a1a247874db39c5e38e43428e3c9b4f0bec17e927e9abf158c3544d2785f60bf41c7839109de00640dc43338b0a47720e8c3331abe349c6d992ed1bae369c8c98dcf0a0207446e58dc508161a1431f888b0f5636f4014946a9b83006404a4dbd8a0250ea6dccb050335349e0e88dcb1a4e0e7c6e88dab85fa0bdc2ff8da5840608aa693c1d11b96349c2048dc49a4f00c428683290ffa1eaca384143a73e050a0e8cda50666357c6dc8dcf286e36cc286803103361ea43fd81d1006214341998d5f02e21cb46e28439064e0fdc2078dc1272a375a0e8cda50666357c6dc8dcf286e36cc018850d03361ea43fd87771b7a00fc02a8d271b8a0c9c01883331abe07442078dd704be36ac0e3806a9b7b36e46e7835f0a5a0ccc6af94371b6637146de840f1bae463e288918e9b7b36e46e7835f0a5a0d4c1d98dbd06aa371420e83331abe3694a1b8db3006214340cd87a910721fec194839b1ba2143c2fc8565079a19f42628448878b) (ReplayFast.packedGroup 6 0x59408d5375897e130c917533b897a130c1e55323a3b23b5a981c7450b96060492fd2010611495e3a1926724834c442f852058e8a0c0a900d3230fd5375e6eb806ea3fb130425f8f14a3b3187c9484f1581a20fb2784c31f07e53bfe02a83509dbf128c0bd873705c64dd49d14ed3940e12044ff4e7b8daa04d41674e7380be4cea730c4b5092618d48f692b90d25395e3a886b08d671d2c3594dff818a18440749241047d37e634681c30aa537c627e94689b7301340d34dab8a5e2f926cdc52d06a5363e10793869b0716141c94d7d8c72167c2a64d6f89de48426b3c5910729358e5b981969a43083c9084d1d8a42011c19f4d1b818e509a5f2c277036d2d9636586fa964f14842a94ad784ee094a568c82b140b1e34074497f81fe10d249ac7210e3222fe32886fa8f67139c27283b306a600641c946dd8062066a2e1c1e102620b220adc0c9047e056c0cd426f8b86136c0ca87a123621f0413745c38476515c3e287a70325117601682b7018a07643d991b10f8a1e8411f84db03350dee12e930285d7074417d82f7037e06f415981150d4a3542173c61f08be4a62137c23b0472138400581d884131d0418288990d25081e00e8096834708f40adc7c10f4104ee0be93a28273032430c83e280f7153c03d8dff1c7e35bc018850d018a50ec3d4878b01d235bc2088e4881530e6c2ba85ae80ff074417c82fd034a068c3ce875f0ae201dc0f8407b8a9e01fc03d854f1c02074417c82fb05fa521c5b28de080f735cc0168e011a3e099409c813b1d02141c0fd943b0f421ea43d387a523621f043c5921301521f7c06281d1056e15dc03d823903aa067c1bd413b818a00b40e882f905f60bf4a2a8de103ea0adc101845d117e2b9c5688e61034601f49e181ae827335cc17c86d902723a04a2a86f71bc239cc0fa82b7027a080c4bf4139805a347c28381fb28761e843d387a523621f043ef921300f602a6a438de080f703140e882ed056e15dc0ea81d9047e0ba417582390b520824103807b0c2a185c3a2813b04de4b2203fc0310a1a2b5c130943b0f521fec03f8d671be20c9a03fc0310a1a50ec3d292130f4e1f7c3d087c123621eac03f80a9027207cc0fa942f1ac504e609c94871ac504e615b813903aa074c270800b047d04e615b83111b56366c2bb813903b2002c11c413983a20694138826f040e082415b8d1b05da15dc0ec879d00f6185c09c85a905d20bac3a2817d259104e60e8819f056e04e40ad82e688bb080c28a85850b85056e39d81d1034a09c4137820704120adc0d78d7d1a360be417685770dca1b740ec879d1b1e218403d86190fc6056c6c1845d0302117c49a413985f20bdc73d40a980621434a1d87a70fbe1ea43c587a10f8246c40e882f9018a02a40fa82b7047208fc27081d503b2067c103807b055e04e4536837b85f20bdc73d80e28273104414886d905d604ec6908e568153521c2088dec80ff143401882fd05ee37e45f28db9018a0c440e882ed05f60bf417b87a10f521e2c3fd80eb065204ec09c8b2705aa2fac598826f046606940d1879f0ebe15c41bd80a9140a01fc68e8798964f074417c82fb05fa2c9a5f2c1d105f20bec17e8be49bf3074417c82fb05fa37e46b18be5856e2c9e5f28b27033e29926fcc50d0062522ca1794551afa07cc6cd819b07361ea43fd832895af0be456b8df91ace2df415b8ede9bf3143401882f905ee2df45c882d305aa066c3d4878b01d92b5e56b8d671be310447064ad79da63b7c202841b082e104456b4deb8f521e2c0714ad79bd6143401882f905ee3c2477881fb0aea0e6c0cd87a524263bfc2d78ad705ae2b626f5d4551bf237ac6f88f0f8a2a5132784cded29163ac277fc1fd1bd93b7e28680311ac6522ca179455140a35f40f98d9b0ae2139c279839b03361e9490992450b5e513c6d04ed383a20be417d82fd16c922663f7889896cb0adc583cb0716ca067c51c47c9847e1f243ce4e6d8e821a4c44c87ef0611395e0e882ed04de067c0ad87ed05f20bdc52f8a6b1bcf1d041844dcb95ce284e568819f1425369674683f09b2b0ecc043845f0721303627384f30ca52f8e4db8be905aa2f8a582c2dd181918fe1af85648a9f517c11881d10a9e143428585071cce35547438e8104b60974a2a8e211c7e35cc6f081bb005a379c0fa94170f521e2c07483fb1cd9153e6d2863f0a9e00c4a2f82fd05ee3654a198ed31cae372c5824e57a8be3b4c20280c7006207447878e571c7206ec8ec4b05960a224a76cc5770b553b1600c80969d7f13c4274856a9d474714a1484ea9cf70b8c52f4d95a86636526f3c0c31bcd395e17c82fb0c42096c1284da58c7e153c73d8da51ae5372e20380c724bd36966d28e811b9638fa6d2c2fd05ee17ec6d24dcb805a517c73382f905f607ec0cd87a710ea37746e58e869bf715dc2d782dd035d37762038d498c1e481231fc54f28be074417c82fb22f634ac9eb860909e6096431f8e7b1cce388471f8a05037637840fa81950f4e1e9443a92131c7e07d474382fd05ee352411582031d0247141fc8e6c9a9317942fd8e810dc215dc2d4463f85fa0bdc018863f11161eac6dc463f85f60be49eb82591a5613cc8bd945f04623a8c31f8a051a9237ec6ee86891bd937ee6fd8e1f0d1239226fdc031273222326a4c03103a237ec0dd8df4940b)) (q (ReplayFast.packedGroup 6 0x47f46d684bd097e36bc6db83fd095637326b6c37b19eb03749c3437b99ea391467a837b09de514c74780330a0236ec029807506ce397c5dd80311d4e07ec1cd94969ad351f40cc4d3b805a066a67ac3611ad1169e2bf85751bd235b4753437b8b4e34ec6cf8d87039214049718dad062e33d426e853d1dae37a47898e5f26ea3a3c2bf8e911a4a0dec755860f0f3e1e8472281f503290dee38e872b0a321ac41bd4f138b4e34ec6cf8d870392140401881990f4646742d38d3b1b3e361c0e4850109ba3bfe25e84c3079617942a84ed780664a82748c5a71a764b8c6d68d9f1b0e00b40e4850103321ea43c58e971c13031c6fac3fb01d1169e67a8dbb00a605cc39582310b4e0a2c0db45a799ea169c6dd8db180a6368e01980748b4f169c28080c506ce3a5c72f841124b5169e29e85a69b3f33d46d14d3b8982130c6fa44dd8a42148c26e8e969113072c0cc44dd8a42148c74884dd1d5634ec4448f129a77148429184dd1d561a14395853d0e3a1aa47488db11a76349408a8ab3039634a269dc5210a4613747558d9f1b62147406e817302ca046c150835d1a75368e6dd805317c9222634284d709be222226ec5210a4613748ec8dac89bb13747488da30a4614846948e9109ae14f401481cb03321ea43c5877700d60024a3292ed1a49368e6d885210a46137c28e853d06ba36ec949805317ca09a470480c9047a1f1c3c594650b4f045469244dd9e263a446d884d709ba12f425f853d27463b5c77f8d251776097ca2180311aee2f245e38da3073e150424087f72426169a77fc4d71ddf031c92d4e918a42148c7488eab23b236bc6d683f71e253a4629085230a7a0fe42098e271b5936c629085231d2e36c46d68e9107ee0fe47898daf1d553a4629185211b0e14f40e48e970d1a1cac38e86b1156536c629e8db11c4f47f46924889806222226face0925ba36a26d8c17302ca4e4a6d6c4c10986370c96e8e909a774a4c6dd4d298982130c69d92dd1a51368e26b84bf09860c941cd922f2479367e31685210a461c74395853d0d52512474b4d8d9c8a130426192dd1b61361e26084c31c4e4b746d64d818f921e7c00292089af7072ca3f4d77806237d26b8c08503dd35b6100884c9ad313042618efe9acb1de44044d61808a502a692cd251b3e2eee25e84c30bfe0f2a1bbc4bf09860ddc1b98bba9a4b35b47778d251b46361c2548d7b0a020c5442e919d095214046bd84bd098636341e586850bca1532692ceef095214046b484e509ce14646bb803128a636041cd83250fe61ff48d887ab1a4a35946b8850103fa065c0df884d1ac1349628081f71142065c8f78205037e34949a38d60a8a712fc261838e9ddf15d42bb8d8128a635926b4d491095235a48ba8d769ad335a46b6d3751b0135a601883170a0235ec1cd83250fe61ff43cf87ab0c3235a47778d6d1aca52560fb819a9adb140404294951ada065aa4ac1f3012d3bbe0198d2523de35c60fd8d709adb07240df81cb1ada35847778d249b0f130425f860f0c22361c7848d68a92712f426183c69a07107c1fc8d02a5cf060c973547189f651c2a48d1d91b0d21962cb854c8f2f1e5c43253bfa4f24efc19254438982130c2918521288552163e0823a9cff39fc3fa41a78a4601140e281a6a3df14048f7546f8a02065aa21cea725ba37529b8c1850e8e0c2443892d687b71d7c1ed879e9af7130426185230a42358496e8d7aa647278c2418ccaa47b130426185230a4236fc96e8e8ea357029c0c19371017d3c4e26084c30a46148477ecdb725ba397a777c05304ee083c0d84e978982130c6e492dd1d2d3aae26084c31bb24b747554ed78982130c29185211b9a4b7474c4ebd897a12fc244849519d539fe8ce854c9ca71884067825d04a91b7628686dc9c2f46d441083e107be137c1b8833a9b330134293833e9a1700ec8d58ea09a134ae434b44a9895239fc9d18efd1a163b5c1fe93751d7a3424282839b0aea00c445487f72426394c37281fb0b5d342e9d18efd1a124dd475e84a91cfe0e6c26084bf063e0fcc70b91fd1b3200bc20b80c511521ff43c680e5027a394a67ac055247912a668485950e4a1c7425e84bf19ea12a46854ea18e4a1c7425e84bf09531bec2544d0b9d423b5c67a8f131a1216549ba8ebd0e4a1c7425f8efd0df20ffc22886df1a153a868fe81730982059425f83ed2522004c274919b06ce046a67ad3231dde146467a817302ca107c750835d023600f4a21544da90a1e721aec4c109860d72684c4c1097e342476b91fd07da4a448ec8d990026030c2748f1327463bf420c91991cfe3c36284925a9a1312f425f8d0909563bf2684cf0d1e264dd475e8cf508a20ffc6844f0d9e1a4dd475e8cf5097e513477e84511dde0fd420f8ea1196a0d6466d83991cfd0d7602a835d06a1513637b944ca8d3145c9794d09897a12fc682871d0e563bbc35484411a11515e19493730db9281650287fca8ab0a948ff5453897e130c0488591072d513e3108254a89b12f425f84a8a8870d648cd543389ce4662971c4c1097e3c2268ac0e925c619025cdc0ab173533d625e84c1097e33d49d18efd286634542428ce6a8673bf426084bf092211f467253a3897e12f42554cf5a74612fc2608cff098633d41b88cd8a84f05fc92084cca787111c41a87f4a7474dd475e538782e6) (q (ReplayFast.packedGroup 6 0x476602d81b6a3af0ac42b651b380be4842875c5a10b462a820d3c523034e46cc2a850dd8cc6361a84bc00f1d8941fe1cd88a29e271f349fd4efd856a0752777c59f15ed3b8e06782529da74b5c43887f09d9f00741c94ec98d0e459a75ecd09099d3aae33186969b370d8c02a8d9a9d434ae42674e97912221ea748c2b7212d2a7650c8a9d0b4a2b32745c3b5241d39c602a8352942b2a04172896a92c328744b082e3142939ae00c81ee9cc313a4272827717ca006c12b4e5f89fe4efa0adc61902b50df623e837c9b0f1cd46c34e4583024d5a721c441247138eea12922a9c73103c6d64d358a0a34d2692c5291a491e360c1878c889714342254e2d805a0662715c4ff25d11ace17c86b285d7097c17540a98a0a02a2712c18727c92ed60558bb49c3b04ac9b64e1183024e22705c18325f93816244931888af122422b4dfd896a47b26f4c2f523d136ee2868dba9bcb0b7c9994dd9805247ba6eac49f1d79374616e94049b9f05f499f4dc98312489a459c311116521360fe884c8fe31d1c3f84dc384024f8a6dfc74f25e136ee01883249b6f10441934dad8a120c9a6d4c0cb01e5367e33c93d49b1b14a429587329a4314bc6904d8788863982139c66304e535b60ed8e7a9037133440d83b08ddb1d0c2cf86ed27b534d61cd83229a5301741a84d258b02143c27b4d0b8a620d4a02cc05902ed33d615181b299cb07440df81bb1c712ab6312825486e711041b949fd93fa0e7c1cd90ea93fb43841ce90dc925b0b544d6480785aa26a23c9c5d909ed1e36052865d24cd1cae3a3907e8e3b168439b85ee8d17029c2e583b08cff062c3ad84d488a718843294451811e119c1ca444b8062515a1f9c7490d510e0e2e5925686fb10f48b793a709910dee0be80a70f264e3a1b9c73f27dd05968da879f06e63472024c0490a324bb40b98165287a046a025c201012d01261bd831309ba12fc261853d100e13fc0248d25177647f4025837d1dea3b3c70880310c320e0c3cf87f3064a0e6c9178eb4870715c42ba94531d690df6025853d009234948fe837b1776201c27f8313066e1374a49836d26ea00c41be87f30fea467408a8383039238b47158dfd1c7615d46e7438389ba12f42609279156e2ab21bec4bd097e0c9c25583f708123b42025c37b100e14f40248bbb1a4a0fcc8bd827723fa012c27f84dd09824dd41be8e2d1c7638ac018841f07ee15d41cd83270fe61fe48da91b7106e0d0493a8447000e1a2c1c1845108a648944fe437d8a7a201c0248d2517760fcc8bd827700961cac38e86b104ba1a34493404b89fe3bd471993750062072475a839b04690126024804a81cb096c129404b86ee201c27f804b25ca3842025c80706ee13fc9718eef1d9d01261f98cf500c6201c1bb837b09fe00bc19387f9106e1ff43c687f3236a0374024841f00960df48ec92e51c15012e0b98165023901261bb80dd06f6137426084bf0682112c223800900960124345867f0d1a03940bf892d0932120c672492d82e613040b2907f099a214c42a87cd0f0209d405f892d128233fe152811c955b137425e84c124f222265568441155d201e40391d91cd5201e44484bd09860f2c0168501018e0ddc07491d70f4e17fc0cd88071d092226738837b0a7a34948fe8e6b083e1404738837b066e12f4260853d111234d41b681cb005232fc659844325092226738871d09821cac29e81150d62389434681c91575201e0fd8e428f8f3b4c500437d84b61c940b6862104ee094c128801b06f90fce1f98dc88f8b107c65944e380020c9a1f9c4e31b6e13fc9ba8dbf06f6130425f93a31b9a10241cc83230ff221d41f98dc3083e114467f43f3898212fc29e831f07e647f48ec8da91a4a37446ec44e389c637346d78d0a89c700ec9ba8dbf277a37541ce871d0e5614f48cc84e90a324a443548dd909c6370c1fc8ce08a2f224c92188a089c737643428dc886fb06c410782ce86ef201c01685010a2e0dec18984dd098212fc26183771b6e3a2c2038e6b063e0fcc1f692911c0a030c00e801b09e2182427983971cca0df469a929304d2484411e87c509c6083c2bf8de486ef00b4280851701ba0dec18984dd098212fc261841b2556376418f83f307da4a4470e80c3003a006c278860909e60e5c7648377047a09a40db437d8a020c4c02388890f4246d43af879f06fa34721bbc7c70f8a1fec271832504ca0dda403c8070a2e476473591d908223b3a403c517080a0fec7384517a2ea13a49488519100e145c7504807900e3c1c2038ed0900f10642008ee28b4f347440387a881d70b54075437b8a7a35b4692837b23fa36b21bdc37b1a5200a428084dd062e37a4755860f1b0e36ec2d3879f0f4222222d3c57128a6169c7474d87862e35b46c3853d1a4a0dec69484c109864b746c68e450f521fec45994691b3d39161bd8d7b1a5136366f48eab0c1e0c5c1bd8d290052140426e8dd51c8a1e7c3d08d8d23dd39162b8857528a636fa6f4c3171ada14f46928de925da367a6f4cd6d1b0e0dec69480290a0222cc3fe87ab111136366ea81fb1b19367e26084c31df9361e29e8d25097a130425f84c323fa36b46c392dd1b3e397c1fe84ab1d31367e29e8d2523fa36b426184c11b0e4b749768eab07fe100c74c8d0b1cbd361e29e8d2523fa36b46c38eab07f23a5a6c3c53d1a4a) (ReplayFast.packedGroup 6 0x534a99fc73d298d4a16364933e8d331b1434c52738ba24da271cc02b1c711c1e3398706a36719e49424e8b8a7246ca1edc5891d150c5e18b83da9bf707e46fd4c3b987649ca661d5652a4a332c21e8cc297ff55245ff955318b52ffe149829917fd554e14b8be8aa0f541c9b64bf9aaa62fe414b829917cd2fe65fc82931895342e1dc8d0aaad314c427b55678e7e132aa92d56508865492ab2ccb7197611046594aef95de25ba616cc59185a0b544f84aef94c60b545384aeb8b120e3a4c1caef15d6260aab1c3451b3d558688d8fb108220fdc806555f80a654d2424c8490fed341624684991a0908d62868031046955768ac8405203d550689581bf2085295e14a8a56980b550414982991809556e09a84aa98570b546154f3b9e7655660e581bd20a1555e0558de88a6714cc0d951898afe462445053138e864c4c2f75555949e0b544b3555394de2a3c14a8a52a9ef53dca7d5527aa4e29f2aa8c97305aa299282ec5750aee4172aa7d2a515155536576872b15f5552e537872b1515552654f8a71052a2952aa3c47b0dfd55167cb81bf1e71550e538872b15353cfe79f9053037a3e8279fc1cb037e3cfa998d4f726615506645829717d9296653d8a59052a2b1aa9fc18502fe25aaa7bc88329ed455e1fd840d22ad401e209840b07f2401aa9ec4131e393e5620a83fd1f293cee79d81bf1f354e6636e850d00624e6292dc0c7080a496aa9dc6dd26e636eaa9cc26704ee09923b2c02900d21d940cd4f3d8a0245b2797d5391e5e07240dd8f3c9e5f3cbc7b05539838e072c0de902eaa6f1404283850d2251542e0fa950aaa6b14cc90855338a6608549084f2f837e3cbaa98d5311e3a3c8c2018f2aaa6354c420d84051f2954c67c284071ef53cb67a481bf1e5954be3078640aa5b54b47b981bf1e6154b60de81cb206d54ae12f811aaa53143c2b4552794d20b544bb5525887e32faa91cf5d037a40b2a90c299187d540e16a9502aa3f4b54530551da3d22b2aa8dca8f156e2a12a8cd02d219607147ae5517951e2a142218a8aa04b072c0de9024aa2b13ec282911eaa274604090515ba2b6448489683f92231456ea8983f7081e456aa89d16708064542a6dc62b29b554460168f1caa1f141c0cc550d8ca2146a574cae913862bb416c8c06aa1701f422e55098e461c6c37f55078e864902900c74524024cca66dc48319b52ba6a8382df05aa2ba2a83c98105a626e2a82c44313d1540e093813aaa03168ca7b4aeb85aa0b7c57554ff85b23022a7ed3ed07d953ee3a28308a9f314340a554f78e8a17ba9abd35726234c442f64b17962e1ffaa7ac1850e8e133c438932aa9e7193435554f18c9a1ab2a71c883266130ee18d831906d926fe61d82d705c626fa61dcc3b05aa283261ec6b90252123c22c48bf8bbe22fc32494e2917f1c8c38d86fb117e192493b49c1987a0b5c17189c0987b283c16a8c3ca9df235c4a554ed8b120ed41c7531f8306126498f48d791ae236416e8930a13f4274853839b213d534e3a094d2a93f527c62e48d785ae0b8c46b45e3a92e178c32c54eb91324fbaa74c5810b79539e24089cca9cb061426754e38b0253862dd84f6a9bf221c37354dd8e461a642dc88bf0ba53af639f866108823af2a6dc0db07e11be625386f8a94b0904a5282cca557013495554d98e72206aa6bc92905c6235200fcb2f0b3e2cea00ac015003e02526e0c00f1b8153565b98194a9a71cd464654d18482170aa67c9cf18220b7464654cd85ae26eaa65c2d7137153263108252a96752cc5cc54c78e7e1d0464454c58b3e316aa61c483092a32d2a60c531069d178e27285e2a97f27542418c868d331924957431f863e1a62a5ec5071bad52ee3a08745199d52e66228c4b087e310a939d2730a620db2a5bc4411889178e27385e2a96b128c2478cea96df19845b754b3935e0b545c254b18b120e4aa57c083010205daa56c58b03dd52ae24c8a94a9534c449ab54a784824a24a52c1670515528e31a89a6a9431a1c8b0549f891e3152a4ec4992449526e40e87ec8a5314a42b45499819e45ca383c2a10e0d22ae0be82e311562264a12549789e213cc2f1549185160a240829210a8ff09041665459831a064414454578b1635c2a29c7230e361bea44fc89f0dd1218e41f8862a88714a42b347d98942374416e81270fb11e4e2ee8792a87b092416654258e6a18d4349500ba0160fdc7f8431f863e0c6c2194707848a4d62095c6c30256116234cd18508711a5634c87070d294f9639c93e4a8170b5c35d86350dd150160bf88d8a7cb125c26341038872040c21953e39c3a20645da53d98e7e133a9eac24123ed4f3e084828ea77f03dc21253938e361ca4354538f8e7e2b2a9c4c2f30cce4f3c9fd4ed389360b8c769410382060fc29c3c24125114bee3b0876288e311dc238812f250d1fc63a392fb0fe14db63a184cea6af1d0c263533f894e11da98cc7cd04e94bf62908b869baf00a46eb52f18dca1b8486a46db8db6217a955c527068522a61cd88a89b7304d409683f08f87219c3e18db8a50b04241465275806206628e1d1c30f41052e018814aa47b51643d24db98a4e36e291cc17d05c622aa915d3ed07e1052ea0c8dba829304a49a793d8828f051c0a58148a41300b40cb48bf8e461c6c45f51ef80020c928f6c29717dd47a653e829514b5))))) (q (q (q (ReplayFast.packedGroup 6 0x53405e4b0785321ffa11dc611056e08ea573c64d0d5d284e33786b08afb17342bcc743248256522b5c46107d51366280819486b742c486184051f950bb627784e70acd09c66cf8e8b236509be337828a84d7144c296835b0ad508e671f8a13047207f46f0423984720adc1354239847209ae2a78e008473284c0f981d1047209c471081bb04d6065426c826e84e308e45738a1303e60bf417b827110de01ec101825f1d0208b474385770bca56fa138ca1303e61f0417684d909c2066c002823e8473284c0f981d10f4246c43e082391c420bb413884e1047e08ec005819f03a508e61359485000a08e2138c7a104e20bb63e091b115ce284c0f981d900f6002c12f8d93047d09c63d087c103a213842bc857d0aee08ec13882f705f2297c7408d1f05da2c1c2ff8a68960f1d142b74ae783a20be417d82fd160e2b9c50981fd1b4d2b9e50981f305f20bec7008d5528ba4f5c73392611ae5284e509854f1c0250bc6d34a1395ce074417c82fd1a5a284a573c2fb05f234b45734da79b4e38fa6f9c2dd1811373629185509b2718447434d4d806a36a22fcc3c5202644842029150878b402c20883fb22310ddea7086fa86bb1934afb414b93d2338c24d8cdc80934cec02485070a023c0c2fd84a8809317940a58e7700920d748c984a886bb052c73b837709ba1544433886d236a1eac0cb8dd9000200b46a68d9306ba47f474c8ed10682107c7744049878a0ddc2548049039607240168d4d25c638da1e2c14b232639da0a5c3770a1a0f146a6933b0bca3bfc2fc88a302961fdc0de92131b9a17ec7818ed90b5637cc2b8884c8bf312fc261922f1d7217e41cd8f029dff4cec2f283c51a9a143401883770952012426e8e4da8fa37621e2c50d00620ddc1e284a9009213740cb87a3233a3bfa1e2c4bd09860dac1e24e13883e511a5ddc60523f10dde72681fb17763c0a024c4a90392072c0df8e371a9a01247838e1325c60ddca1a86851dd14b8e08a8d929c2718443078e1325c63b421f1c0c7080e183c1f15617807602528e1d1c3032d4f4624d817f27a121c6aca887129f54f1624493c4907f02949c8482d907e20b22efc2fd0bbe1cca914c17f2451585630f926aac27129c8e855fb826657eaaecc0332bb158460458392ac1f46d419d534fa69e1ba2b06c1fd1cf5582e14a88aaac0f04d49b183ef2c0d582609a96078daa0b328dcc2b12371581645396038fde0c1a953c66d254d226644c8690ac0321bc76c55ff856208b2afeceed0826365aafdc12f004557e6157811eabef1d2415786acabeb4e7c18255f382d211e29b1c13526c557c636686d109ed4c1e28493068ce314ac33884f6abdf12ec25a8cf8abdb083c7454003897612dc00155eb882a3b9aaf4d4671a71579e3d5883aabcb351c2098d228aff12ec25b807d0afe0e12423d5d1108e575aaf1c7512bc319b435455dfa3ca0e12aeec8a1040a08a21c0c6892869000e40191b5101a1fcc1c080030649575e25b84b52bad4c1e2018327260e576e25b84b90c1e0f72aecc0870045575e36f84a4abab12e425a83fb088e57244108832aba720dc40255d1897612dc2ba837ea8cf12ec25c9466ab9f20dc22355cd839238b2ae5d3072b9312dc25c80c707bd211e8db8846ab8f034401155c5808e0cf211ec6190479570e23183f107da19c49e953ada6da4eb421355c18ea64a6aadfc6e10a0616a2a42c1bb04d6064c13787a109c252123f8c1850fe156f6322864b0f2556ee17d866f0e65359e0488d668abb017cadd45578aba155c27b42078026081a8bbd177037156ee29c8352ab7319d421c54358a1650d280cd0191fe20e6480055b78c6a249aadac129282956ce31386230e6556c633887330c4e10eaad7c52f036d186e30e861b0e6553ae0c0874129d60c22ad6c17b05ca0512ad5c181261b0b841834e3381564c32717ce331c5e05daad4c5d1033e22c258bc747162d569e0c4874d23ee477c26a84a729b556962878564962f061458b55a38cd619a427b54e18b6a53822dbc7510b6e19a432286aaa80f0604a0355a1a186433c20190b0ab3f0a848d9559d855248d2acdc47b0e5556662b18e56a80f501c05f55918ab65642acbc6c90d8a1c841f9864b02060d2404e55958e864ff2ac9c389077556462b0809c8f73152c39e80a523d61ee46f4558f86c255d2ac6c73d27fa214c42a889110fa1a3cac5c7110be1562632283f2ab0f07440df8eeaab0b10b402e835487d319b421c406f87d211e2036c06f000201b2ac1c5350e6556066c68564aaff060499847bf83020c1a106c4bb05ea17443df820caafb501c05e534181fa04626f5c02d1bd6066205cc181268202e2abdc4f10ac95576aae912aaaf3172c9985577a6820302abac05500e905260bd82e5029155ce01e8702aae316341c7455f8b0616fa2acc5590abe0272187c187061d55be3268700aadb0bfc116556b8e421bc41f955698aba155c04e4049809212a2076c50d080a031ca2240e781da001407351d7a3ae08baab2c50f09de160c91d8566a84f1d0ca13555382aa0eba4b4c2d712d155261da91ca86370c6cab4552594c225b416a8a6ea9a7271c60582dd18d5533e4b58a8105ba297a4dfc9bf299d531e3a1873919214a5620d93989d2f3a5c3474db7804e36da6eec5031bb9390e23e8e4283c3078494a53698e7e) (ReplayFast.packedGroup 6 0x103c1fb90c6847f186411f548582ce0472a3ec54b237551a63a285f08287050c3df529786e24a5a374c6b90e761ba2a2fc1c71aed1f5e3eb8dd082db05b439952758bfe08ba3d8c50d24e908fe06482b7047e1ec40d7545191420e6c8d8960087cb12e425b83e4a7f300344088384a5c7141c2ba93f903354a0e9719282a88f15d41cd85aaa0ff141483f543d8a1a065aa1dd1af064d50d639087170d5950be3a494f0a85303f415492e0a83b40542029152a8331c8437d53d988fe4f8a9ebc18301794f3e0c1865d8cba13329d3c49b02fe1ce421e8e05274e132a984c73d014e172c2a59308a76f09fc0db537f855649529b7c15d23fd22769ae93da90334cf440c889ca6bf13349a5c8550f024ffa8e0c88120ef1e0c05d46eb85ba1baa5cdc4a7079500860fa81fb20ed005e010801701290a269ff936f173509be05a91c082e709041374105854e19bc17d828b051205cc08295330e65227e35c8e050e6a18d441e889ea683189c1f5532d8ac6578a988c59f26254b8e171944aa5075144a255241894227ba915d381182148a636483f0a3fb193c3574d838766360a8fcc5350cf251da16cc12709320b6491451b985ae1baa4ffc47f093212444ff519b8a6a19b4a3b51518b02160c39950e78156174440d50c39cf612ba775c50d1dd5404e523844314853b4e5018c731a1a3b4c689500b8e921ac2783c64f0a353c0e2088d769dff187c1f8408b8112022c2c94ef78e521c6c3584ef18c8a192c27b4eeb806250641934ec99d92458a774c16102393b969db8ee51fa6103c7f14ee58822104c8734abb888610f455d4b658e9e2d92768d0af07f242e2765cff308163fb275cceb92026103c8104eb98822106c8b34eb18a6a19b41ab4e999fde104c8954e9398ae110c6284e8798ae1104629445388a60982472c8e9052a2392740c2051d15346e1fd8d1a9aef14346bb4e498ee2086a717c0ff0cda10da0bac12902e938360bf8483099937e62d1849926252d9e14b8b669bdb060c9ec4ddd81fa47626e5c679279d370e1b380749b13117ca6d4d81830e4d026bec5231bf13596185822e9a574a0c2a8488d911a511a601c58d08ca0e525e0c3b30ab92e260d2822c965756cc1f84a05ab9e2012462c08b076e0e42446cd652419159627884e90ac92196232957090bb18142b64639883e1484189868507f2183c4468009068220148da880110ea219c42e88650c711ece3d983b32336003c008946b06a5223630785210a06107c34283e1104620848ce88851af920b61d983528f93187c22f83f08f8305f4276c4ed29f51496337959c89eb10fc34b44ed8fda1e0c0c0939c86ef1254395433383020b7cabb4319a65a02ea173c24125b10aee16a9332847b049c16e8144834b1d548dc417582fe120c92493a708b104e627384f30cb501fe7248139047236bc0d28d8902ea0be417d82fd1dee00b4285823d28761e843d387ab10ea0b9c77886e11bba2e244618b7516323b2ca2f8e0d018a184415b807e847b04e411c87270e3e4ef437d41a5827208e497681a480ff01fc6f641a59dee0be40ba813904721c9c38f82f728d23bc437d86e117122e7416a89b282eb392411e8ef702ea3834a2f8ecb027208e41738ef10dc20aec6c4860f080e0692173c139277a08e215dcd2b09d24bca11ec1751c1a04e411c82f905f6188412b801323210696285802d0c8250a4a1d4175846204e411c8175034a08f46d78264847b39246f682b7027208e418c81d10e4e0be438f94691de245d419a85070aee36bc27284ed0a260ddc77b8eeb2b0e18443708523118a36020d2c1fd02eb05d4a178dec82eb39240ba81d105f20bec17e82b71b9505d60fd81f51de24dfc6f641399d0e383472481a50062143409c8ef1064207440b8817502c605ac17e807b1b8637b415b81f502b652147658e2f0477034412f9172834b3bdc72481391de20bf46e18ded1d0e383430880310a1a07d444682b70f421e9c0ad91b110ea3b2c0d78eb10b0a0ccca3c8bc118063b9209cc3210272153c7064139827246c43d094871bda141401894948273521c6f681f70a0a00c40cd87a524260c8403d803902723bdc0d280a9237e3ac20d2c1f71c920adc372815b035e3b9476582e71d6104e672480310272100c765945f1c1a184431685050b2a0c440e8872705f21c7c17e86e103f613ac37d87a10f4a1f0490980a91d62522c6f68577056e08ec3cf81a5165504e617c82fd027237b4a448eb1073650bc0f9844a827304e4740839b1d62089e01c91be827336242bb850506420c440e8854f1c1a18440628a0509ea0e6c1cf87c91d9604e44428ddd1c9104e63e088210f3e08f411f8139044e149c29282bb269620b49af4a05818a00bc50247c9818a18442bb8505062207441cd839f1d623b94043845f07220ecc74985270f920adc7244e878642153a740c1f708952f0620184151d96117c77244c189822f0273bc62504ad39ae39b8d309ccf13a42de4e3f842648426b7c43106ad053e01a95c68183083c6b7884c817702ec0a780c09c6f1cf43f487eb112221f4ac586968c6718cc2cd86e69c431cec094848f02753806053941c9bc313349d3845a857f0b549998127057d369e0e081c50d2d364e367943c9ae71394278865a9aab06cc0d884ef1cd534b698892669a3f02d4ad9922a829b)) (q (ReplayFast.packedGroup 6 0x1242ef4d4d809235329d1c04929f94dd602495b0955b01245565373809256029a7c049295d4cee02495b28c37012430d5177809245da98dc04926354c8e0249564a5ef0124add4da9809236a28f1c04923c536360248d8ca4bb012492e46b380921aca312c0490c494a4602493eca51f01249dc4ba780922e9a027c049009d1e260248788a47f01249474e3b809238ea91dc04924754756024923ea39b01248ea47ad80921eb277ac0492399032e02480ca8e6701243994177809205da55dcabb15653b7609386bb269d3b160be82d52bea4b3a761c29908864dc275ad5a30d593abe3a995e08c731a1427e841f0c7233a2753c4f109d215a2747c7a3233a3862742c443087e2f42732cbc908822f12713c4e90acd358601481bd1ac1384e27886589bab0fdc7754165805201140de806a809305949d1804895772aec5634d59806a03ca6a0c52f0ad1056e15b815a99db17ec97b4cc5a646331266dc41f0ecd21ae9df89e486471ec4286937306451dce14c87728e5f1814959472590aa1e049eb44dd8cc21cf4a3e44c380663b1403a44bf8906126c676416582ca12fc6ea84bd897a125466d44bd93da11f44f444a98b9646ea0b2d33b097a12fc26185e50e4a0e3c0b28605095217fc7618e6509f60f1c1ac83671d6a3a3c6a081cb008e12a426e855110ce21ac8da87771c26560c7138eae82cb524c2ff860509520e641ce8e8506ce35640e5839d07323a141ac8ea706ce356477a86050bca12a426e850102ca15443048867236a384c9488edc82cb0c54280855102ca219a392c5ff0e5e1c949ba85932ce6399476183991d0939961cf839d1cc959ce01d92a09bab12f425f8dd5140227bc2428a089bab12f425f8dd51a0a337295bc443256d54ce154866f0a4a1ac429793472422499408f54cb87e2187c36286fca94b0a3414782a104a9347e2f084c305fa347a2eec7290e3617742ec966f0d59393e0e881bf1c9d4efea6589c2a6df199c9df428b853e4dbca52828b0e2e54cab38c4970fe159be327864709ed59b67458d9eacd739ec12b56698eea4d8aa10c7370b3e5082b33c66d0d5959963a185f0acc7018c08f423d82f6128c11e566189321e32ad6c7912b59597e8c0811aacbb144432d405980ba0162b2dc5610ab613da0a4c48f029151fe09a86d528fd596609a86d508ea0fbc1665657a1da0e7487e4091812216440f75655814e06049bd8371179b02f43848bcd0ef9594e0598022a7630a849d8565185be4de2b27d4e103c624d427b52eb85a205dc10c92ea9bc304a40bf8de080970214025564d8a22187c352825f0cb10006000800901d150de01881c7286e1ec26decdbd067d592e36486faa66f122c2e593369bf305fc6fc5649887a53d2988c49726212236015888cab07009c0354ef18a62560a00bc0171de1538600b94e0917f005c45f414f802e053aaecc0172bb157c600b95f08ce3005c33855fb802e57eaac8c0172b21565e00b9596aad3005cab445b7802e16daad1c0172b4556f600b95bc8ab3005c2ac4557802e155aa89c0172a25537600b94dc8f27005c3c94d25802e34928c1c017230549de00b9276a773005c9dc45d3802e174a0f3c01703cd22b600b88aca47f005c91f409d802e02728c0c0172301461600b91848047005c01144f7802e13da812c411273138de2a58e369e5b409479656478ac619b472b416d82d605b2b13c73b2c4d507614c941ca52f122c94b51b98e7646e2a34c5cd28d14a0e17f9282820b1d540824dc3806e370a438c18510e150f6018943c82e70a8c0b954e58e8e53926b7c5351add15ae313856a9b030a946c055cd8a025732b22c0872c2d363e0ff8d8e80df04bc03755898cd25622a63c747298d1ece1ac87b2a5b7005c00a92daa71312e49c4540b8e76502a376c4970dd911760fa845c9a0b127c68251578826455ab21ce112c8306043be8781245a1fac4588709061158fe2d192c6ac7b069449349b18e9a26c2b1dc7b9124d58e63f687831c2158de0bf9248ac6b1b249295633873a3dfa71ec0fd051d056e30c8e3d02b558c610f83caab57152c2f843e981fe0fa2a03c73b2b55435e0539406a06340c40df90d6ac5f40b40df90caac5b0604a7d562b8532152c92f5629891245baabcc1812af1589e16b87be90330dc440c56258d921bf2b11c7ef1b9d588624c9378ac3f1d648ff561d8322063c961561b8bb6086ab0cc741280d50762a5941ca6df1c8438c936f05993aae39f8eaaa9631784a584d718b1e35c2a0ec185156f172c92f4889956e22228fcce7323f248d288dc5230a0206fc2a94fb19f62446cab0941cac0700dc03a5601812a480c019940eabef126c39555e38912128424a8d16ab9f0b745ce55c782fe05f40bd894488e711e423986c9096556765e782e3134d497e3a2925eab17143c2de5587a19a07dc82f55718f0255c2abbc4910e55357e3a88d5eaae31fac180555383e608baa44c667291153ce3a494f2aa67057c8ff54f185c64a92a6fc73f098d525636592aea1ff04a424690ef85be04ea4fec9fd21de43941cc90fea5f74bec03548638cc2218c8b7548b8b9a46ea422c74122de580c422548987a24efaa43c3a907954cde40e87e306e2554c99b52cd85ba4b3288ad4df10a13fa68b88fed07f644521fac3f51fd138861718e20a18f0b8c9bc4ed19da2) (q (ReplayFast.packedGroup 6 0xc548c440d981b2570a991c5812645069e0e281a6a30751648c1574f98b6317431a8c50ad8312745065127a7ce5cd4500424d930a2bd2096c12d04993f2620496c09d973f248938eca9f93447489184191fd52fae7e48fc507f642ba3b9c77317d60a5c63a574d854248d2b60c40f2d815d2e7498c5a9f930fdc2088fc8ae932f6c5cb82e313595d1e6468c57093a31c2ba2cc5d09362712ba1c7f3064d5d0651f8b0317195cfe2778019242110de99d8436ae7b3bac8584a579566295c53a424d802a0934167573b81ae05dab9cd70715161fc4537424984920b2ab9bc44119b9533e4b68a9105c629ba536c0ef023925a65368968925b2e5c4968b8294db533c17182d514d925a64bd896912d55cd624f84a31a1d592e380964b0955189603d8624ae67312c2218c42849b078c12682ccab9f573c5bb5671ace25cc6ace8b9098470b54611572f89263172b96c0152ad21a9495756d1aad25b4227ac66109e94f9e26293e72e594a464d08b8b05c62ea2595d29116555cb60a58493092a27d2873c74721cd445639c911509995cae24b849118ed366e1f480ff1b360482b94c66d20151306260873292fb2b944be8ad8aab71d2c36596d10dfe096caad9288ae4f1d2c37f5725811e0e42b91c61f04c95c860be8308ae3f186c9d44b038532249a4c2c98505c62c0ab8ece8b1e5d25f6171897cae371b2cb6855458d921cca2dbc5b72d0d2bf6aa281cb037a41324c0cafd05c62602b8cd53b1ecd5c5e0e381bb1e615c16b8281c9038e3dcab82d0a503963d4a81bd705039206ec81b57159e3606f47d343038e820c0ab5bc7212d6d5c4e07880ef00455c468158f54ae1f432c0e58f5cae1b48f40cd54f3838e06ec79c45b78b6e19aca79570b833a06cc91fc1d1247d5c2632585d2a5c70c54971566dacda372ab83ca911516126c4b65705a05206fc85257039ee2072c87e53f7a7ee25cab80c99f05c226ca169c2d305be26eab7fc3ef1f610b1616280d704ad0836167812d2bea0b2a055c0ab04195bf624d89daadf73d7cb7cc1cb21a15bde0cf8e32adeb0904b514ceb892a124c4bd49ff897a33ac66e848913dd12f64ff84bcade752ac4b7849112e552ae24a94aaade329ec5638a6712ea5bbe3a09502addb12342418c9ca6eb021c6014675a6ea56e427b43498cea0d22b75c2f902ed5ba600a80170df55b9e0fd81f720c15b9601c8da8941711f450556e180ba03fc1ab4f4badc23d2ab71c1f703f63d0a329c4e509e2194a1cbc08f2bf60e5ab61d6c32a255b860fa8f74adbf103c6bb55219942548454156dd94de53d454556db94de2c5c54556d9950e2a1421e8a8aadaf2a6ca7a8a70adab12acb2584b296cf372c2ae8d9e946f28dc493829916cd5b4e64e9379187d5b463a586fa8c4b186c3128264ad9f18a413156cd99ba1cac62856cb8ce64d62b64c16f1dd15b1e2d8811aad8b10ac39946d38da61b3cb2d56c38072047a34bc73d0d2d5b06893901aad7f021c1dd514587324512b5ec66d285d5aee394871b0d595a7e29695b88f5b0be439987ad2d3d5ae6396817108715ade2c98670ad6b568c35454e78936539ab59c0d32be95ac629d84f6ad5f1d549f642d1825a05dc06982d0ad5b4cec94356ab80b20d5255dc61b0cb2139433d488991122aeab54d493036145de91f9176ac17198cb05404984820122b53c4f1250d5a963a492f6ad470a849ac56a1a47e06dab4fc6cf09ed1306260867509ed0d261a4853aace32e445e78bc92ce22eb2764d3f11d915a7699d969ba5224a1ab4cc41b08324472893c4110826103489346738cee19cc27b56978b1a1ccab4ad1910d5d5a4e75c9120ad2313cc33d568f8d3a1a8c39945878b0e13daac0c16102de560408c443180ba10c2044c089016d4286850968f220a1a2487c568f8d0e1a3487d568da2e243dc20b8fdaa98732dca6189daad171d44b379689ab461aaa850d0a9214a1a148505687ad061c84a7953b78a6e4eda2dfd6790b7d026e041809aad0b11cc25556838c9a5a063a486faacff1c8438b86aaaceb59fcb3a89c2acff0b8416f89e4acfb29fc2208a76942b285416f82e112f559ee01d91ce849b093427b5679ab464752b3bc3bb079559d61728c4cace7045c087934ea8e7045c08781768843395c35785152b45054e429884f105e20f421084230e1a054c22c5417a8e6505a716c50b1c59574e283850b204146168c28434888b574c22255f58c4a094aaabcb3518ca555c5f655f38bea14a2236c46d02d9578616381f0826304c49d9c12d004510c621893b2aaf7042c088957aab77023c1ca55b38cfa56dc221849322c156c617d80fd02ed54ce154866f0e92402c356855b0ac2005c8ea85db2a65562e73d94daab0303bc07892da8da30e1c36895f307750a2e120828aaaf74d3c901552b8e9a129c26a51edaa560482685c42b08c2118c39980591a1547a68f4829923d955960c480ff023953f693b94afa5b6086aa49c05b00ae05da56bc0db0c562b5aa3ec1cb1aed475e1b5860523ad4b9628692e4a5d3142497451d38e7a0a5c2a593cd23a61a429e8c6bb05ba4f42456c8ad2b15157e28788ad0abd4fb633686b0a77f0d8421c53b9aaf6194a975c507032928de51b8927052a28ea024c04925d5016602480589de30124778515180924542595c049165539de0248e768bbf) (ReplayFast.packedGroup 6 0x3ce630281790132087c726810714b206740e89263260a330c0c495b12d513a1685a81cb1ea939363a88ef724de4bdcb854a5982f2181404c836d1457087c74541c191d21fc447941798c0a026410f822302f21d443578ef724de1ac497b866d023e45ec79781c10786062409080f514de289c4758a8705de060405284b91455070630287510d6219b433581c114b25b7451e8fe9299d296630287510d6219b43358a58945725b49c88129024e2a24b048a6083832964b6c41798132088c30285e502f20f0c0e09263260a0624ad88bf8838302647268f2f151e2a146e4843f150d05e604c82230c0a3ce47428179038253ccbce41c184462fe20bccf390c0a3a140e0809904465e849829263043e0efc0bc8a2b246a19dc52ccdc12f3128ae52c88e52de654fc2649187145505e68d291b302f22964b7984c910aa1e0451588e49d0b026411197a1260a498c10f8e8506da0efc19b8f2f111246948d9817914b25bcc52b844314fe28cc8738aa894574f5c9ff80a514553ce604c8223043e18142f28e4d1e5e545c1b683bf066e3ce4a559577154a29ec4798a2f24e64c3c7085577aaee110c53f54ab92e629d455794ab0e553ce654a8a9b14e20ddc4b74e4d83e63ce48658f5d219a40b429195151c995eb65458a6f12da5eb45444a99953629c44b78a992f5b120c395569fa69e0252ad0c9e918a20b5461346719da2568221bd69f09ee19c421b4e5b8a0e396c0cd57aba6760faa0f2c1e5012926f64de89bf08862702a8fc1e309ed349e1318d2704cd079604381e50b25190e6cf8642a9e753cc95f8a85151629bc4b682412a3d5e76bce8a3c9d0b2fe41388cc29ccb249c7428e64a47b48f40cb54d1a9f242c24e0c9c129a15e56ab9811eac2b006cbca4a17943228742cf8a168be71814bd1455d951e2a1c21f8a84885f10bcb4d428d8aba0a3218dc0ff098217cc394961506355ea624a9378af4f2aec39957a5807a544a218c4310775587e2218a74ab73061cb0f4a9781fe367cadc81b68c3b2a6c54b843d1529162e0c7858b2cde1872bd1c1a5045d5e860b1817102414c160b0930491cb239447b579f8a5a5aaabcecb0317155e6e5818ad8af2706ec79941e983d2086a732ce65124d4d769ae86d0ae7f54ec85840b381664d0aa91d7931f8a104c85c5519a9e6548a694c51325650a368d9834f1a5214d41464f39aa3207060e0973f1e7148ce2f092328383070c0e08f96ae7f07340e0904ca2830e6c8a0570fae1e52b60e494aca46702d410d4ae3a36605bc9198677051907b657184f683d7083c6aa8225051607b4b9f81eaaf330db41df83569aab083c6aa57978e663bc433d5795803204dca495491a92249fabc9c40f08223f42bc8c5110acd5e3eb2d858b8b16163c8e6578d81a6095aa17d42f0e921934a0c4643a3b210e231ec64309b618f2bc5d3f5243e1a2a0a4c5a10e6e0522bc4c2211d1552b60e38f96a7171a2c053938a8423021410894ac8c3b1a8434d9788886b1874378965c8867477c3b88433086a14dc8ec5029837a40a2bc4d1d50c365972083c27103623a2c0d981072b715e1e7a981fb1ec543ae73d91dc953b43ac54e5771878608baaf1ca0118e20b546194d19a9f60c2499f8d189417578c2498a0aa9a35dc460a82dd192545c6a6893b3059140f68848d9920793fa632697572d050fd68b88fe9081a0fd21fecfeb200a0ff4807568dad1a437a7e4cfc91d955e1620091129873328c61f82e313ad30c6625854b18912c166188c5d05aa27d24decc39137a2c1463b578399221204641578195220b8c4b6577f94e22c5c54d4c39987226f26b4c501037e148c6b4577daefa45641fd901eaefb0fe420990089f5f0fe42098faead6349dc10d81df0ce65ac2bbdcd0514015de627792932c355dde5c689a305c62edabbac2b714715dce20883f71fb15dc64e089d2ae77582425655fbabf611e232ac4e50ca9034e069973a86930d2404e4a138ea6284abb7c66f0d511aae396871f0d555db60ae9284871f446c1c7446d88da2caaa64d4c90c425bae06b80d32dd60942bb5c927147a152c5d2458da51a4b149fa45898b12163491d82ecad2f1d2435555458e9e5512a4bd4970c35446e2c496969ac7446c2808d62aed34bdcb504d3785ca0b7c5ce467589ca34da2f9c5f30ce94df6387937caecf1d24b445765ab4650ba4c0c98115d951ae1d9946b1ce15d8e3a986a8aec34a1c7d8575f8cee4d1abaec4ef09ce15a2badd11f2022106c8b25759892a124c4f257578e421c5c3544e2789e2389abaaca75156a0b8c4b94a0785c6301a4dec9bd140e0b5c4e45753aa764472ba8ca831942152c64f573593e2152c4f956b399c22a542a58cde9ccf13cc7335699a1f63f6c20c90f6ab2f30bca3acc2d0a962bba70bce170f0d39fe27f8e7ea32f22848cb94749cff39fc193553385f654ca8e9c66723a5529616f937a9bc3120c6f0530181fa5292914c6c524514ade24c9734a503104cb4c4d6f82e25aca456c583115912fe24c84be917f005445f46cfab22565a124c6cf04911b460bf92808bb3176436840e58c420392366c73f256d18a60189300858b18a4162405d80ba35ba037c6cd00dd570e00a84f6a47f067491f53f9862a4fe20a1c17b02854c5639e9314a8a31414a28489f8912227a319c73d0c65516624c9426a313)))) (q (q (ReplayFast.packedGroup 6 0x39da8a2d2350e3247fa5e9cbd3124d3d167a281af1ef134de1cf914492fb34dc4be54c1ada6275cb768c9aa94354b4bd64a0f9ce6086c91994c0930b1a34a5042e1930a0b8416f8a0eafe72e643958bd6afe345b40fb907a8db7179c36d57ef958a2a6c2cf8ac8afdb23b447a859f11f15c062fb95f4a9cf1ce426754bfa9ce52fab19cf832c663de27fec39f07363ff269bcd372e015d1eba3972b090f31442439746af9f18d4a7555f5af9e57d2bf5c2ab045d5f764e989cf0882272a05bc081016d49d61019274a027404c493510786220c4c88356d98a425352490c921124d33ae67596d91591597e038965e8bbf005cad185dea9c31bcc37785b50a2a5b2cabb862129c14ece91f81b8897f5f745cb42c5897e0b122e1c2c90b864ecabf4c11300720434b4f4e1f824e0b025dbca371c3d248649184411241086610c8bc917b612745d8421984322eb42498bb68433124424b8bce8113086404450fb9e36072c7ef4f219f5a06f479050f1a1f643c42038fda88a7114c13357e78ea61ac2be8c1c703923e6ab74c36b023d10862fd8420ad6f28e452682d7147558563bb800900d5535628094d50aa5056e0fa815a91bf3704b0a44bf897e237aa35c36128d5593e02b97d0aa8b1d4c9f6530d85ee55120f4c73b261902b605681e88b0f063c2c3404985f6012255dc7191575137625c84dca69b05ec9a64dbd862636f2b0ec7292d6d3b26b0e964e94171d24b7445b7802a16da3e3c2911d910b163e38a0b05895f962e385c90f3d5f8e5618483158d42e68bc90b893070b4c4c1553184060262129d2cb039654c206bc25304a2035c93d57e18e9a129cb1257df80e601c401157398e325ce2beec18312315c76b8e836cafb70f2cbeac35f077553be24c92e6a80b4e6484e4f9f830650127cacf951f3d52d61b683bd06ad434686a90c90d0a43422f5c73d0bd533c614c8297125524de069824e91bf52d467848d7a9de235c49b82d511bd4b1e0bd92c6a64f4c9cbe9549fa93e2712245d7d509162752becc443087e339abebd1f50fd959deb3b83ccab9f1dc413795cea1eb0fec20990f4afab12342518c868917122c4e657d38312046a5bfc189281d201e5bf8807172545368079161080e4532bdec01506b25ef41e557d1843206c2b3bc3592ced5f3e17c824eaf9b32e42a58cba8c7718ec0ca5615802a576674695d896df198c5b74d17ac2a4842592c2d5164933c6678848d1a2d59a6b34825097a711045e9406180c2008abe5c7ef2c595f26387931299d733ac89357c782fe133a392cacf158e126c4bc44c78e4a131abe2c3eb1f611a4e39f8692890b12144eb8c970912326a242c485196a12344ed4485890a127c4ee5745859221aab5ac7532d695cde670973719b128265bc8b8b05aa26824ffc4bd141227fa611d72b2e8929de9b78a76940f11fc24c89dc90d721ac6118a07056a0b7443557c39892334417189e0af830cdc34557bf9f4606f482a4f41839606fc7a04f19837e3c62ae7ce8b036214cc02b83baa8971cac51d5283a506573ca2557bd8776594e0579652af7740cc0de8f66af73034c73b568d87ea5a3271ece3d0565538691f94e096d32da43dc8a3c876f11441db406f80de093abdbcb3f129e32ec3dc8bf4af6b3ccc0df8f80aef706f47a24d5b881e35846ad572f84ca562c7d8570387760f228e1c523238553f64d38bad091a2f1a9a0c6c926810d2639183489f2348cc1164f89a95e08b27a7d7031dd643827a3cf911e9e3dc47a3823f1f112a86a7e84a1093e2a82a7ec97b093a25ba611cc2318993e567ca8f7b07fe3e129fbd723045947ae10d822c9107220ca7d5127a7ee2aba4ffc4bd2ef627fa6dccb910e562f22313cc7114020b8c68742cb9cf6536c16582c90c4e36e26edc54b0bd928362a591ea941327fc242849f1411121e248972e858b28342438a088493376c16242478492091ca7e414ba24e052abd9d2330795410e7c281bd20854b7e96f81b0af63060c9c242c583665aa4162923e907f0bd441f4e6b8b9639aa441c8830bd95ebea6d8d6d24e15e6e5c8891f17965e6618c962caf03238c50f966112c95ce639087290e5a1302addc5852b755baeb758252ae4748cc3b8826eab17562ca2e5707a9b65c8c1f8555daf362842726c2412dea1c841654c2b98ae30ac4f745ab9c9a16aaa7fca3912ca0b5451d52cbaaba4b2c80484031fdd295eaf884788ee71dcc52b42d385a653fc4e24d2b808a148c69541a7840a069ab6cc4a112e9547ea679738a5a329c454d8aa112de2a5417192d0a4834f9c9208cf082f317fc0bc4ea18e7e3a845d3c73f0d1d07b65d3951f03d95b3e05293dead7f16943205675870e12aab05c09d0df501868c08060aaef19cc91a554fa6c229da529ca6f151e294c548896d2c162a12a9fca6f299e5c1caa75515892a4dc2a79d581043507b65d381ec930359d44c043b7876e05daa6bc36f04dd4bc697890db0dc6434a7a5d6e31e9552b688d91dca42b5b3c69351ab8aee396a873c0812d7d3e66792841b1f313ce6a6b89189c9b48541924a598e7e46aa0bcca5902f2181404c821f044639348738f3917f25e7407e926302420624a568a6f12da2a1454592d12f02523e9c39524a0ef38cc83b87bca1cf05e404c821f1d1618140f98f391eba433485890bb00565454b87948f032d) (ReplayFast.packedGroup 6 0x37cc70dcc4f077a30fa6f9c17b1812029c05e877d0f06205c41e88810d1645bc98a833718a60fa46174deb878630fa6b8c3c313ad35966b294cd138935961718df29aab49bc77b976883d707f4107884d03d635546b8945702725a949d74d29841e07f40484ced801237aa2afc41b25d10da60e380ec81cf103409e80e686c705e42b641f58a1600a40e3819881c70a84949409786c655d2047c08f204e025c0dd81bd037e42047a8909923ae07cc84981150aaa3f04812908a812f038c3d487fb03ea422ca98909b0a0e0da401c8fc10066025c7a8436983ea422ca98909b01c61ea43fd91bf211e0e6c6dd41f583ea4234100c35926ed07d68c9909906d24facc0e8f5081c707d484c91932116038ca1e41f58402038e84281fb03ea426c071905886d307ccb3d905903ee4ef484d42018a02386c6ec92091ea255ec7e040e384020262025c0330095025e6db9092811f023c101909b06d23d44014850703e6025c8d887a10335025e04780972132038c107905903e60814450908f044e604cb65436981c6025c84c808f043e4c2c1b592d90ad9023e04b909906d2023c8eb8f50811f038c10790591c36063410a8097213214bc1b4855f213607dc2d88213011e33b4694908b1aca020c049981299db025c3029098811f025c84c86051c3606340718215012e426429783690abe426c107905903ee08140478589211e22843da87fb3011023e0718213012e42641b485b11c36063410a852f0abe426c6b286a70d3e083c82c81f7040a33b4289908b011e423c45091f120fd359670d8d6502ed33b61b480972132386c071821524761a9c34f818d0a5e157c84d820f20b207dc10295f119da1ed445094ad211d33b604b90990ff633b48479809a0fe5b2e8c9908a99db386ca56455f8bf6143cc048cec86d3038c107905906d23d4484081c72d950da604b909901c6083c82c80530abe00cc84d807503ee0da484598152a75157e04b9099261614bc2fd8ced045e157c08256cba10a098c0fa8a10812f038c10790592d96025c7a89817303a4232c0bc0971ea2072c071820f20b208146ec87a12362228484785011d1e426c2bb81d7000e520a747c0871b05025e70d8e8f302e00cc04b581784c6038c10790591d1e42040e48a112d9707d48424e8f81c60874029820f031a3a3c84081c90066421413185c329fd3a3e029810f022e368c70d80732d3d153628081cb1d1e3762071c09903e6605c84c85011d164234c0e8f51268e508c29b98191f8200b40cd8e8b211a605c84c809903e660747a8818d268e1394a1184ef2d96424c152822d0bca14dcc0c8fc1005a54c484d85210a021e843d487a50f4646c48da878b0ff6484c8ce854d3042001c00481fd210a41640718577300a0b742d458219d1642340298521068210fc7158dc32115607e2808e8f24116076280981b8396011ca415819822a4d62c0bd819213614bc0d992d90c0a34a4176908b109a41640fb9813302e54eac09cfc130264e62c0cc52f0366080c2fd8ced0abe04141124ffd86ca3ff22dfc18d040608a410a85beb02f0e6c113908e812f59cc04b581587364864043908eb0271044849581192ca0b8c51d53298d8e4daa8a0d14122bd4936994924c8fb746c43ed580f82f208b2b18c26f2c61601e0fe91eaa8331c64a0c57c5802a601ab41c6f50de219346c68566ab230054ac896828207040cbe2523d808a06f4a414abf957e550a80cc5072479283e507826e9ffb144c6a04fed8b9a13727f3d0191ffa3fb41ce8fe69093212419445578aae5d5a218c16f086147f6bf391fd2b454c5e09493169657118459544d589aa1d5c1e4580d86e21df440b9324a8ab0dc49924759830e1d64a2a580b8e6e167c9fa56278fde589a9c7d80b0e864e3ac05cac50e7a2b1ac04d3230b7d601eac89680b00b15dc0ec5803ad76510a533cac914ce25d43ebc7d71b9d538ea7194688c77142c31d53b98a224ee2c00d73f22fb07cc04c5127a2fa42cc86283f7219133ae6759126afff461c05d57a5823e0624bd2482d8a5a0d7c41657fd882e0e7c19157eba50e4a2c06a811ca90700a4a4156ed8026006c03a549f8bfe080cbf5448b8916527aaa7c27f03654f665448a85091225b2044c08902ed05060bd8140a2d3553c5284a9d94fa4dc45624a17953a285a55fd16914ce2a9451793e3157d45a658b8a5f144a29cc9ec8a788b1f20841ef41ef8b1e07ba172c39d22190b861708c9305ca274a7a4d6ed22d119ee7a48f8b1e4e145c7d1442b885614d4311867aaff72f2c5e7859f17594e7e71393a89c9f4de45c6461d8c3a5b5a536c72705f21c7c17b97fb1c9d03e607c8a6c97d74e7c0a0470d8e1a1a421adcbeb06b55d7e143975f26b15fee37d89bcaff31b2cbfbc74d0df55fd6357900b0cb55f8eb2e86f123995f46543843f151d0366a0880d912fd500677883549b97372ca008356ac17005428d960a9f2b071c7ca55e1afc625e2237d2b90d2d05b60e481c71f01023e047846f02d90236046816d0b1e57827bcc1cb1ef1412e7d9904b080a40fabe6d7cd1509476e709921095cb56dc57241238a1a048a568cad123b55eb60c6805f00455bee51d92a5148d2d9673d8b6509595bb60fb90748663146419856d3afa25bea237c46f0729384e2728e1288e31b242384475896611d2161c0d30586)) (q (ReplayFast.packedGroup 6 0x3efc6158397011d16266d0858920424c8c2df45898a5e16546168e8b26863fdc00c8105031a139c28981f11fe63efc0fb85890ada33d45bc458996f63cac61486dc831b14bc0d982a90acd041629781b304ee063439185890ace041411645898a263fcc2ca95d316f63cac0148588831b1654ae98b7b1e5600a46d0818d0a263fcc2c4c5890ffa1eac7f181fb0db930b62ca8b7b1e5608141078fbf0aee00a4ae981f718590636297818d0ace15a4369923a985b066c92181d4985709dc6d58e61003639dc353860325650e5e15b8fe2811336842b88577072e02247df4c29a042574c612901f00521ea43fd83650b1340546d08ff320fe0c9c30290031f623f242c49478984b1c9cc0d4be3838e520a38fcc250e3e1c9c0398be32a7530961b38ff297c70e6c99090028b7f17ec287852f0b7e4aea5bdcb7b0aaa3fca5bdc60527d20dac75396ed202a2dec1b58bb7806655d25bdc3211fee0fa4943900d2ac21f12591cfb51646140491e4b23aa624084393c1fb1fc51c7ea98902080df1dd4b34936300dd1aae92a83cc8a9f153c85c90d48a9f153c86284032165153e8bc83ff215d0bee2ed932885d71d4435641d19d3a181417587270e3e50e40f982030df62c8c2a78d3d05f608e40e8811500fe356c9cc42fb85f20bec17b8ce50d56098cb5b8bb6964750e4536c20305d61c7c39686a900fe55cc1e1835914da5ae444442eb96462f8c0e8943903e630945bd867d25da34f4175923d1aa2148ca6a4c25af422c8e0b8872d0072045459193d3277e55d25f1c2fd05ee2f8c3528c25045a1cb40bc9599066130965f186a50072025cb5c8b2297c700e45f180972d722dec5914be3af422dee17d917b03a2067439682f704be38f2591c2f705fa08b49ca80150e4e1cb401c807f240600648f380872b320f0cafd81d1111212ac4ff81bb1c692c1697890a921461b7c85349838562260a577ce4f1761260e05a822c90df0054947951290c7183c6de4827aef6408a38ac577104e3b62339c1b709e25e322dbc9350ce50fae1f883eb25325bb4a0744c78e421c6491f954e84f71c6413d95f4895306f482b42d3a43e4c5215cc43d07a211f40a992d6851335945828b7b137616dc17882d5057230bc16984a905220a845778be30cc60a2462784bb130630b4acb873d0b964c548dd887b0d86224462a869713623a4a144c9bb0b6e0b5461f89bb0b6e0b5415c8c2f077a0a22254c2d31aca2c142548701137616dc16a82b9098d12a64dd85b70e2a12a46b28b052b420b4c4dd85b705aa0ae46178c2d0e7a21bcad389b118a6315443185cb1c3521be616862d137616dc16a893b057230bcacb886e895312a44c1c9bb0b6e1c5616a8deb137616dc16a8714895326ec2db82d5057230bc5f186631aca2c14ad0862d05a630b461f95970e7a0bc49038c5713620ef462a8c4f096e1b0c25445b796f6359458285b7185e260c157942e9307260c6b28b0516f616dc61782af002a16ec2da97649267080c4f645b7981224cc2db8c2d0e8a359458289831832080c5918be30cc60a54b1687e9112230a49818691184a18b41de87012b3630aa614c5b728e92c8e33e85b72b2e30248428c19181224cc2db8c2d137605f49818c25077a558c6158ebd185116de6048d65160a2dec4c185b90b6e30bc3a08933137605f410f8aef16460a64b1c83088b6f0abc82c85b690c70bc4244886293db1934be29686937726ec46d48638d8612dc43149bb938a42046169027185e37cc4f78fc11aca2c1484589b113da12dc4dd86c3211a2f8c1778b7b0542569c4f584dd15dd42363a282ef052a198ca0d962ca11727148408c2d204e30bc6f989ef1f8206042ca94f7210b0a64577502796f635945828983002a409c2dd85b5293e5d92813c9c5210a35945828b7b204e50ba842cd65160a2dec3268983002a422cab79419210a5a1a845c7490c9a16ec2da949f2d1142064e28b7b1aca2c144c185b9210227cc32696812ade4164a0c967f210b11ecbb182910e5630aa840c983138a06045bd8741043e2634577829906121fb43f289d710ae48b41df83c313ce30acad493fd1c6611045f1819d2b3e27aa82cc0150c9a5b42813c9c5030214f41488b7b1aca2c14a4f9027185a497c7e08c2b079a56446f9502796f6527c4e281810a7a0a446b28b0513065cb4617874106121fa43f682a11122215c4db86630d2218b46b88701185611ec2664fc18b963d464f38e87877a275a6f9cc2f0bca06146b28b0513062bbcacb8299283a3af439589e713d6275c23d820317ba4f1a5bdcb8d13460b545bd471585720a2461742b985a60ae45c68d651fd22c12169c20313050ae64c18d65160a2e343268c3f04065f12144c2d3185624ec4c189c51812087c5978289189e0efc61f428982fe1744052873f05e212d405e82890efa1e0415c881710aa1c549398ded0cbe0cdc9e98e8685a737cc316867d2b2e30b461588c71aca2c144c182d31276080c380847b24ae34b42e385c90a061db431795a09be719f4acb8c2d127621be6158e932b19131e23d89c51aca2c1426384a71be5131e577847b185e568449d89c51812049c46382d318563a4c366873f10aa48943c0887d01c2037c26393ff0142028c627875f187e21bc1df8c2d2b2e376cac692570b8e49126f9c93b18aa56845778deb185a) (q (ReplayFast.packedGroup 6 0x20ac02380e9018600a418a92a11f763f7c03e8dc5248d03a6010917509ca0cd402285950a0e01fc7fa803b1b5e20ac2ba80e9083a367c04c81f3067206f40cc8fb2867300a40cb80950f4201dc00c8085236246d47dd81d70ece08140dc8fb281d3011c014882b250e4024bbe860f083e35443d084eb1fbd01fe6d7957325e607449f5833506b2139474680991b825fa40f986af1a364a1c03f91331f0e42f430783f900520e0203fc0e9008e01fa074cf610d124a1c6818f9280ff3584a06902f1bba48449709630808b36bc03f9165008a4044ab993eb06b23e5c89a8047281a5fa4865404581d236bc8b2803b0a0e20ac18a802d11261e848da8045229e46649bb93eb066a139c1ac8f97226a011c19c875f00fa0dd48398d99109a413219ccf970186031494383f11ac242446cf904d109a59aa022c82b07c6101c1bc804481d307ec87c40458c1e031c016831511264b8c3d0851d10421d7c1f0803f083a0ce489a835906a90086415839d22ba20ac1ce839b224a4fac7cd882b073a0e6c892802125da45ac2ca80e90a0e48f48288201226e19048aa83f90089190601d919909ca13a49458d9f033337040db40e983e659ec7a4404590560e741cd912500424bb48b5860f0052011c20f8d510f4213ac87e402190560e6c1ce91250076405c9bb93eb23320d647cd8519226e45ac20980e922aa20ac1ce802d1ab6141c68a90951f3600840048045008e5114828913724622de2010c82b073a141c7cd802d1ab6345484a80db0c560e6c892803b0b2a06645bc81c71e7606f413b82572542595c15a802120ea1f6c3b296430a2d0666283802d1df23bec2ba81990f4e21d4320863d0c1a182c3418095013202140f9907520323596a4585169ab720ac1ce86e121f9345606286111a2935468da8821067a0dc41ee47db835e1f6c1744d3d81ba598a68dcdc927a6506425940e9818e009c20f8e1701d130be1fc952e905720ac8878c2f1ffe450c208809903e64e648874d1999e63a3477f8e0708c233d40b084d3079a0f1c2eb96c5077533d607f934f2c0133ce26886f5096533962fb83cc985f1414614809924063e2c0f98077010a00a4838923d0aee412461780472262066c3d091b11d02075a0ecd1b1056a0762415c03b26ee46649f5835909ca13e427485191f1644c4415914a985f3aec617482b808e3aec4158fff185f02640f98be32fd24302415cd612092370404c8e8d03e6498489f92871b3e06da1f1c5030c1e101c1f1882b10421eac44296bf112511b63d4802d1a3505ae0b5846c8e5b1ca43964c2d83a25b92615c505288d283e27f8e188913122498b42f9816a283a168c2f905a110be0af842e98530744abd46f98e9a1be213dc72904f5015e02b8e3e88631ca421840af815e564a612c315220d02b62ed80ac96f706147cf41e583ca026255dc7ff1a31091e00a96b08323064412345ab8a0a16aa0f6c01503d9083617c820c88db0574236472d8e5a2aea217c16f085d0ff61fa83fc96f3071cb7c458b8a22162a240c6b90902115237cc6c90df12c8e01e918a90db604452645df8e92177cbb3482d855a08b23fbc7f70e7e1d0462347f799961d1c6254727a482052a2dfc5bf0e8a1cec67945bf98b21cdc62e4589a8564f5a2a6d1572299130e9378ef70b250ade493829716e10416a3c845f09e63692044d5312042130c7f9808916f63cac082854d01122dec795810509863fcc2c4953120420e6c8018fe30b7e07ec007943d105a1ea4a408ff681134054a98902109863fcc044901f056e3f4435781c90d1a2b2c393839b073e167c801901b159e021c60182672fee404a393c2b71fa207242618ff32a62153481042b79b420adc795871face647ea2dfd53120423f8c0fd901509863fcca7c8eeb07363ec47e492a120060b2c6c48fbf011e0994bba42b7a02a54c481084c31fe6072c15b87271fee3754a7c8eeb201a0e6c7e48d952005162626180311fe504160de81c71f6a04147e8454d8e4e53e2261c4c306ca5184261c1f127d63caa15bc4fb184907c680f850103e2080c81082b7065a0d646128ff6856f07c4101902103e637643d091b103fa3efc2bb8fe3164600ec27284c3056e54e413281b31cc2081477e42b789d20ada261c4e91fc607f47df8203204207cc01d8267056f025403b801d300a0ad415b8255011d07c601d8089264259ec9de90031f7e40840fb8dd90f4246c4aee40898bfe408404481f11f7d02262ff902101123cac2f28605203e2c8caf68ff70e4e15320f8c0891e561794302901f164607dc2a68ff7031b28ac04c4089831a07c402a8ff706ce02220f8c1f11fee02241b381f11fee580c04443978066563a0f8c361031b4ed40448bb71fed02267f9803116f6407c28085e50112386443687ab28de07cc0c6408996f6407c0df8fb500a6368c7f98b7b203e07c46dd87f7242606fc7da805303923f442f280310a02005438f820303e6087c81085ab243a06c480180fd022e01cc1df808883e32dec80f81bf1f6a014c6d18b7b203e06fc7da8ff30e3e080c10f9021268e0e6c2779003077e483a0c6c71f0985041608286050b7d041629793430366006413b808f020a40842fd8d8f0b120e5c7df41058a5e06cc13b808f268600647f186050b12063408282b709ce07c47df45bf8b120ad46d0820f042a) (ReplayFast.packedGroup 6 0x394c35647d98cde0aa4175822e834f069c7ef44ed830213b23e1c59f1f391eee6188a6e8f2f01ec088928e8e3f01ec38f47658a02470a386c17b02fa24ea349c6490ca213da136c17d05de1aec3ec84a11d8a4b3c13687968d070e7c225467b814e02944c78b2529a5190e20784110111190603d8ef48b4b0fdc6bb44dd8c0a3ff2048c0911fa6069c8c98fde834f069c78d80290a7a43ec0488fd32a623f8401d92a11f7207dca3793770f521ddc0d38f1b005214f487d80911fa60d6426e41a781224fac7e9409181223c6c0d380532a623f842d281f701823ee22d2d53b01223c6c0d380532a623f8400a839b2bb23f5a293c5050736350c450432580a621620d3cfa701223c6c18895311fc2069c7ea804d0a4e0c947ef81bf006615341cf839b25423f747eb8fb903ee50f477587a1236a51c4082834107a63f622a6c1bf04690c967d381a71faa024478d83250fe646d4293804d068210741b586052dda3a9c7ed928719b63f62192c0312a623f8428283250c520e7c1cd8fdd1fae3f6c0829772834f02441cb8f1a81231534048806321f608d2048d5311fc216940fb8fb903e615347ef85050736168c7eb8d290122069c7d345a58a9a018c87d85a51fb515362a680988c7b01ecb8f460b882a02222a6c1f300c63f6c2d281c72e2a15347e145a5aa623f84a7c8dd5073e0e6c7ec8fdd020a3f5a2a6c52f177607cc1908ee5273113ae3e18a0e89bb48347ea446daf464fa220fc21526850bf656d8b8b05be268217bcc5118ee167c6394171891a20620b1c07b00765a7a03dc17102c61c0c03d4171807601ea0b1c07b06ca0d9c0b8816305fa0bdca1c811b14da08b220cc6630d2507461308a3680f7074403d44018a5e52421f1c7452e410f861d9920e87571104ab343818a962a421bac0c715a10d562b58fb0867344843709122866b15348ab84190802454a178c17d1bcd0a7676592811f92105c8b0427dad32104c2069100847309f4b544237a6321eea0f8c877245a1f2c90b41eb8e7a56aa0d7c7050e19056e3a5964a80fb0a24b6b404589ee02748a886fe804301fc012882b0736011401c8fef02b6008489590e3223e141c0cd87a5242615d4adf86e10f4e21d473e8e790826471431e860d0c161a0c04c81fd23760bc48344021808a20ac1cd815b00fa20ac1cd804500fe00e47f780331f0215d401081c7037a42d481f90e304b607ac843950b20d10086415839b0a0e011403f802500723fbc0198f8100fa066c0d787a90f16008488b8df5223d0086415839b0042011403f80390066004c0128fef1f02141c0cd87a90f4a484c3bb87a1236e08dc0f880072b0508de70384d3281d06be00480c5210e096c11b90b480fb0114415839b00fa056e0fd90e280fb20ac1cd804500fe00e47f7857502b6421c084906900fa1174871415b80fe0094283882b07360114009819b0f4246c4a2782b5035e41a4084c1fd013103a6746917280ff20ac1cd8045021201fc89580e921c6141c08492a120d201f411c857523f63a340418081185251cc7f7911f005a11740cd90870f421ea431091b10f16075cc028e09040a0ad488b825704e20fba084c1f7254241a2074c82b073601147c0802900fe44ac01085070aea066c3d087a5236246d48db921302123fbc746917304ba438c8439203010a03a4834815b222d0426283882b073601147c0802903361e9490987a100fe44ac010829d0a0e3e04014819b0f4a484c3d4878b0f4246dc8da91b128ca031c084429da36e46d48d8882b0736011403f912b0042141c88f83fb0213445c074ccf3047215d404a8e8d00ee020c0428e071dfe07c4834841d08c2134c0eb969f040a0424216917722161d9c81f407f813220ac1cd804500fe3fbc0f9802101d23e0444987a12362025403b808520d2601415a87a524261ea43c591b70472141c0f884d32d3e447c23691f3222e031484383ef28ba10b46cf41f18aea12cc25586d9089e16a41c285e5290d03a67f780e90826447a074cfef0c5a03a43078611222e421c76b91fb013241a403b81f311261e848d89805056a517493882a104cd03a60168ea321c501fe415839b008a15d411c8c292fd20264901911f1f0242d40f98077010a07d434481c720d21e843d391b10fa6075c14e820505fe603a034c02d1c5a5114b0a87a8808b36bc283882b0aea165402293eb1f4603a49bb8359247a44ec82a804717c6520c86c8dc1276e0cd48ba84e500fe01a432181f125164562074c1f32cf65fc203fcdaf1f4600ec0de92a120aa41ec6e08be5220a01f422e808e80d336bc7d1803b037a4a8482a907b220a37045f2815b011d01169f5882b00420114074820106720d5444987a524261e9c43a84130b2a141c03f803b1b5e15d41ba86e1238a56fc26f860d0c16224c3d38875082618f434186890fbe1ea43bb878b0f4246d40168001012a02141c080691aa6353ca45867a87033a7c74d8d6520d90bc62e6851680d3520c0348341067e0eac98184dd05e20ba21bac8930f521e2c01d90e91ee643cc02391f323325034a4192a1018a4294a9682cb1cc2420a1aac1f303ee07ecb3d9060867300b4236833909d6107c87443398826141c063860f08da0f8444988210b4a221461740e9840216542838021008a01fc07493eb1e4d03a62ca85070042011403f8ff50076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c0f9888b0f56224a36fcd5d236a54c474181f51cea211c73186df005e12ec25b84b51aea36b472e83b319f233dc37c8cfc9b5b12ec25c80470686137c8f0402f83ea54c46ae802f1d0639d46998dad108e237c7314847873a211a6d6c02f03ea39d46ae8849881639ba017c1f51aba3abc0fa953110923c046a5802f1b2200c445482271d6d00bea9881f51e0200bc45488df1d6d212642480312a623574442c55f1de521260188dac8abf14241cf88492bad07d604c81f31aba157c73781f51aea104c25c84b511261ea441c844687f3021c0428eba83eb0fe4a98855f1d06357425d84b7185204149018e171a66398c03b8e230aea07d41c243f99aba54c42af8e831cd20fe430795db104222148e28e409a6b348c6ce8d7f1d520e6c001455f8abe34d46a3802b2a623bcc6ae93071d9a041404c8eb303e60e6ca9d4e39805600bc6914d359aba103c2af95311c72355c69a8d5d0a12103c744855f1c7234e425d84b51a7e089c1d983e109de5b84be98cf89c73103c71c4e89897612e425a8447106620dc8da87f91d11157e6ae855f1df2106c77ecc291b153be6a98855f1de635746148d8b005e4c1c4548ecd0f8b0414759455f9852157c6ae840f2a6236743e28d7f1a6b3a744058d348f8b357420780150066021ca3581051af236148c284450f8a0dac6cb455f9aba103c25c84b52786157a77ac41b1c7312e425a93c31c7122a674e880b115107d68f281f48b4f169c6bd43f99cde0fe47344ef1897612e49554445897212d4342844528cd281625d84b9096a011c502833c9b5b357420784b9096a4f0c6d64ee1897212d42234ed986b20d7c73e4ec7896a3b141de8cdc9d8b12ec66a4ebb9bc615fc7314eaf881e57aa744c4e306791fd62848dad257a1fd426f919e9cb346bca334dbb985255926aecd5d2a623c5a6aecd5d1d1239643d091b71d3a3b1c3d487fb1b7618a41cf8f05020a089c7d84ea9897612e4ae24e9d8736574272ccd5d1d12396436e4d5d9aba00a428391931e22072c74e87a11cb2065a74ed1931e2212ec8da8d1d04023aa26aecd5d1d3a4fac7444e9d9cb20dfc76380871d3a0e7c7829203020a022477086dd080a1e8441095c89d3b3964a9d437f897612dc2ba839b06fe46dc3f98dba9cb307ec72c4d37a03217e2172cd3705ca448274dd1412239116640b883d07621c3c22c4e91a4d64f4c0c487531a16570211bc23711612d668818e9120f11606b5d8581002e53a25abc09121ea43c213ec27d01212d4e8ee84ef23ba5a446d44b51801e0064b2f4b4fac5a526c3454b45873622847de4b3f830255f2598d25504592c4600a92db03ba46040bb4ad3823a03ec6d1499181fe4efc91346698c5a3aba175cea70cd20baa23fc47f167d0d76326835d285e50d4957866b2a51242601996c288ff11fc5c4890907862d4c0c1899116b21ce41df8b45169e125c9af499187862d4c23f856312120efc5a780a7145a2cc43a3899115a6080c7f48b1093232424a528990945b088c04c447f92122cfc516847f03063a7223fce9b166228b459f8b5712120f0c5a9873f077e17fc5a28b4f27fe1e0442a84cd08f611fc24b8b512c6a2d62751d17506d93a6e5168b3f1d363a761e18b529d373a6c5a2872b0932264274dc291145a3a6cadc8b30945b28b41164e9b9d362d5a5aac7071c9a3b24b7a4a2d945a49541558b10945b2d4c5888b551b7e2d645168497168928b65ab8a2d0a962424696859f16893a6e14c8a2c871f1ccc364838e9d031cdc9a84d659a9e359273cc973155e29d4afb8ab49cef2dec91b4e4fa73e17d49cf874b0c7901165ee853b00890ffe91f93b309ee49dc2c9433587fe0cd48038088857b049c15e43ff866a453404483ff20091aae2ff83c903fe1aac7c84cf58376072482946ab84461aaa03dc07b19e9346603d8d189c7f01ecb39423980f608e2022c07b008938f603d94729c6b01ecbc6467380f619ca437c07b10dd2cae03d8b2a9c4301ecb414d5580f6355270dc07b2801385e03d97e89beb01ecbd342c380f60b0a6f9c07b2fc524de03d89369bd701ecb4f4d1780f6345a6e2c07b2f710ede03d83b6886f01ec21b4dab80f65eaa6d4c07b295910be03d842e863701ec18d4da580f65e5a6d0c07b2d59366603d979e8b1701ec2c540d380f6034a6cac07b2d35363e03d911a871f01ec1c74d8d80f6525a260c07b0981362603d96aa9acb01ecb504d6180f65a3a6adc07b2d51342e03d8d0a9aa301ecb3c4d4f80f6524a02cc07b00b1353603d8ef09a8701ec73b4d2980f6353268dc07b27452ab603d8aac9a0f01ec9b94d0380f64d3a679c07b2675186e03d861a99b701ec98d4c3180f636a25f1c07b23492eee03d91e296f301ec6c64b2580f64972568c07b251d013e03d804e8f1301ec3c44a6d80f6475252cc07b2399032e03d80ca8e6701ec399417780f605da507c2152abd263e46d89f313ce29644f7482b80f65a723efc41121c11f6e6838d1318e6388450147d984ba46320c7c07b031e5e3a32dc2310c5a0374132460b882e182a06bc0d72585188600891ac8be71884154866f0be6402a310c7db25b21f64310865a8fb306943ec465b8fbe196a40cc03523191f7e28881a5055219bc72b822e8fb706943ed866f055208bcacc85251b62047a3edc66f055208bc3a892d92dea) (ReplayFast.packedGroup 6 0x13446854159800635e41d98d7f2a6236740a8d07f10163a72025c0031af21c4c25d815102b21c2c25c84b5197e329c4a883b3078235fc6608c992c7e0e6c57c82031b39011e00183971af1001625b84b9096a012c6c283f7008e111c002858f1065063e288852d0c7d012e0188047044e54c4756837f1db5002625c84b50011011e25c84b507ee111c25b84b9106620dc41087f909b60f72004d3c30c51000e25c8009031e011c001804b1a8a3b540e5888c8097012c1038003031e08fc19b836d0679081e00180471c72063c28491b50fe6081c27f8327104a362c20b8ee6840f000c0c78eed1b2e354c2d38efa809703448b98337005e187c94593d30e4250b40c7823f00060db412f82271a32498c23b4003831e012c0018c291b2d012e0239467236a219c40487ab0a4213fc0258031063e081c71f921a863f1a340e49278840f000c6148d6a80973bf4001c047031e00241038ecd1dda519c2228803082e203419d80030afe3bcc0258dee840f011c25d84b9096a104422384491d11011e0c7823f001239a473e94671012200c3d5880d07f2081c90181051aea398c2bf8de3008e34cc90c804b03e654dc69d4047847e063c73e9467100620341fc92031aea20243bc80470396560a103c23f1cde063c73e802f001239a430f8337096a39d4103836d1a66169c6ba84f9251650445d14207847e063c73e9467100620341fc91fa831f00bc18f861f040e063c2fd81f5802a34940fa84ef0a5619d426086ef0e6507d669285112b4a07d427b418f840e02640c7823f1d060cbc6ab8db11ba60c94778432f847e063c7418ea9064b20243d58324840f0c7c0c7823f06d654c46ab8e831d5220243d58207064b07cc36e4207847e3a0c75491b50fe6200c4068ef3040e0c94760857f1bee473c01c8d9d0a1a36da192c337005e4c843e480390dbe367218fc18f00120c920c7c23f0012063c18f8e690006237c756431f805e187c0c780150b2a144419b8e8d11be3b5c943961d27a5065e6bf81051b21063e0178511047e00240cb832f1cd234cc30f8ea91006203418f8e75020a398c2bf8de3031e516c32c86051c410c7e11f8ea9100620341fc8e6f001239a42ca847b0686169c1ce8d751cc60f6c017861f0a220cdc01c928b285a11ac52c945b002a2f7418f43439d8e10349018d74865f065c0048003065e351c26b8409073e3b1a197c0030a0a16540048ea9236a1fcc451839f07f63aa48da87f3008e00bc19d8db70686041469a964d286e38a20cbc53d065e065c1cd839f0a0a0f7a271c25f01d10f7e00483df09af35146a581051a7d0f7e75491b50fe600241ef83fb9d9a3ab46db82271b090f7e75491b50fe60cec6db833d06873adc1138d90867b00bc0828d1886771f147734197805e144411f84b9096a39bc6998ea9100a20dc0cb844d0cfa17520cbc23f1a6608fc6da8ea910121eac283917d005206f40cb432f8e2612ec0a881590e1612d464e8c950782327c4a693670be1000e25d84b90a0a0e6c74e8003236e0cf43f991ee864b54c476d423f9b5e00ba004c02f1b5e002411f8e6e801308fc017800907f60c9419780c925da21247014009897212d40048823106a111a197c823100208fc01792ed28ce0cbc73e4009897612dc25c83df07ba002426f8343100a20dc7704325805e36bc6ba423f897612dc25c823f07ee0c941ef83dd000a211a192c4bb0972208c8d188010ff20cec19e84d709c508fe0178325080a362c01c87d91c1e392c9018099044e02140f98eb3047e37ba424c25d29310c9642487f3236a0c92424c4b7097221241ef83dd000a136e26d83269093208c40083259d523bc4a338d471b8e0c9477648478012136ca1d833c904b10442048d908de710c408e46e3868a25fa2fec825019116f63368e908983145437985fd0b7910d600a84c0802f1a84b2e843516f2005a36fcea51e023bcc2d3c40d140913e601784b9096a097c711868d09f235ea2c1c3590661157e9768e5c865f12ec25c8ea9067a34cc01f8035065d1426a338ea91aa5112626b960f10650f96296835f231e00ba064c61901920f92222ce591c550ca643284d10e6507d62c18a58805f00bc6ae803b232607d419493eb0e060d64af295fd08921a142098d790052072c97e4329805e464c01d8d5d27d61c0c1ac84490652354c2228d388653281474f83292bce35ea224c4bb1dda351c2d38e94865312e425a8685089107d601793eb232607d48da957306b20ca4af48d52865300bc0fa91b52ae60d648c995311aba3aa47528e9f097212d4a338e950d0a0ca427cc7a9107211320fac86710661e8401793eb232600eca988d5d2ae646641ac84f903ea14241948f0b1d4a1a140e58b268a1312e425a8d530d0a1132194d2471af639420fac02f0f424faca988d5d1a8e3bcc9238e4a805f35740fa802f0652212473a4329805e07d47578d5c805f00bca988d5d0dbe00ac42385090abe089c7608399065114260fa86df005e00ac42380392a623c044548eb7264212960f993988653357428483290ff2212ca9884b7096a157c25286e31ca9211e0fa86df005e00ac6ae88471dea54c46ae88851dcd211ea988d5d1b22157c6ce46df83ea54c46ae8e831cea211c73186df0f42089c04c8d7503e6224a36fcd5d2a623a0c0fa8e75108e398c11380991aea)) (q (ReplayFast.packedGroup 6 0xd4ca0983c702f2439c8fd44af86da11de28c8ea2889b00ec8c9969488930abc302844900765a52224c2af02f218142ff8f070bee0abc22295990cd649bc01985ff002a0794b454445a3ce47ea059c3bb04de02ca1c7c2af098659ba164c66f0383181472b41a79b824842012c4450c0e0d6404c85f706a60d841af83bf07861134a988dc11d1a088c51584b50c4a087c0fe82910bca49a415082c91a8609940d3847b004a0704a9689c1137e235c9b48b7b0cf619720e0c9692de207049bc896b14e64f845404025813207cc00a86d90de219443998da52e7210ac2b881e5004a0e3c69b94aa871f54dcb868f3e834f0264222835306c20d7c1ac83bf07861134a988dc11d1a17dc3038223145612d415081fd24d20b246a18265052200540d386ff17ba19441c783490d9211244ff8f3b1111069e1b0835f06b20f0c222844d013207f41118a2b06a60efca988dc11d1a17dc30384b524d20b2410f81f30522069ca968f3b051227044df88d726d25cac33d8b3e834f25a40d38ceb21ee1f7c7a742c9852249ec73d82c9058a12bc12d8f3b08ed12d614882b301fa372c13d8aad07c21ccc36586d5058a12bc79d8a9910da27f223bc0ad1cf111ae88688a120cd11361ac836102f111161ac836107ff385c0bc435386a600e41ff83bf1b820254758808101061904acc43ff8c0a1d441a983ff1c2e395a1ffcdc107fd0d5e6a1826486a718146e0844d0ea202641ab83ff0d52395c5158223176e00246b9829106a60f042224357813237042268109040217fc3a88361077e0f0c75883e11abe00246b984b306ae088c515926b05964a0ca9689fd147d113630287511b8211341ff82af1cad11361b095f88893008c57e977e888b4a44a96951e87c3363c1f043ff8e4219b470d43fb826e05da1fcc0292a210f960c495b087bf444c1cd913c87bb021490c43b9af0229221cbcf671efe04f478e437f8a222de42b44369a47e48421a7d1872b290d0e1dc834e867b00542e9433b80b23ac2136c01524ed000e001826c865f000c36d432d800620fa192c00325910c7e001856e85cb000ca0f429d80064e4211fc0030ef508ee0018798846b000c3b74207800621820cbc00310bd063e32486510f250596378873282b34c2cb6341519a9e06da064ca1115b2557414985f315a902b67e48ecb053a182c807404bab8e5944626893927b64f7c428815526b5011e666895313be311c57d873b005f52940aa90ee805700ac66689df094232da015d7592dfa32f2004c0990c96005432285d300123584ab5869d0bfe1d44326821f055200ac019958f28460112015d56b2b820aa43a885ff002a088c10f86c90ba629b4359829100560efc9568ea325ba4d040238e8d13fe45cc79d8abf07ea52aa015c6c9052200540158e8b14125282015c6c91b520114ae783c680470b9474d4009a4de17fc3a8864b002a19142e987332b4600242c981fd010a59ec90c817880134bbc46f8178800b144430d84f68007012c1f2800500063a5401180ad00c600140178009005638c4b878ecd06d2362c01c87d91c1e1ec441480c8805700bc30f80ad001200ac0118063000a5c3c0ac8eed1dce0cec0a88ef30a2a1cc433e87b1170e1e8428e91b70b0e15fc6f74159801208d40028399073e3acc7478ef2804700240568005005e3bb40ac8ecd0046138c6c54159800a00bc0ac823b1b150566002802f28fa105c773833b02a23bcca4f8f0e815b00146a38397009700140018e94801300140178e6f0a320022011c4052b9622ca004c00500063a540238e6e800b001401184110011008e001802f004636bc72e40238046012c1cb8d328097008c002802f004e02b473e81590d4a388c0e395311d06012ca874159805e18140c740d9830e503a056c1cb1af6012e0178023000a5754734861f004e012c25d84b7097212d43d087a9236e1ddc41c816500d6111c2268db5000e103433e8bc11cea398c39883850aea3a0a025c023000a0d8469995d51cd23b6425c84b5015a0fe40258e6328c60ecc6c1922f1bc63a0c22f8e75081a111c41d87ab03ee3762056c8110f5635ea025c04b2a623a0a025c1cb000a12ec25b8575070a001cac187610f4635ea011c04b005d0016001802f000a008c6ba8d7900971464023c3590659008e00280230096480c0888113008e0fe46998e23102200a40e387ab013207cc0c9404b800a480c0178081010656c45f1917b272a36bc1fc8e690bfa380a023c583005d008e001855f005d00160028047009606240568039005e062430f928b002a0344011926504be489c437805501b102b6017861f251602040418be2809700bc30f928b002a0344a168039064205643ec804b02ba45cc0888113030e47dcb048dc1004602640f980ad10221eac36e40ad810a021c00a802f096a065c4df8651263a1b2437b86f507fe0c6c056980e832f391c2bf8dde82b30204901404b8072012c0418094809700bc30f8be32515011e00280471a4654c46ce804b08f605440cb404b80960564a988d9d077a20946c8839f1d89056602581592a6236720acc005097612d40ac95ef0812065c1cd8cd682b3000c6bc84b9096a0ecc1a28d7f0736339a025c0031af2001401784bb096a012c65583b3196e3464412404b808e348c02580031af2001425d84b702b232a4652882509a6) (q (ReplayFast.packedGroup 6 0x1cc098446da38217b20d4c24504c903065bd95c7139d024e6ee92e0809b06a47ae804d00a6370ca9890cd012642c40d48f5d0abe01340188229040a083c82f958700664c8429390be812717fc0d48f5d006601340d48f5d00a6157c86685e5216200c406093212b0e417485f839b0b5501362af81a91eba40b4a9890cd0a0e11b4865962f0126150c858804d287a17942a487a2812754c4905404d83523d742af846d2c5e432ca9890cd205a08a4102809306ce0d8485890bb006213ac026854d0b461d92049c1a91eba157c8f3809303523d742af822f030e2b4a236c60508d9157e0d48f5d040643342af854321620e6c46f90be8abf150c0f9973e86b75bb46ac41f583ea15943228e6683530d6c8658063035254c4866809903e615bc858855f2a32600430292b306b6432c1cd839f217e432404383db044e300c0fc8a59252a433a2afd0b1219a5cf4a68839b073e157c85f456f86b6464c865435b8a7a02640f99531219a018c2a190b10ade0e6c1cf90bf21925c3c1ad973c8adf02640f9853d00c65c3ca684569804a0db22afd0c906b70414113835a8a9346746e64543835245d2194c3bd065114560c080a7179a4dea286c0212039142643f972507222bac045817689ff00b470a806a89fb00546e095fa84f30c343ae40d384ce0994069827904ad123e9a28a1e891b123c2468ca283ef07dc8d542e196f235341b6424d85c2093226bca1512c1102e4728cf10815130e044864325c912f66cf91df1a16536cb368d1f16cd108611781df0459102e47b8949052624ba0fcc42103f23f146d7840b011110860fc91931f8907e60fc95311f9d07e608f81f90736237c7e341f980664a847e18fb703f254ea205cfcb0c5a099c3168fcd0d5e51221f3c65f032d067e0cf88b10e2209d21b9c69b1b1e001211bc015046e5a5c2109418846f00542fd96d082e71bc437a873281a3130c06889c509ae27bc1f38b1681a3102c26b84c302e619f44eb84bd02e625bc27e85490a86102c110898d09ae27bc26188db07ce03444f5866100ca07143ac89b701ee4fec11b87cf0f9617442e78831111e4dbc9b0886306e513f646d84d713de060c0b983e701a23af44f544d79ae2102a261c40b01a227ac0b984410985102e06889eb02e6102c0b9867d12de5cd44f883e701a227ac3308697112e225442b887d11b6135c4f789d7077a4c544f3440b887e27a21f3c4ff13e213f44e280d113d605cc33e88db12de5cd420589ef088215f41f344ff89fa271414895b889fb14240b940d181a2275a25ec3bf131d034625e80d082e705cc27f89f282e7143428a89f111b613144f9896f0abe271427e89eb0ad205cc4db8667052621a443887e90fca10f43e6922d13ae4fec3ee819d131a48cc11781db03e626ec81b8365280905ce4f9851513e21434262855f138a13f44f580fd134605cc4dd964913d115a62868515098a0f2a2afc1a513e514564f981a50a2910862d984208a2b14344e289f312de275c06889eb0abe145458b455f85220a4cacc866f136d145621e89e88a1b27cc4f784e389c606944e244e39ea235c427189eb13e21d1446d818112de0ea42e583c909f226dc14994fb24be435c3f481c51e2513e6154942906d6284a26bc4412b29102e9bf89a287cf4e344c640d1938a102c4e284d713e619b471784e30ea256641e183e7052227bc068872b0bee4f9c914873289af271428484f8897b061c03d440d830e03fc15892a71b365aba205c96f08160a4414c89f32c8e138a205c8db00c603fc26b89e7077a4a9c4f789f32a0a2c5a1f3c3c313de03fc45b811f023649a41488187138a2c5c395847b13d24f9c25e840b081a110c36491d107ce02244f997091ac113e63a088db03020c243f6885709f227bca8293fc89f335c427c8509853225ba27cc4f91b92018c46d84d71ea113e674388db13e20a44b1687eb10fa279c98a896e89c7236c4f8866d07d20cdc27e818909c6263474385cd014a279c1e484f9076113fe15789a289fb03fc46d83e9066e27bc27e89e7254e275a27ec1810e8a029c2e5868b2f16488c40d881f0a7a1fbcb1687bf05221b94b9489f489c70fa419b866d11b627c40c484e313ce0f2434584f99322207c14897ca89c71d4c0c48e2f077a16f468f44db83b608ba26bc181014e435c94696190e121df44f9881717c20fa2261cd7113dd13063a084bb814e2cfa25cc15d290912deb9b97d919d210f4677428f851e30dc7bd84111f1d0a3e78e8f2507ee3c8a080c3ed1e1236ac00d81012a6a0a3a25ac18701fa33fa034c4fd039601a20a7c685005a38b45c387a709be21d46f84055802a03fc913926b023a01548f3814e889352a4b3243f39b2a3ec21a9cadb175216845d241a7affe37b2004c75108920264302821f044600240d383532ede5d5cb858445096d0d4e00485ff0c0a0cd20d3c0090bfe18140d38335a8320fca0d3c009096a026411185f708923a3470b932d07861d446d084b305220cd4b384009896a18141a980090e3e12ba004c605001211246b98099043e069c3028445001202641118449096f4a44a968a3c896b181435784b50786504c2228178896b02640fe86051cae49bc224866f0bee1d44106866b0bfe087c0d986af001219b41118353096a11341b688df250640dc30e84b313f912d630286af0bee) (ReplayFast.packedGroup 6 0x7a647b8a9f030207a43f682df02b7128c8fa412d82b6286c262812d0e4a2b3c4bc88f704e34f7c9ed81552b5a21420adc15b11ee28cc0968acf2d9e25e20adc12d043a087c1f8412d92f21314096938f02b609c450d88f7083a29fc22e93971ada04940ae816715865784706872b10a2215414887910f0202ec0a0846b80c64bd222ec41d025a08b220ec8f704e2286c0968acb12f208745199661153d0fce23494a684e325e41f9827088074c3c9ff4271883a25e20adc97915661254535812d159623dc933885b0fde100c53f82d5265504b6493845d044629fc0ad827114d652544bc8ab3092a1d2c26288bd0d325374359937108d21944365951711124ab418d812d1d9207b407291c884e325e4559849505aa1fc20adc97908ba088c53f87470b7223dc3a584c5117a0a44235951711124ab413894dd02b619440f68a6b05aa049c98f8a9e83db12d40f64271852228dc8ef82712f5e47da235c45d044629fc4bc8ab3092a4b5c42a878108d512d6098926288d711741118a7f11ee087c7088a3288d319dc5aa445d92f22a7c50d8499083b594453f84039b7e249a1f9c49515650fc65678979159629fc47b8edf153d0f7e8e59606878b101c21243958e7a28321c7c2a313d901f603e93eb07865e5203ed3eb0c0e0e3c516844d153e2a6c54a84432a6229c458b974117fe4b4403e964b270e4bb494e438fa3264fac2268f2f2e1e026425b821f020d0b5e976811e83b313bc6c78a5683a3007404294ae812f167c740407fa3f6479c1b38033813247ec8f382030102020c5dd808503e61c7c46f8e8d006601fc04b953b27321b7405885f90f42381c8d88dbb00f6061c0dd81d1082240047f38b450966081437a827106d6562c13093ed146d074601184b306d6563cb948d9f2b1607420ddc04d082207e204bcdc1013207cc8fd80770102020c5dd820300fe3a3446f871f216e4484042906b222206ec7f8802d0066439422e90890c56076416b8257012e075c10282711c0d025e8d887a12b9a44a404b8d9f1c0d0b5e73d8efe83b307cc0918267033609540ec87a083773fc401683c5223238240638787282e46c40dd81c903ae41048948205268501fe38f91fb0102020c5dd807f03f2013404c81f3204a237c019871f013207cc8fd807f010a41740408083177607e4016829b2b1e3094283819b0f4a484c3d091b1009a01dc74690ab215a42d482d8521114260143cf8205056a18241c7839508ba41f412b80fd096a367c954822d0bca00242d482dd05ae5f721cac07f0132080c38f88df213d0e3e0688dfb21390a6e6e0885880ff370442c807f01a2141c04c91fb040602040418bbb010a07cc38f88df002a018ca9d9065053600b40cd8e5b0f421e948d892130b5e0e3c834910f1bf6438a1c7c6d90bca072447680bb0f0221543f593db1b9e5fbc92a8a70853754ec7f78feb03921a3454f8a3f29aa1abc28e838e80ff02648fd91e70102020c5dd808500ee07cc46f8dc11d1a00cc42c807f05360724a1e87a3233a1e848da91b11dd60e6c28383951ff641bc92d92952b1e15dc0eb83df228e44bc1028e07083a367c96f8767208d0e560e48f030b4a190c6be8fad1ff2563c54b8e06853747ec8f383610066237c03f809923f6479c04080831776021403b81f30e3e237c1ca95cd24860a6a1cac1c91fd63f9434696d885370724832809903e600b414d8395040a075c23584dd20c50e56ae687a3233a00b40e4850725be0e543468d7d25fa40e21cad5cd0f4246d40e4809903e6442481e981f07521794201822c853757343d387d3039209a425a829b0d1a11ac88482052736607a0a5d2b72d82052a163c17d0302235200bc0170c0a1d4c1e642c3aa460132058d6931d723fc4209912c802f005c15786052dda0b0c32785291a82149405896c9072a08b411782c704350e561578548858f09840ed8d428163181475396ed002e0b0c00a975d2cde19341bf91e702222b44b8981a5058e02c4a1842c7858e1b5c23485808587005c15791e72dda0054a1a96bb25ee4c2c1ca811115a20abc13181690586069410d9430872b005c1578266802f1814753975d2dda155400a80631b66570400b83950522045415883f12f350e5600a86051d4e5d746d995c1002e06248f396ed0d5a599c8cd839502d22b44b6443958c0a3a9c0c497eb002a5d74ae080170aaa34a41f983c92b82062469484b91d4e0054bae80172d76479c1dd83952c26152448f8bcb1722269c5e78edf17590fc6bb08fb1015a0fa4b3383f1022e342a002c5f500091606ae083cc8aff1394278866b2fe915f60c083010fda1e0c9468843161d114e32b92ed0a32114a2bac73b2c0a1ba22b8c7110bd515be5728ade8acb472c2c883b68abf09dc2af454d84ce15322afc071022e06c41098e3d026219ca2a6d0a10d5e249a215c72908560eea2a4d2552b720f322a1c0111211015607f80550871137634692fc836706cc11082b2882b2074103423f905e08fa201d2550795071eb8b81c705225c1426e8403002a10547ba854303e63d2c84b8d208a873d9c7b7971927320e6c2088f6b044e024220ac5110a5e17ec95d88ad0b022962201c1c72e2e0a44b8284dd2a6218147ba8f771ece150c9cc9719082a100c1cd8f711eda04147b5454383e646f47a544ebae2e40a47a9413180e2)))) (q (q (ReplayFast.packedGroup 6 0xd3421d8cdd0ffe1fb442b83ed077e337c1179267040611ecab78bac87db2a541c7843b19ba1ffc3f6878307da256a21dc38f12b60f0c1de84e319be1f0466a434d97fa2a541c7895b0302338c39d83090fd21fb43e6881d08760f0c1de8cdf19aa4c0c34590d7038a0cdc1a6443b99c60c1466e440d877e0fb69ff8cd4871f0a4c5d68bfd05ce17cc33796a3184e080c1c7823119c61f5c068434da7f60fa466c4305a7060342025c2af12660262023c9810056011caa6804b0e56270a104c2132b6205420fad47724c636220f0c5fb03e9005e1b58016809325dc55881e115720d34096843f009229a41048ac526ba0fb45244209809229a40f08ab9069a04b43308ab1087e1c2ca9382090522547407e83051582492c06e92a8860b0d34385812d14fa012453488f515620c1456684a12816589c45343058e160d341048a492a3a1c1c14881e1002a129c23897e10ca226c4a7085c084130d34096870b14fa1d04024952714d2078455c8661156210fc47a817b060a22ac10487ed159a18b43f197e12c522b02024ca4903c22ae4558840d159a012456293a7158212ccb2c4049881a2b340f08ab9069a04b43308ab1087e06243858a7d11560b8c148951d113e03f4b7a828715821c8429b8135009110366df822f081a2b146df8a7d03c22ae41a6812d0cc22ac421f88f502f611a4a8e8e6d0c5a080cbfc440d9b7e29f455881e115720d34096843f098a12549698a1908d2547454e43ed959a36fc96a8a7c869b069455881e115720fb4562843d14fa4b4c50c834d14920abc47a817b1562078455c83ed158a10f424a84c910a620bc1738a5b29124dbc56083cf08ea24cc1e643ed951a0fb4148870b11ea54c41de8aa7014e292420689ed1599103647a843b14f90fb63858a7d0312078447a8ab1081a2a341de8aa71492029c07c83ed159a10ee39d82e326f50fb6026952b0c9a2b9c1f691931da110361578a4884e3264402a41e183c201ee0c4807a83c329240f08acd158a2ac41388443025a0abcb5e427183c22b346df8a7d15622b1424a88f502f64b5c42d87ef04e25af4206951d0b0d10360f08acd158a36fc53e8ab125a62864234834da5aa29a2138cdbf14fa2b14558849525ae216c3f788f502f60a44157858683c32b14524840d0da2216c3f781e105220aac91c8a7c83c32b1447a840d02f61b449ae8a6910aa1e044278817149203fc558801527aa296c39283cf1c5e04b486e951d030e47fc38c871708760cdc1388a19043a078451880a524e602fc5538063069a5c4c71247258da2213c41e88f5187a2b0409a8725030e2f8c04f93de8e4b2ac424a94f114f910365628ab1092a110c546812d081a431c53e471383b63932138c49b04e11c2e9bf8a488dd304a4a0a813b0f1e1c1441e845a86672a5414c8ce0827f1d140c08de505be0ccca5287ed00c605543ca813f0747037408f410b9bca1fac43e87ed102a1e0c16f8e010e8a168c87f950126f602ec2f685c7014251f46bd95df074501c603881110216340cb8946df98960b8c4f146db85322a4234ad2a514cd157e34a92b91bf9023e09386bb064902260478089098645b2044c089011e06fc6d8905681134fac8b3912d18523c0c04444c38c0a005a047c36b011e0d9c896408fa2da1b6c86d811522ce00542618eb9011e1b7c2af90568db70a441b5916d03921b6a36fc1bf1aed1b6e29886d78d5e04b2356c5071e7919ee69382508cef00546a84675831254aa339d7d7060119769e687d10755196600a84b48c7f18b4314d419278d09d60e681c504e9052e9f3814b0e4d18960bd8096804736a4011461d8532152cb1583090e222262304c609154225cc2518ab48c135bcc30e849f0c122aba311c2030e011876b7989750c1311ec94f43e5a4c64c141f245fd8542460a2f5c3cf1c5d05364188783084a055c0a645d5894648e417193a08ba70f2cab183cc8b9f11049f792b90755170e00a8b508b7b5ffc26445b982ae2cfa0b2c72d02c9005e00b856c8b6f06ac91a439386da50cc1c945b3830a060c4a44531a7e21f1c026446988d25bd200bc36b002d14560e48f028473059c11c43078e2e14520b5c16902d5035606a830683a300440e843438a620d0a1fcc03107f10bee2da82fa885f188c21745af9b1a13da2d3d7bd07991696c03822e8b1f0194676432f8bd20cba2c3c2ff1575160e12091708aab00542db452999ea40c2290c0152e2514563918b2a89df03f4baf44dd9be64ea222ec0150b850a1e120828687e3128cbeb43759c6a0992183c42d2d4e56120f4c40706e904b60968ac703d24dfc49341e9953e07a41f8812d158e25e453f830705be286c54781e9159623dc10189b1158611743c7881728aa0ef4554445d825a2b1c4bc830714fe0b7c50d8a8f040626c4561812905aa29ac5ec847b11ee1b2c0f48acb028203741de845d301a2aa2183ca7f12f205f40f48acb0e8a0c1c3f688f723ea127c559445d9c2202ec519806324d24f7220ec59f093a0dee9be933083d325e40f48a1b043e0dec5678a7f05c61cec47b8e4514650dee54f8a7f03d2286c1bd8aa911ee16e40968ac7043e28cc708877d102e2ed44d88ac286f704b41e08ac683d329fc54f8ab3093e07a456788f7025a2b1c1bd83c115510dee16f812d158e595428a837b15860dbc53584a72669) (ReplayFast.packedGroup 6 0x264af98ea701de018411640ef86ea1522030c21b079a57040c484dd019603c4588400580c20dcc0028dbf1c9d01861b9837f002a14441d580ef01e212d430283fb0ace08bc116852d00e24b6c0ee8060896b144439743fb8a221814a218f8887570dcc72783aa87b71564b9343ab800a0dce00a83750ab6158c350836b260a0eac1b9858b2faa0f6c10d809307950f6e2b18b888757158c5c4855b06fe00542ed966f01d10dfeb7483758d4a18142b686a50c0a389c9d4825f06ea0dac9a443758c0a1a9471393a90556144495994430b490ca63ab929a85db1cfc34892b909990b5e30282ec8577141cb864005802a14443298c0d000a159a0ddc5cb03750a0e05385cb24424cf2140cccb1896308496a89e284e30a0c13041e197ba1e220ddc73d0be102ce04c80b304063d8c0dd91931eaa0e7c1cd8f5f1eb2021c1ed8c0314b2078419487330c021bd43ae8187002a5b0a0f0c099040606ec8c98f631eaa0e6c7ac83db073e3d7c0438c0314b214ac0bc979083770b5c7aa809903e654ea059d19301660784350869b03760cca0f0d19306c502ce0f08f6323263d541cf839b1ebe02cc7ac41bb9eaa013420481bb07ee3d7c7ad942d08c22c941bf40b38c0a14441ed8087079a300c2688a591a0d016e287870128a602cc274852f00ae016c15d82631a4e099c140860504e2089c01c8deb2faa134c1e542bb80b602cc73082559c2e099202dc50f2832514c05984e900b6095415d943084ab13a405983751d1a09521bac50f28324d641abcdc12b5d0aee287821f09d202cca29941900b61c0423d851305220aec74684d31c2e0f341e593c72ec236e215dc5b1043e340c00b92030235016e297821d261a4d0c93f8d170036016c18593c8816714bc365850f09ce282ca4a856d28a65fe41af84e7109a0f2c87580b284e30fb42b6424386ae0aca069c26501a6090c68183fa847b0a7c1ba41a1802a55a452c414789e213cc2748d511d7d042e5e48a01021630cc0d28c710172257415d81471a1e1fb43ca823d0665051e0d28c710172042c619895d14020aec3f68795024e578c3a4864d0666505423d96251a09042e5008cb701720694638895d002a051c23f8bc9055e12d40cf93dd15fe042c199419f8da649ba0a3cbc918e21d14500895d014a529457f82af1266189c7224145a70a290a09dc4b12b8102e65e580491406257c29b8d110976344c39a81450cc60a5c05c8d0101ee04ec63982e31b9e1fa43f685df0f9a22443ca93cd033e1494a81814700ce09d46ff8690833f051405c8d0101ee14dc6888049052e12ec689813b140631cc6e787e90f9a257c3f2922d033e11fc9fd81a1279a1f9c44387d50fda1e542ef82e30e6a233c58082711ada30d435d823d270246e411992590e2909c625d87db02774dfc05c8d010a6e34440248145052e12ec689873512be280c0bd8d0d093611042e7865d1da64d743168099040608c41558c352e762c1205cc0b90556061c8ff871904e102e650184bb1a2602e4686849b0a6e34440248145052e1cac63940b98a6e344425d8d130e6a280c4af818926fe31cc2ef82e31b9e1fb43ca813b028e055406e80b900c6503a0a2cc010976344c50185fb0b82280c1458c35024e12ec68982dd054214dc688895f02f605143c787910faa2144a01823123ee34041d584db1a1917ee60085371a2212ec6898735140631cc2ef95030fb651fc61a45df940617062518332897714dc6df8c731a22280c0248299097634343958499066512ee02482990e82257c65c83bd097633ea29bc3330a6e343450184991972069463993792ca21cac1718b01052224cc68945378a6e32e22c3c2af15ce0d7404c453792be280c0bd83bd19f6029c05e87810fd614dc0258d128a6f280c6e7937f18e514964af8c73280e1fb43c18a0302f646840aa85d5066513e624c93ce89c703fc95344db92be4d340538cfb077a32e2174c93f09c60ccc302853d079a31c41e584db06be1b646398743119214f4117822d14ea07cc102826f13920dbc24c945924ce34b438785c725ce213c42888550b3a019403387d50f22204c3c083a127ae0c9c0aa80a10fe61ff4912941523621d7c3f081d7018a0b0417444e38c0a310c1998c73077a317c2e580a709c627240bd80bd0efa205c1d7945506de31bcbb6952a89c7029c63985cb18ee0bdc39b92c71391136e6388c7305ee5d1c69644c98e0a1c3c2f844b7935a269c23e89aa88eb2fb43338c7888e328b4112443ba4ce21543c08183251a07341c140058c0600121f6c3ed286a5a02206d4ff2df50fb61f695290a5e0c3c355822e87db0c3c00a822f045a16d42dd97670dde177a1c7c4db24650d3614984ec8667325c1998c51069a0e3c671809919ba1ce4111821d08fe256c66e8183152a337c9c293db01a10e3e1998c511b7e2eb21a6c33318a2256c54a83c319be03441de817b19aa029c2e581a519c24d9c0f5433392b60d34199838f0786337cb599303077a33521c7c38f069a0ccc17f814b2d990e3e66e834d19c2256c0c083331bce1fb442b874105fe2a541c78cdf045e507430e887124ce080c66a862d096e11ec95893c6871f33741a68ce112b606041998de70fda1e0c206434d85fe2a541c7834d055219bc27c85252b3208b4b66821513fe052c36496a4869b2a541c782ff12b6)) (q (ReplayFast.packedGroup 6 0xfcc1018a8713622984a928a8927b221120b5c2ff0cfa045c513809f009204c4343863529c62a441f9952480ab062433e97d10cf201541508a3c826f0a845d14131822e027c115411797f2045c14883e50261045e8f38bf9022e06ac290813103124ec2098c09f0799045e04f83cd013e2fe414892bf046203f4143856d026200d408b413183124ec45fc411790d640dc09b410d821a2982079c44308fd03369c38ae8813f2fe4148809f236606346cf409f819a018c0b5809f01e6330c08b8ccb2ffe539208bc16b19860334031809f01e60a640d38a8a819b05ac04f8bf92f3a0a449318cc3019a0a6408b948f2a7d03366658131019a4e1c66941b394c20a64610416b813e2fe4bce8291036605ac1f241b392da0a644f1416b81e6018c05d877f0f220f04b7691e7002a06249d884d501ba1e5c23d81250281027e5fc8291013e04e622283e4813f29bc5fc82910272027c73991f902f209ac797409f9272311c0c187f7189604e4a5b84cf10aa1e0442888130f22214c4178c4517f229bc0b595210bae270c3308183093202ec05e81cd013e05540ab8ea107760504212836f018e101c78683a082732fe4bce87f7188e548449c818305224f546039733099e21543c089c3027202f40528b2c82730b6409c416b85220a34620816b1b3e52da0b5c939014e162209cc21f15d904de4b68a6115221f5c5374131850232ea08bd51b2db9043654887d712d903ce475829912ad033636f936513c500f60bd8181138500de05280a71679007600d81130039006e00995c1006e006c01e83cb055e06d2065c641019604da00dc01b002657041b280f32726591406640f386ce0d941ac84ae806f006c00e811f0b86370a00ec01b06ca4bb4357401b8b02004e22682af003a07bc0098161006d004e22682af003a464c154801500265baca6484f309d25624b5a84b28027006c009844d02ba062407984b280371134157801d23260aa4158829108f6093c1288937003613c4ac4811703122f94941952d036503ce15895ff272e08ba009c10d002603ca086c751003a113415482af2e0103ce9f58751089a0abc00e81ef05521dd48c991910e0646643549269077e0f0c273827b1d9e5a1200ec015089a0abc0b580f300120072079c69d0d4614640b9861b027235cc27b40978a161ab200ed645089a0abc8c99757003a05ac04b80cc806f05a49a48367006e336a066d677079a0d9c9a440978ea6062423d844d052254c415782b123265d5c06682a9003a0c84b4080972eee4fac9348d652a59025e148801501e604344cf8b99123205ec04b8b77059a2e2c0989268821b0a44163873b06121fb408689af124a0b8c8fa410d85220b1c39d83090fda20542cf83a681e726cc5ef8929173a0f8c27687ed23ea2f0c1de9290819b01240d988e3147628fc4b28edf2fee293200ed531002a00f408a8113021a55cc9798b2301e649941ac84e7003a03340ee83bd072657ecbfb84b083bb0f2c1db9684836b260c61841b3a896291a0b5d1931b5e4e4a080d26524d1038e00e8011295e0774117405f9986013202bc663040d014e02984c31f52038c0e584db00ae017c080927f041e5cba080d53900bf3ec4056816b00be06cc13f8d9f09ba085420f810108c6353c1859430836705ac02f8fb124fe56bc10a801b09ba368434f80d9058505ae29786030bea137413f869f0365015e07181cb09b618143b880e30396136c02b953900bf1a9c959830d264e09e402d822e80af14e402b81b500be4edc3b880e30396136c7d880ad0e6615ac230830706162dfc154822f095a016c95940e389763e1478e84131ef9014e261829b09b63ea426885390ee2038c15489270a96014c1b08ba480a714e402b80e300a64edc5078fb114565e2471e816b0e9625f477244d189863ea402993b70536283c268860709bb3ec40568cf30e66118408144d189a2136ebad86431d31134602993b71f6202b450784d128464a4c10984f10206118c71e44d1815a11ec15082a91b3e249c1aa854b0e66134418697f2898706740de84c309b6137414d954089bb06740de84db037e137414d8fee89bb104c14d975a89b73df4a9e9042898706fc0de86432eb6181400b84bb8c863e6225ad525272e533a200d7c922290fee24a8332875716eca864371a98a324a0f8c1f107290d6e509866f000a5022124cf950a9d089627d91c7203108461b886e883df00f48c64085810a07ba0ffc507033507be0fe8211044a07bc186873280eb09dc185830d049100d601a811500ea014c1ad8dbf045e1aac1ad8115006a01d40298dbf03fe08bc116811119b605a4b769453283252bcba6826303b637143a683cc83ff00d4aba835b02225bb403a80530fb236fc11781ff0de208b445783ab094e0f320ffc64d0ada19443248dbf002a08b413694af03fe077c5ee853b0d250eaeb768cdb23ce04da161ca3705660b0a1bfd7db07990dce1fc819a86bb181490183cd07960d7c87343318b22586a0d0c59f092e34b20a3d5bd14d903be05a97d480c31824aa54005800a0dd403084c3023d018603080ef000a0cc400a83750a220264af9836306ba051c0d084dd0b0103be00284c280c300142618005066200541ba8511013257cc1b186a10d3601842978d410f5a087c729840080c300141ba811f0c0a4ee498292630a22) (q (ReplayFast.packedGroup 6 0x1f94751920517cd001e10285e5008e3d0c69782ab000e09a413b8f4d00f2027c30b8615032d027e8c48f6b044e024401680c50346066a03cc77d0fca02ec9028948800f54c47ba85771a5e1dc47b48313013e1e848d891b50f3e075c0ea88a1000e01e435f8341067e199420a83ae813f54c47ba81ff011b00b41014075aa623dd40238f430aee3d2c745822d1ed20c2c03a830d04723d34b1e882d053e06c4b85803f0d6a02343d086dd02c63d9a046c313236a1e7c1a0833f0c2a4e240558b1e808f083c02384c7045a249c1858755054e356c299808c808f083c263822d053e0c2c186964f0a6605aa022c091036a0a440228f670a2a3dba022cdaf0a9900de0028f768067181401983c3006d00ce2ff874b008a00cc6d796d4806700cc2b480379b82368c9bb83ff0bee02640fe8037008a134c11185ff078200246e08da30e96087c05b84a726ee3a340f9847b0db217940238699013e05e406697f704b64b0c0698f3f1e5a15dc1fc82ba81a725b40968a6f2dde2982066c6cb0de2034c121409f86d206c43789538808f4c9c08f40379b82368c2ff874b0132087c0f9804508f61b642f28037001206c47468ce503fa088c5fc954b1e7e3cb47978577008e556c70b82431b5e54dc2d488730f560dca02fc43102e5011603f85ff1b82017c04f80250e0211dc0228178813f17fc6e080450e02504c6d1817880bf01142ff87012e4e00541ed95692826368c1b1404580be0a842ff95090e02181404f83c10786017c3288099043e37043a5861b002a06c403d83510089027e2ff870100be194474697270d921d2ca65825b2a12181404c81fd0446087c0f9871f1b8200240f091dd0c3600544ff8f47054206c40229559004a545c0d9405f8bfe54243808099043e370474680092e4e1b2c3a5861b17ba011c8ed9300808f28b41594037805600dc02382a104fd011e5168b8a806f00dc14880470be656e404f4047806e088c13c4037945a00ac62389c3006e1e0442a805f0fee011a02fc66f05520702023d7332f8d00de01589c3006e018c6238939187e4f5c0aa80a5165a017c3fb949d263e037402382a1043e0bf2023d29d043e011c06682fc80bf087c2f94037817624e2015c05f0542246c01583c10eae017c15082a9006e04dc1288741124d04de0c484bd253d00de01582ff00be0a84948829103020c043f683c10f06026410f80368057017c015813680bf0bfc103867d013e1d0402f802b246a4d6413d819d046206046f387e5245a1f5409c89df050232ac0538e33294a09aa140c1810bae327459f81550baa33343a586b30e66307435a82d5057909ae1358afa840f017c01581c1040d09fe0c683e4840f03f41038cca84f703f4103895280bf0bfc337809f0cf209ec1e0805e84f703f41e3820783120634090402b840e09ec395847b00560bfc2ff827f054254243a584c50d661ccc50486c9140e530213fc27b0e5611ec01585ff17b9081e13d8b170e5611ec01585ff17ba0b2423d874b098a17fca8487330d92081c662427b85fe09e614882c9013d00ae00484c505fe027c015872a84d7087c5a0425183020bfc04f83090fda1e0c128939d194909460c082ff013e0c243f6878304a209ac9ce8ca684d7060418487ed0fc617fc21f94eb0c5a1be4b8d848504d630648b78c9a84d71f8c3c1826b13b2277470e89b884d706049ce9503183509469ce8cae849f328c650894d1932325c21f97ce806f00dc05e42078886530a072c0e5034a03944f089551892093c66882071b9e1fb40ad8c9e849f03942c38ba481cb278412780e51891093e11592550172333c4f08cc9088609445d28dbf19a218d49e88c1f0516093a128c22b04a20c3c66842518456495466780b90c6a2784664844302fe361c9e890dd0cbe2e9460f96f517ed093e5fb8297009108ae5d282ab055e31244f080e581ca327a103c1a52f8507762d18eee836b06d4b2281dd036a089c04895312206438c282839f21fa041492d90f283bb43e40da8227012254c488181dd21c60424208825083bb59140dac1b5214a0774101ce1701210776a98910303ba438c01090f91b5e4414209833283bb54c488180210666080c0ee8090840706d470b90a4836b080c048824f036a081c87190f9082208ac76b8251adce112a127c2030122081c87181b50042021c87c841128be47ec7b9422b840e438c14897050645081e9f582030522047a101c07f052254c4881970525465b9c10390e3287a1ea43fd820303dd081e97681ee840736bc8718227185243b483f8f7283df428436b4085841e131c04241dd882243e20dad531220506ce04f96da831b0f0c2224119830255c2072c2ff01ca3324b10849905aa5f0c3958ba50132307c2348bf881cb52ec4aa82ff02320b54be18ba50132307c2348bf901ca2cfa08cd4bb12aa4dec072c0a7195a01244aa94bb199e05f417f8299045a379c3f6879501ca055459f40e5816a25540c4817d05fe1754668874d0172127c0a0950301322e9406e8c1f1ada076c9cb86cb08d20e3c96193f705a2059cadd8e3b2fee039408c416b847202340bb41318562495202ac96d03021d0433e82ff00aa28f4150804d013e045c0248a270b9a05ac0988a91299e373c250857529c61f94544868105ca51fc0d9413185fe015451e867d0542013409881812b4e) (ReplayFast.packedGroup 6 0x1b2432682ff2a621d2437f847b141204dc4cd82930819053e326814f05d6539442a8781162e0a4417e80dd0603598c05d42fd892a0bac3a3827885d7235496a89168337053c58b829129ea1914325864d030a0bfc3a4866d03361ccc2e2833d2966541c29e97288337053ca72884f107a193426286b50d92066c4ce84b7135617ac095419ba5aa2e042f593c4829f192c3268749087a0bac07f814f0e461b1c04680cd033615fc4d0829106ed0bae17f88072f5226a20a7c64b0e9219b40a787330f12176cab642d98e7e173a168c17b2739051e3258146859b54c4be240ef8bc203ba11cc6cb115d02ce1ba80b282bf057c11c42c9aa62494a161c2a906b50af62c2850885770b7476e40038e76000a156d5312c950a8e1758ebe815b0d54056429f8a2238820ecc4e703b10a3e0e5948c80af0bcc02b428d86de1152128c34f27ad0306ae38b7b04a20302143c3d112810a0620d87f482a34a4c931815084ff0fbc945826484f743444c2916b0d12457213cd22502aa4f3a135c26d045909a66c993bb2b85007608f801d06d908960e58dd916e6089204ac08723ba36a404a93af0d3a080a02cd4b500b20db2128c18111b906ce14f821d036103660d98dc10e9a54c44d88daf0c9a1924328825f01b20dd4019929f05421c7c5a986f1269208ac6d28ea32e0508ae61d818f079106ce6d786490ca2097c1ba80331b7e0a8438f9349079a0db41e58771013a068e01985a481b301ec06c410984a20a3a06cc0d9054200cc0d18109045a37040d993b72f6506ce0d180d90ca219240198109045a09b438f825f269239249e941a381b254c404c81091b8219441ba8033053e08740d881a30456494c0d983cc845700cc0b9818f0795068ea9880330e421ca45ee81a30956164c1c383ca81b300cc11580d9045909460e581bd2095036638f8e1701b108ae04c821d0456026470b81fd0e3e0acc1f4864b0c8a4d243b8826d043508ae03d80330ba5005600a97de828f00540a34071802a01c20cfc015033d088600a85ae840f005434941d9802a0762101c0150a8507b600a81ec83ef005475a418f802a063a0f0c0150aad075e00a91fc838f0054bd241c1802a594a0d9c0150691068e00a97388337005421b416b802a55da0b1c01514ad053e00a831a827300542c14137802a54ca08cc0150bb9034e00a965a819b005436740c5802a568a05bc0152b79027e00a9512813b00543c9408d802a027203cc007039606d203ad14903963e3202dc9812c1a21aa023cceb12d21a52022cd410063001402d401f803e2cda015c4a91f49001e00380311ece00ec7b7802b036a0114096868523223dda003c02b000d00c6a988f75013207f47a181f30056011401880751ed500c60da8031064215dc1cd80470a4e16aca9682050bca5d44745836c80eb3dbc04c81f3044e409404840458056001ca988045012204247a582271ed654c47ba8009008e00747b34047873653e2022c0452a623dd433e802b036a00b403a81f3008e3d2c798967b0a463d9c7b784111cbe168c73f40759ede00ac0da95311eea13ec33e92090f4646745938f69005a358c2a98f3100ea57b47a14075805606d402295311eea13ec33e92090f4646745938f690f4246c42918f31029e3a2c3b88f77040a19bc35188a100e9011601586af22fa3d4c015804500563d4c0e392ed1ece3bac7b78dd508123db47b8939501d25af4aa284b2805700ac03c8f6f06ca3d9c1ba8f77081e4e64a988f75006f0424b71402b80f20d947a981c7005600da03cc07923263d9a03cc0051eee217430281a51ede103c252822e80eb0f847b5402b9ece5b7c7b74007ae0a54b4a988f75000e011c0158075040a083c7a18079011a54c47ba8577036a14040cd87a12362075c03b961680f354c47ba81b50a023d9c01886dd28a207dc3d48f6b073e1fec1138f71064e024420281051ed901d603a82ab045901d626395311eea011c30385f70e6601d4b0b8019054206c203acf672e320e7c1cd8f7126ea3daa023c0852dc500ae0039705036a06fca9681c9008e131c745802b162a08b4185823900ea2f5c1158925077a41dc5df4075962a24940528183017e1df43c0922d10aa22c438484cf087257fc5e9402baa5a06d40e49705000e011c74584c708e2088c0158b0911fe15f41df8b0a8057088c0df81c900ea2464004892705660c0c01587ed07864f4c42b89231242539203ac0bb0efa59049168e33171e0efc5c54047808e002410f8221124e23ec56c83190605011e04c8925043a02ec08c8b98800f5c14a988f75036a06fc280952d039217942f385e90a82152c0238f4b1e8601d41028215000e249c04f80b700f246240558f6b06220c4c7b387b31ed102dea988f750bd2179c2808d2f032e1ad46b08f772d02183419788c30155027e3be87e50176481447d821d123101e630a86131e9a2b5c7b64007ae0a06d40e4952d0a0206fc2f295311eea179c2f485410a9601d410280471e863d2c00382a30ee23da418980ab013e01e430a8f4c815715dc3cf879d0f421edc8d481fe80f30ab40da95311eea17a42f38d2f013e3d3430886190c2e01e47bb8f6d032e08cc32782cb0fca3a8c9028c06813f3d0c12c825b01223ddc94a85171ece59147b54079855a0a8c0da95311eea17a42f38d2f0c22185c7bb81970c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x14b429a86b0809730fc00bc0b7077a005c629808f18b61984025974f14e202dc1e18c590a9616fc199843f0d1e225443e9315189d023e0258c5d016e0b0c5f482f312760ef462780a7002e314c07b80d10e1a0f0c62c85cb0cce16fc0478c092b8212c41ef8e7a8097005c62980b700960cca00bcc3f002e02dc49d83bd1b3e313c19b810118b60f0c62c8a7105a61a2a080c017058602da00bca71002e045453880172a620a4407f80b703122fa41798c5b0566198c61f83c3077a044c62c8101189e018c2a593150b9647b443d8877032e224435a81af2fee5d3a00bc0b71b92018c0c680172a8a316c61f8113816e0344386893b07860ef462c9309189d02de49d8c57187e02dc1df8c4f0226316c749934b026d044e00480b7879602dc62d8113022b0abc022411381a20454597814704de0dbc05b8c5b0bc2315c49d8c3f18b21d0c0c18113099e215443e811d023e007406e853d0ac2156c2648de118aa0e1c33b848704f1051e61f80b718b6138c6298c57127631643a181830226133c429882f023a0cdc9b08be9055229c41af970e816f19f40898c591276315c1998a710a96563405b974e82275d2c1e58c3f0226315a09bc93b18ae060c9b694e718b200cc62e411598b224ec0528c570e8604549e7411389c6044a08ecc5718b2018c49d92e7022b03441fd8c568227314c21e8332816f24ec6f6885510fa29c436c88c718b2152c0f58ddb2b1a171c2e486370c5e554c3b6404b877a0624a9583c3016e24ec1de8c4f014e03440c4952b18aa04a41e18c590e1a012c15782a118b629c45f4931505e603dc43e823a80970ef462783c318b20344386893b0096018c1b58ae714e24c2462d404b831254ac62a83d112760ef462780a701a204a4386804b07ca4b8462d8be901ea10fc179823f26dd012e0258044820331642df873d0046316a029c29100a503360c492650b85032e2a580c58af24db4388846e808b01144cf40b792322e545cc8b8d171e515440f878505a2267a045c0a702e1011604c8b8d1232022c5cc80b7172e0f341e5804509321d0cb309267279e09e4584885102ae09bc409836f07420e94282859f173a008c51d892724b62e5c48c926710aa21f4429882f2a6207ac2a58711018a50649e38b931cca1092062c62d1cee2e4205bc08b173224640bd8b8d018a2e7406580b7171d032e0538e6a818b2e340458b99123205ec05b9531171e4e743be881728aa26c45ca40b7877a2e2a045c09901160f0c5c5408b80662e7448c8b9727be029410f8b08808b2e2c19b8b9717321d0c48c84bf008a2e3c1a28b93006a249c0118b9d09362274973878d04f22ddc0318b0901ba076c919811f05521dc2022c4030d1500d62208661275a055c128400f801e00640c4809e8047004c0118035046e012c1f64035855e008e01180132a620b3419a402380261d2415680132a625a0436386c52fc206240d283eb2eae0784117822d079238bc00b80452466359c137944102023662009c005034a004cae0802300660f2a011d53100261d2437f926f0d921c843a482a9004636a4ae74023816e008c01a9349034500d601980130c9a1d24a98803502260ac415495090dfe022c36586c92bfe038c06280b50195031601980132b820f2a045d2650362084c6164023aa62004ca84943f0e92001401a8d610d961b2408a869d2a62004c0a7808b2dda0ac4914968d07ea008c144408b8d9254c4009814f0e9203349a0968d07ea17e41fe802303f65d4ca9d9784806b1934a9880130c8a192c5ee97f4802700cc322864b002609b4aff80051ded004e06287490c9a1bc40458d610e6619b43358a59006a0f2c2698013023a0162062c08b0de2358432587490e66031433680350c8a19341de84ab070e04dc08e8472826f4a2c08f408b8c961bc43a48733018a19b46b092f7006a19141b0808b079612ac2ec8387251610bc77483ba8117129c92a9771045a108417d88c52ef100d637883c9016e29640458d610c9a00d4b828a3c806b1bc41e480b7034a192c3a48733018a19ac6b092f7006a04dc94996c907760cc411641378e923534738919b028d022e0d2808a82230dd400b811e81af0a1c4a1408b8c8a192c045833d04d5022e0d2864b0de21d246b092f70c8a1934045811103c6035c1ee811e8223192c37887490e6603146b086f7033619343788d610116047c03187490e6619b4403847b029e0304496843d022216f448c4111826e053a045c64d0de235843a4864b0132078c399866b0c8a19b408e8013018a296437b928b24ca022c08894b503c904463268a0881170444694808b240504760ae816702d20474694926283cb0c74b42419b8312080c0f2414f829e0694322864b0c9a1d244d3891f1722066c16f82d515be2df40f1809d067a54c45dc80b90dfe11ec10889b106662f1cc0682d083c74bdc399820d03c60312108cbc9123e09b419e847f01724944b1b419b834a19345c8891f029e1d240cd95311792551c705419b8c9a066c5e384a72b81066e0d2864d1722247c4d3844f03360f0419994fd04222ee20cdc64d134e04a422781a51722247c05c93330fda1e54a0a864d29f9053e32686f1029e57045e4414f834a19345c889a70d962df416a86c9178e247c2418e0a826f053c17f864d29ea2c5c0cd8807030a13144ce837d1356) (ReplayFast.packedGroup 6 0x4e60048bde826f00245ad41218012265208ec009163904560048c7a81db00241e4409580122d2202ec009176501560048c908023004402a84d3094e1bd406c80948023015492a800901da004402a84a7118a359c8f5405580120f2c1d983cd000a0452009c0090459004637a86f1247e0154103811d00220e2c07681731b82480c06c8271036d004600484d3094e004c02a86f701da05cc49a92b30dea1bc491f820707920e4415e8011050a01748c8929306d9047600496750795015600486f500aa0f2c1d983cd002603b431e811591be12ba089c009045d015600993af01da05cc37a86f1247e134c02a828523b103b600483b5173653b2073c009171101f6004953100461c0437d847b0d8a1b1c36591dd045a0c2c9a48dab047a01f449383bb01ce08047d8407d847a249c073807d147e28e45228a1f27c6290203ec06d00fa2bf2073c009017211fc5e28a4305ea3fb2057c0090799023604685932b85021600483ca80fb3ebc0df977c80eb3cfc370806d9e825efa02dc05b00da2a942608a7a80db1cfc39593cf014e29ca034c0232eed01860308a8280bf27e44e389fb1d8627da02dc8e90e5623ca028c49900a100fe05180be801301fc3028008806711ec019803f073201d201fd633039644a2019c021073e0e747bc40258042072c0df8f3707363cca004c02526ee00940348a2d01ce01b401f807d004a01a400482a1145a0a446e080990066087c0d8805b006648bc1e082c52ab2547a01fc07d0012009404c8dc100d2385c1508a2d0066021401f805f1efe0e5c37289e480bf28b4034802501cd00fe019807d145a00241508069004a02646e08085007e30e41cf80af00bd039e01980af80b612c202fc05f1e75021607394ce80db00940348a2d0066533c057807d0012385c2ff9537004a02640f98dc100d20a8451680330bca039c1b987a10f4a46c4909806d004206fc43582b5010a30ac02f8f36810b3d140428f3281cf17fc02f8f3e815f00940348a2d006630e45168069004a00cc057807d145a385c0348025013207cc2ff953706e61ea43d2921301ce1fec28691291b6e458a073c09903e600cc2f2806d004202be0e594ce80db012c06882e30b5900fe0128069145a00cca674025807e0f0c019814b004900fe1e180330965009601280af1e750096034807d00120a8401f806d004a01f470b85e50a02039c0168d690ed21e8c8ce8e190aa23cd428e819881cf14042ff85e51e3e3ca470c81fb16e64baa036c03f078601a403e8e17145a0a4401985ff1f423c9c0fd92eb0f521e2c03680e71f2d01b62ff8fa11f0253e4bfe80ed00423e6ca368f92807f0f0c012806900fa385c516803f00d9039e07395432c8a0082036c0330bfe00a4036920d0ec21e8c50a819280db3fd489c81fb0a0e13fca5e858f027a12cc89b403f8786009403e8009055e04b40348e17054228b414885ff0bca00a4280828f0ed235a43d487a30f161ddc8ce806b00da154401f851d0a3e06dc8228fab03f600042c782252b8e0b8c6c38a7a80d301f400381b50bca01a42808e170122009c03c8d2b004a02bc1479034815f01f40048a4b054237040d8406980fa002415080991b8201a402f952c80d301f40348a2d052200cca8f406980fa002415082af145a00cc1e1807b0132370410f81b12a5a157452940098012044c03e8a2d264e02bc1488033029612cc03497492e62249c22195b3162e2e72034c091000e06d4880827d00d1044e70b807c815f00cc004865680fb002404c817900fa044c01d8605015e088c10f81fd006659146e084530bfe0454b828f2f2e1e06c408e89270272270208ec5310d1a008208ac12d03de18244b490c304f5044e0bc83c326ed02be302811302f2087c01993770786013408380af1111044e08f817900663cbc096937725da0f0c67584b304f50406272917481c708bc6b6822c81ab11c411440b380fe00de05985952f0e035401b8f55232601347b08f2f01c63d943578685124e099c13180cf1b8245d410084e91eae2a5c31c92871eb5038e01b8daf1ea9035601b8f55009a00ec06a8f6123223d9434280070dc218ec26f94d481ab00dc8c98f54806f00dc059d5311ec500de01b82271eb20e6c06a4037864200dc7aa81f901663d7c20b868281673d5405992951ec902ce7aa80b301c60e6c7ac81051eb63d847aa947b0099038e7aa80d5800e07eca9d40af829612ccb69409f839640fa047ca9112da3b7c537405588a20edcb088176801f385c0c48c29260a30b40789573185237240c4930502420f9404f800f2b820ca494f929b09aa19fc38d8bf9009a52e4047912701ca015465e89db1dbe253a047cd1b01aa02ba007cc292ae605e4007405f843e06c2007cc29031203c404f800f00be11ec1f295731b9203740478dbf2a563c545fc86711976310c4ed8cb505e205f40948bea811f0f24614818901e2027c6e484b1011e0d0c7398189185203c404f925501c608b2047c38904de2cc202fcdc903121d4c04786af2d7618141e480af0b0e12c2007c189185203c404f95731b92003c3a9808f002612c402f81790791017e08c80ae801f15246148dc9272a0624078800f07ca0484982957302f20014113805f0962194c27e81b70e46169202fc3c90456017a02ac3330096093c4a68ca117f20a6402a408f83ea)) (q (ReplayFast.packedGroup 6 0x248c19b83450d162ef202cc0591c2e016494f800f09a602b407a86f101d203e4078823b020621bc00c8071244e01f2081c07124c503a6074805881eb016407480592a621d3437d97f9001e485403883e4815b54c402c874d25da4fac0e397f90df60f9490a862080b3016405680d9015a01641508dbf055e54c43a697f928a63a3412140ad80b2099c02c8649253e1bc492a84d3015a03e49d8811f0b8601cc13081e7002502b602c929f0022134c076818f0de605ca03ec74d05c252d202cd29f09a601f402c93eb023603ec07e8daf2a62514c8ba961709ca06dc0e8405980fa008c94f84a709a61d3402c80ed0bc2347c056940f023603f40b280f4815b01f494f84d3094e1d3402c80ed1a3e02b407acfb1174102b607685e1002205cc21880de80b302b4011807f00b102b694f9531077a129c3a694190df61b1407a8fb1015a040c21693bf16fd03d637d86b5017203d41994059a53e49a4269940f1c26044402c40f5934e247c5e3808b177101f6011874d01ea01f4a0993af1c2614641de822080fb4a7c26980f527d6046ca0784a7023e1d340af953123261bec35a945327d601f408f40f580464a7ca9884a709a61d3407a811105361beca07811b0d6a02b407e810881eb54c43a680f503ae582c03d8445253e1bc4011874d077a08bc0dc8df483af008ca988e132832075c95693d3069603b20ebd29f2a621d340118e130df61ad425380ad021206e69d28012821302e423f85cd05ea249c5b68b6f134e247c5e28bc70e7a05ec05280f702520c9207ac023253e129c2699349281e046c68d80f50212384c7d889a7123e2f1c23f817b02520cb2084d29f09a6046c07d940f094e4d2468d92692b62008c02c81b9147a039408497b681c336f421340df9a0647ea05bc82b0bf100364e9818d013a322c05b8c751292598459c81d91ada305404e8c8b092225240c685b3249221440938743244a038406f81d903e6598442a887d0f02204c429882f089e233405e92e705a2055c05080a300c631a43b1875f0ed6003440087f30f6a075c2ce8599234e4fe41d0832124b636dc62581df0be214f468e842318fa0d141b641df909e1f54429882f119a0634388870f0b921094160879d18fa08cc1a28d9f17e1075e92488511026075c98941d99292063404e8c8b0b66124492488550f0221444098743089e2bd405e92e705a209e46fc85a30142028c01380df03af171c9fc83a4813b274c62d809d182a06344a486250cea324a04ec18d013a324c62d81350daa25240eb8b390b9a0294a108877245a4eac105409d826a1b54b09874d094e4a1404c8bd9251249ec2da85bb0c56036c8e586fd013a10d470341d798b606341b88d6d15ea063464987371292274c12684a302b6220445293c10e3905f603180b282c719f4011963d2505050e0f9811281c7077cb0d4029805e33340718c4d0286058c161802917f5058e0718c4d02861b6c669414381c631344ac80e52c5a1fb43c18143005e33340078300828725640718c4d01ca0a440be93031962058c42e8143168658b43f5887d0fda1f8c4f284c903ae0a8408981b510d609f46b695cf198e0dbc094848d08b5075e0719291036905f60b18cd3070203920b1c0e3189a2564148802f199a27940bd95c1055e11ec94886728287038c09fc2050025038e5d4802f26fe3332017c4c5015d00a61498a908007008c0178ceb00062a044bd802f0052012447c813f143a1d0c06084cd26f225a49288659033e4f7451a402f8006570416180e3077a11ec01188f9157a2aac52e80a701ee29344bd804915021d1417788f9005e05f450e937b053a25a409293bb1b26050a014c0231591000e001816312d5000e00180c100921cdc33e81d72706126c9ed88e910a22154409878110fa005c2cf80bb04f20e9c2f6840100520a020ebc00314f6058e0018163060a2a6a0b1c00301821b6402486090b3e0dec26b8969002619640cf93dc800701241de8003152625c44778edf14e5000e36c80490e6e172c0f6800330220a1c11480a726f5000e3a9800309e613a432381f68007038c36c95c109621d4c0c497eb0286000c358940903b20dac0b391ec8287034c0eb40038cd61ca40c480f903da01242e586d92b8212c423d82c30ea6139c0a1800301ba57e425c8015071a058a0f6c0490b961cdc474896b002e029c0bd8d308287135c0f689688007012439b86d9050e167c11b82290666034452a8143000604941348a62850f0124abf935311a1038e0c4866d1321002600480e282230024088401d8012007200fc009003d039600480e48037002400d428580120dfa05cc0090171042e004810a84fb00241c7404980120122110c009044109ee004835284e300241dc426b80120bda127c0092ff508fe00485a4847b0024c01423b80120a7a11bc009142d08be00485e2845b0024be6422b80121eea114c0092fd908960049676844700242d3421f80124fda108c0092f050836004976a8407002471342018012531a0fdc009267d07e600491e883eb002495a41e5801226ba0f1c009170907860048b36837f002458a41af80122efa0d1c00918cd066e0048946833300244924197801227420c9c00917dd06360048c8e82f300245eb4171801232220b4c0091825053e0048c5882970024641414780122d8209ec009121d) (q (ReplayFast.packedGroup 6 0x12c473d960900de1594aa48d6e80bb026c038803300b20324493805d00d20b0c1de8b75178613b41498a4c80d3017406489270e8a026c01982ff00e20624161801b077a032c0348b6b1756034451f85cb052648045a792ff21ad032e0388edf133626941a6896480bb00cc064892700e2016409c81e501ea373c1f8805c8193026c038803300b2032409c81e5077a373c0d787ed0f060b42064c09b00e20604019805901920ef45e185cb2c562932064c74100e2060406494a30c3a2592064c0c900e20b8c6e787ed066612848fa40c9813601c4019859f1dbe03241de89a4819301c40c082ff006601642e595792c5621b2059c661087e5092052c03300b22f3a04dc0e5006601640148b9f00e23b7c4d04071806601c409880450332016449482c71e72247c20e891c80e3026c03893a50065026e47189270332245404d81f111fd026e9c68071808a249c019805912520b1c48f95b7008a0664019805912521cdc30e88e28067026c48f80c90026026c03880a5034a249c019830f054a2db43dc8a42806700cc04d8bce814b032404d847e8067032404d847f0222029403885cd00661d0c4b280cb0f7a22044588de903d617c40e281c31336249c15380b2822300cc0c1807101361d0c0a293da819700cc42b93db0221032606580c88223026c4d340c98222046c0644111808a03240198183124e0444038803308f6026c3a195310e0218b430e8a4282230864064c0330196011470580c90136567207ed26f000a50d2064c0c90136290c10e809b008a36e40118b0281970874064c09b22fa2b7a04dc07122fa00cc09280fd11f6499c42d87ef01360114064962c813745f407e8a11006623ec0c18071034a249c221854b2b1a032c04d856e81fb03f409f80450066049403888d51c1604444c381852492216c3f7962d0292008c4d9884f107a058c0ed8d6d059626ac7178965135210ec15c83d1134a0cdca6b848082932c0c4b2413f822203f410e8986824b00cc24880fd01a10446019811108f6124423e813f024a0b243648bae824b0864088411b80460862088c0fd11aa01c401987430306499c9c2896481fb00cc0bf8071092a492442d87ef022203f43ff804481fb03f4b1e411181fa249c0d28291008a03f4493803300e212543a181111c1601a4a778d3d04f1044607e89270222008c4944111808a00cc0bf8071092a4924b11885a807f019401f41098a7e1724a1340fd8066110c08480452a2a04240888033088619f424a804516060a4401980710e86044cba08013146e103447180fd272e53bc0ae846b04f10426088809b0066110c0bf80710236247408480c4823704443a78033088612540bf80710196087415682710c5a152c2af40cb80e245f401988fb01962842088c0330886046c092811100890496a8a8032823700cc24a811102365ddc577411b8cfa0114581803300e2293431a82e30dd904460198495096602640bf80712492215443e821d022229341ca8b18822319f432b95b3006504262a58a3e8207198c14b854b0d2d02b62b986b90d7a1db2038c033015a249c39f8071008a02640cc81e5043a06fc05284f900b902b6056807180e2249c019810310b61fbc58380488207249ca728443017101c601980f526f201c4011813881eb008c09c82e303c903a61e8815280fb0c5403e838527f246dc40787f30f360f64193407d862e1fcc19383d707aa4be2038c493017100ce03e811300e22c4c0d2803280e303d45ed807d15c205e449185cd014a01c2019c92700fa2b840bc80f517b6168401982911246291c15b8ddb10ee061c07e87d523fe1c6491a93590426083c1188177024a03a45c18e7b135a05245ea40e985b6500a03ec07d02062f6a03ec07d135a2ec40bc8923268a03a2081c07d01eb00cc04dc291061d01f6019804501ea01f404d40f581ea0114491818102f22ec45ed841d179103d602280330046026e5818a4680fb008cba44033a2fa00ca038d3cb135900ce5238ae1006603d4038403395c205e44918a47013602bc0389531008a58b43f687e50fd61e0c40e922d10fa0424589807d066e0d7c1ac868b177a0ecc5d88033135a040c76f91f50ee209dc5ed8239125901f64918179008a5e644918179148e0114b1687ed0f061f9491687eb10fa042458987e90f9a060403380650222497c55b85c5177a02d45d8807d033a08fa03ec179008a248c0c08a47110616742cf925f0b921c4455b962d0fd21f344178745118207fc3d087a90f4e46d4bf2883910ea0cfc03e89270c3a38dc617862f088e16e4214407d80fa01c2088c07102f2152c0e2892700fb0aa41f4807d16e104262e6884328d207144584103935a01140bc8a47246609f40e78b83125a0afca96853d0991026e0388103148e02bc0318179124603d415880d5124e152c04d8bbd238206ea04dc073016a026c71e410380c605e44919799008903d60bc8923043a0ac41528b132c762dc203ed3fb17a101c6491817901ea0114b1687eb10fa1fb440e807d124e1cf44d6817b174605f401b8a472c56152c032861d1c6e4c546ed85c90b8e140c4938bc91cca103c31780711b7a42f48c990aa81eb291c0be807d124e05e449187af01322dc43dc80e9843a2c4a03ec07d00462f6a03ec923135a05e40d2807d008902b60d2804480fb3b7c5d8407182f2) (ReplayFast.packedGroup 6 0x2761d18278806300c439740538a96495c38882ec80a3037413c404f83060142026c197004e00240b88099031a07ec05c804d013a07e4027809d0522045433080b9005612540cd84431bda21443c88853105e060c0e692370c6a01541f98052813b045433080b9005612540cd84431bda21443c8885311221f34417818305b202cc02a804f1b4e4fec0c9846900a705a4093814f09f205040ab83c4809f066c22181a6809b006c0048171031a07ec01584950336110c6f6884f107a205c3ea8143009a0a440fc91b327aa041c8fb95631b3e477c0b482050462068c19b83cf0256029c1d683b10e1e387c27c9196809b006c0c6800902e2066c2218ded10aa1e044298891030654c4013804d0542064c75590dd083201543169419278e068c05381cb017d00f62218d090d9900a6721893080370024057400f9ada004a004c189007a018c027800900b224e401489c31886014c3a9801b0096003c9a28b2c801f0624025800f01da167c5bf93492a62178405b405380b200240148c43138624e401e8063009e009c625804b001e167c9a28b7f1bb62cb40158c4510f6045c44880b2807b013c04e800900960164014859f12721cdc029803d0b1a31040a18aed0a7a310c24e89c301764d14312877f0f062cb46038813110e22040ed83a50bde0dbc38782f90cd21b9a04ec009009e012c02c8939005201a62cf846c80a7014c0348009045621747cb8189281e52e2045c59f009501a6004800e80a70024222404f81ca0026004804a803f172c345921f2329002600f800900b2009c24583bd00a6013c0348c93190a25240458c6880d3031c2cf8ddb110221e43ca87830fc620544438069006605ec05e83a718c6055435c8c3d028218cc92d4069927a4a5c4a140538336065c02a81a302964a5c420878105a1013e0cb89d5138e01a44e6401f80b2002409d401980a601c200ac56101a609b49b5400980f6016400480c9013a0b0c1de80151296250449e892b0e6e167c2e582f30cce0c7c35d81130146004a00ac0c9013a0ef4161800900b2009c00a81dd0b3e275463f8c6b17e605ec05382d105e603dc14e877d024e48b460b96f71ada007a00ac0c9013a06243a99531004e006400a80b101960a6c027871f1aaa14a2065c2c30312006c065816f01f6413c11f401582ce04bc099801501975f4c70b92e0816354c40648013042e1c8c394809d0312006c23c81771b2a03ec06884e90c3e30ec11e82e91c2e02c200cd5310192004c04e8753077a570416181890036119c22f8465239635940658729042e52c40bb801901a230ec002915b05d1034614d810f2fcd032e00d873304360cec0b780df06da1a7c98240c9801201641de873d004e152c08980130192031c2cf84a30bda21e444386eb1ada24c40198c0a81931cf42a589d51396271c4e48661262a10fc31a8e96818f252c0198c6a8013016402a81970946066c0bd81150172031c00687350c6a0aec0048168818f066c0cb817b004e0b0c1de819303460bcc07b80a705a20a743be8127245a05a4b7b81e11ada044a051cd6d1261009e01380d081171ae40454027804e1824025402792d6012c02488e924ce21543c0802705a229ca013c0c914be049c02488e924ce21443c8814101ba5984512802714f203d4a7f89691026214c417953114de028c1b78387074a0e842ce8321018e294492d83b3019625fc9e3845f17b9032e065867d2cfa29da063c0c7016a044c1d980ef1b3e001413296ff14e903be1d595c3035a091a063c6490351028e2f080b5098a044c53780cb0cfa0bec13780ef044a0cdc1a28347075659f48b482070352570a013c04b009223a445d80c914be499c427883d26aa04ac09388510f22032c39e94ef09f205041bc80270146031a064c04911d2499c42a887d10a21e44065873d1176032473d8a79021204a453894ef09f2050401380a3014204440ba80c7818e4bea088c0270d7a1b042648545289903d602488e901ea297c0048a790222499c42887912b6a25aa088c0f514be002453c848312d503d602480cb0e7a23a44b58127263e012a064c1cf0226032c474804903b62894b0f80c880d301a4c0540cb819600bc06840cb825a032c00140d194f601645408a6f077a07b453940cd8c5a1abc065c2af005503269269594814b0aac015409b84c600aa044c265005501c6133802a80df056c44088a5265d01a699b888080bb4f6c42888870f22213c3ea849b0d760b746e892cd24da196c0154045826a4e5a019c2d1258a4c52015c02b017200cc03783bd00ba0114098892700d21cd4015807100b2093c5dc80a70b964b1c4d3406f80562e82034c0a5005700cc02e80450262249c038805900d201bc1de802b13662f0c168878311024c54526402b80ba011404c821d00ba0114019805900de54c409895b70cae026c034859f01121ebc0668071036200ac247896480570224015409b806601bc1de806900ba0114098892700e203445d5817b014e172c9e58add043a28fc58693090f72018c3d78b6a80df00cc02e804524aa00cc02e8045026201bcadb80592a6201a432b892700e20a9442e820d16d245b4585821d04f501be0198059005101a6019805d008a1d6c94d803300ba011492a803303ca016409c84a100e205ec02e8045026256dc493873503161d6c15282bb03c6)))) (q (q (ReplayFast.packedGroup 6 0x20f440b800d004e005c02a89d5003e321c63b801d18fe38bc1f483cf29b60cdc09592d90d16305c3b8827d18d5007642a8781007e21f4427883d0912115c07484c90d7a15ec2a3854100a236f200bc00f001212b400894bf2a62005c0a5808b22bd005e00a801104020024060800f297e132c42a8781109e20f40068027002e2724014836f003a4ffc4e3402989020f3c1e88e2f1395007606084cb032e4e144c4826f066e03a44e58345015d005e00a801104020024060800f297e132c42a878110a21e44427883d001a009c0a19339187a0dbc1e78e2f03ea4e1400e8e0515e22ccc01593ff18c2005c60793d1080e4b3200bc2e7002d00760048011001e52fc256953104d6457a00bc1db2e45005600882010012030400794bf0996213c41e800d1296250c46c8c3d079e24fc71780d6801f0024057800f11b20054013806500ce00440c18029001e00340cb959504a2214c42881570142029c4178813138e138c00b8c231396167c988935708020e941d387110b8e17242a3801d00fa10a2014c9d5001f00540318011040200340138143001e01544a58af7003e09440aa8017263e527406e8d6d2bf2058a007c00d0022003c24d801500c6080413c802b01ba57e200fc20100aa252c59d97b12b29006e6b68168802b004400a801b003e015400b97ff27c9007e00880152ffe565200ec89b1b7a46d43189742802b0044100894b00260034008814311fa24e46b689310d76066c00b93e50b3e125c4289357110e14f406686e6801f012c4a5814311fa066c008927d001e235a008c009015e00240068035001200a4008800d004e050c01582af02e21cdc4a28c650b962bcc085801d003e465419b888110ee0fa400a87e3245a31e423a95571c0a0b946408d6d1821007608589452b8e05c400e83372715007629e82af02e21cdc4a295c715e60fa400e8c7900c605f4946858d03861df42cf922d0faa205c41e8e33264a381459a8c81232e35b491540158cde48d40ce9359046205c439b85cb2b8e2514a988283232a0dbc44088770f0648b43ea928d1c6637440318b35182200740cf824b00290116011800c806b008c6464029805200aa019c7370b3e128c0374029802200240a18af302e225140068023191a00a403182af24c6005c9a28625166a304407e93dc8053002400680110046323408584a102e254c4014801709661f0a014c2af023201cc0148361237e0eea014c16101f20702008c009139d0036004800d128a00440bd89ce8023002400689cf0012003464581fb009a009c2a58c71128a54c400892c10052319498a887b1102224440e868b066e367c9e98c050cbe1c6439086910c5a18d437d8c8c805300240068c711916004496081fb009a009c2a5894500364f1c1a29563002e197c38c8bed180a1ee459a826f06de00a444088971bb61a442cf862d055a3232014c49f0f2a1e0c40a80bd07420554208814080230034004804d004e322c638814315e6251400d801118f2198401483a9006607ac6ed85c70b9200d444b88310f0600fc00b859d029a02f41e9815701c100d6004800d004e0134645801b02862bcc638801118f200cc1ca8b3503d617242e38ddb0cc207ec2a588cb2a62040c27a868f17da0a4431686350c6e18bc0158c8d0eda1c1c311941904fe12ac91a85b7006206b40108389070e17f429095c306564b2a019c66103f6152c4a2887b110222443ca87830fc6040c27a868f17da0a443168635005632341f98623182211ec093916f017605040a6806703d100a64a2803318c90046006800919162514026801b004e004443d8881112220740818bed2ac6367cbe08c648023006c00680091916009c0269531262a376c1ca8c65166a4f1c1a2826f002e1c64390859f191a0ab400886fe801b01343a1801b004e00a400689490b6631d4642847d24ce213c9c28817107a2ce401a804518fa0f4421e8153066e0144634826f06de115c4e9405188fa4d2c93340459292558c6cf97c118d100d6013804d003600a463a85b30e8625240068c8508fa499c9c28b39006a15042a3885510fa213c41e881710a620bc466814317e20bcc0288c7d01fe011463485cb0d16515419b843927ea02b41f34045801a321400d80b5278e1b8c02287190856347c35c86c31ace0574649927b182900d64a4800d190a11f4933885510fa213c41e8853105e0e0c2648c69016a00d45f8804518fa014621e9488808b4f1c371842b079e0a3201ac00d190a558c63e848913a500a6026801b004e050c2a5803511fa24fc221805129be012c4298855112221f41ca890100be252c02289430892110c081892b0b9624f4ab1802b12821c4c014405f888618d42cf8571174d011601a8027009a24fc221805129be215443e83951202214c44881031256213c3ea804b028623f445a854b001254c402280c111b224c401582a12a0e4d5c26481090e2216745d3862d0c5e50649ac82310156387a028c49511b100d60258035092212644e4403583060134013854b249234b442a859d0b321e0401f8027009a152c69683830306006ca9880351d7a031402984430c5a09ac62f862918d900d6026802725ce018c3a1801b00120a4401a8443023e01444e440358a96563414b829125ce018c3a1809d0a96495c2e483830306017c4e489b50c5e558c6de80351395) (ReplayFast.packedGroup 6 0x54c409183730f4e21d43d091b1004e08140149043007e4714270860f0046044c018945d056a076c0ea8826806301fc7bd81bd2075008e9c6802680370a8400bc011000a009c03f8099043a560493180170046006c0194023800a008c42e40178022001403f809907ca54c4057801b002e5064018974c802f00440018027000a099c03f8099043a09041f280af0036560400b8215035614840438284802f01fc27589bd2a31000e00b80030556050a00bc011000a009c03f80032a620964091837305560a8415787a70012044c101887524d24d2400b81db27ba5cbc3908723047e3bac91881590b6210e40c4804c802f517412b8fb1018629944b9944505aa0242001c011000a009c03f9581002e0264931821d000600ce101867b27ba1c8c1ab823e800708740028003004703f415193dd0cf5005e008823100fe090404c87af07ca002401182d7006600c44b48ceb002d00cea9891b32e9a22242aa8032804700240118003021900468be8011005500be03f8078802b01fc0174011802200541558112802b01fc00895312a6e09641b987a710ea096c0138231007a006400a82af2732011c05c804b246210cc1b68cb319762fd411691d3036a445c6a49128807b009c10e8009002254c412d82592a6e0a4403f80490542011c7d88a8511e225cc1b6833724622d3c01e8aa305aa09f4532404781b65c1c6b6945c802b01fc00895312a6e09641b987a52426096c13b8f3f009601b400a80a92732182c20d8f2104a6041479d4011813200ac03f801104ba047a019c04700110046013821d00fe099c01980f124c6013c0288011001a5c3cac5840f07ee19c40e4915880a31abc10e800924ea04b40f7851b096a0db43b8805128ba555414a867080a3076c0c8404f80fe498c35780092732013c3b9800d272e5d54a0240338d5e099c0678027043a01fc122824101e20f94a98851b04da00cc0088f2f2e0a5c3c0d689bd044e0232019c26d043a01fc0f7952512d20db401985392f5a083c043808c809f4e64006955103dd013612d953111120fbc89190df22260ce4a97404b809606f404f404b80fe5ed2013c027005500be01781cb1e3100f603f80072a5a3bac01e403f80fe00fa013c0270556004a01fcf83037a4102014c07f2f75009e01a8027002600fc0d2820300523b8a01fc07f0a925c7400740278026495406a953103e600d403f825d007e4a8c025927f034a080c693800f2b162d9401382492731012e01a80390026012c0c381671bd5012e01f801300fe061c022cd5b1e5e003a01fc01300fe1eba01ed23d206500d603f811e80672b8c071816a804f01fcb88902b2f25003603f800c803f23ac024829100c20164047401d80b204b400488f311a223c41bb844325aa102c015846911cd003e007801d0092014400f8743004e23440c18ceb249d009e0078051003e00740bf80490b9a009c47c931111d9009e928804919d6499a00fc01d11e601245648975268a2a6a00ec01d0026007c0138033006a1ce424b80e7028e24442cf8183080218b44cb802b04f20aac06e8266806b004c0d2801f0026003c5ae40338026014400f8013034a2d8a00fc0270096007c2a580330342060c01f80670e7a018c00980351332126427c94591a5a499c13c81570e22167442980dd0f9a3604590829704e6014c01e8d14806b004c00f804b0a9600cc0c180448067009ca988013009a240a00fc033003e2432019c033003e264a019c013001e00cc0158013004e54c40258dbf05562d7c2cf84a30966434a019c04b004e004c1488297005636fc92a8b5f163600cc14580348097004c025800f026d012e013813d0026048401f80630e7e060c24c84f9099a09e40ab885301ba1f346c0811d0cc60a5c13a803d08fd00fe00f8027007e04f409b873f009e048201fc01f0a9600fc01395310026012c486806916be01466df802a8097004c013804b009b234c0bf945909321c442e59249120e215443e85ed0b3e244c18782911d7a0bb431f890a8097009c009818329de06844cc8045861e0a4407980c4807f009c0728903168253bc4c5403596520b744c9402f9f6606f47934029861e00a46c0802f268e069432a8070805f061c8a240298f5e206427740278026069400e8013003e2d1c5a5847f012a152c48284432b1a18d40158dbf1699007e0078012803b258c00e8a2f003e003c004401f91c2012400e8a2f00b228d476f8a28803b004c23f896311c2060c024874301aa07cc45c8495099a215c01581a51b7e04b451a84430212017431a8401144656342cd85970bce0a2c51080570d6e1e7c3d084d88037006c1b596e90ab6024c00296bb06b9006e00296bb034a0dac982823e802f4de4533401580ea54b2008c20f1e5d003e9bf802a801b05b4742400980220024006800f008a005c00a844f0306080410880b9087a039408a8e2f07d2138c1e7833703461334053884f08b204a40cb4017802200240c18045001e003400a809900aa052c05c8493087a039408a83e909c60cdc0d180a729b217440f08197113a006a00ac04b002200240c18045001e0034b95924910aa1e0400a859f1a5a100429e80cc802b275463b82d1087a31ac01784e318fd002600780110012250421e893e8013003449c800909c60212007c045002a004410080090182003ca5f84cb109e)) (q (ReplayFast.packedGroup 4 0x412a401b80560004b0b8081010636bc32082648033385c000801906ea022200cc29100fe006c01582a1055e0aac0098113003a4d241b6877103fa370400c823f00f630ea00ec01f1505006e6d7802b0002099200cc04900120304a7d87e90f9a1f94a9b812d03e60004919805b19d64b0c00e80192f31005e00b8012803348f4177812d2906375c020804303024fcc11a8a4f024e259a00bc07f24c6061c00c400b80fe07240e58036800719241d5808c800300ac00082ab0002000c8c9807f013208740c392630f5e0112000c003277a464c03f801302860024089820503fa006c12c825b054249a4b22821f000200bc00b800a8003044c0fe801b0542000c03f9645043e096493480130002005e042818902020822000c14300064ef48c9801b04b6025c0ca87a90eee1e2c12c807f269249a408982a103fa08fc3919453059e005ca2e802d0001002e03f806d002a3cfc57e8f2d082600b444985770f421ea48d8878b234e075400580ea8037044c0fe801300064ef401d919300fe047cb2280cf04ba006c10a822303120f940808150803701fc9318f2f29e607bc3919453059e25a200cc7af1ab500064b4800716ae00040354017812200544b4401180fe53ca001c02b22fa004400d83570022001400b8259000600649cc801b00fe) (q (ReplayFast.packedGroup 3 0x4bb400a800100fe498c006821d22fe00240fe91bf000e25a4a9288bf00060db429c8010800f002c02487450032006c976953700fe001c6eb948300824dea006c00f0025002e04c8019003645f400a92ed001a1b743d091b100fe5c14797800b002e0004102820f043a00e411392031b82117403b828900422d640e99078802f01fc00b8f2e8037005401a4019802a000404d4015802a02940894015803600ac0f980190002007400a837504a9005603f8f3f00962bf4a9d9399082200941138014803b00ac6e081b3003a0a84ad7401d803600ac00c802f003a097c06c8dc103fa000403f82a124d2413cba2401d8056) (ReplayFast.packedGroup 0 0x15310006005400080050135000e04c81f30036002c01580f10032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33468 : (runProg 6 (evenMask 217) (s33468,get4 s33468 0) p33468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h70 h76 h78 h84 h88 h94 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7150,(R u1 Z3 1)⟩,⟨(R u70 Z1112 70),(R (R Z5174 u78 78) u106 106),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2143,(R Z5635 u106 106),Z2143,Z2143⟩,⟨(R u104 Z2902 104),Z6410,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3831,Z7577,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1381,(R Z5267 u84 84),Z1381,Z1381⟩,⟨Z2351,Z5743,Z2351,Z2351⟩,⟨Z3080,Z6562,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z550 79),(R Z4802 u72 72),(R Z7729 u94 94),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5400 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5840 u106 106),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R Z3228 u94 94),Z6695,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5078 u36 36) u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,(R Z5527 u26 26),Z1893,Z1893⟩,⟨(R u113 Z2727 113),Z6140,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,Z6845,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7172,(R u65 Z30 65)⟩,⟨(R u88 Z1217 88),(R Z5209 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2210,(R Z5670 u36 36),Z2210,Z2210⟩,⟨(R u113 Z2947 113),Z6454,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R (R Z7638 u94 94) u108 108),(R u15 Z302 15)⟩,⟨(R u76 Z1423 76),(R (R Z5284 u84 84) u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2367,(R (R Z5759 u36 36) u102 102),Z2367,Z2367⟩,⟨Z3108,Z6592,Z3108,Z3108⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4820 u26 26) u72 72),(R Z7761 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z5935 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3253 127),Z6740,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z926,(R (R (R Z5105 u26 26) u36 36) u78 78),Z926,Z926⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R (R Z5544 u26 26) u36 36) u106 106),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨Z2768,Z6166,Z2768,Z2768⟩,⟨Z3488,Z6881,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,Z7360,(R u1 Z89 1)⟩,⟨Z1262,(R (R Z5227 u26 26) u84 84),Z1262,Z1262⟩,⟨Z2248,(R Z5709 u36 36),Z2248,Z2248⟩,⟨(R Z2990 u26 26),(R Z6495 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z4407 u26 26),Z7664,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1473,(R Z5304 u84 84),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5776 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3138 63),Z6623,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4853 u72 72),(R Z7808 u108 108),(R Z693 u6 6)⟩,⟨(R Z1789 u36 36),(R Z5469 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2654,Z6000,Z2654,Z2654⟩,⟨(R u63 Z3271 63),Z6778,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z978,(R Z5136 u78 78),Z978,Z978⟩,⟨(R u104 Z2064 104),(R Z5564 u26 26),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2802 u102 102),Z6270,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3553,Z7106,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3771,(R Z7441 u94 94),Z139⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5248 u36 36) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,Z5726,Z2327,Z2327⟩,⟨(R u63 Z3024 63),Z6538,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z477,(R (R Z4769 u72 72) u84 84),(R Z7693 u94 94),Z477⟩,⟨Z1515,(R Z5336 u26 26),Z1515,Z1515⟩,⟨(R u49 Z2518 49),(R (R Z5800 u102 102) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3195,Z6671,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5057 u78 78) u84 84),(R Z7845 u108 108),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),Z5506,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2687,Z6108,Z2687,Z2687⟩,⟨Z3318,Z6826,Z3318,Z3318⟩⟩,⟨⟨Z1057,(R (R Z5154 u36 36) u78 78),Z1057,Z1057⟩,⟨Z2107,(R Z5586 u26 26),Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6310,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3604,(R Z7126 u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7160,(R u1 Z9 1)⟩,⟨Z1142,(R Z5183 u78 78),Z1142,Z1142⟩,⟨Z2147,(R Z5654 u102 102),Z2147,Z2147⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7595,(R u65 Z232 65)⟩,⟨Z1389,(R (R Z5272 u36 36) u84 84),Z1389,Z1389⟩,⟨Z2355,Z5747,Z2355,Z2355⟩,⟨Z3087,Z6567,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4806 u72 72) u106 106),(R Z7736 u108 108),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R Z5420 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R Z5845 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3234 63),Z6702,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5091 u78 78),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1912,(R Z5531 u26 26),Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z6150 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3417,Z6859,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3704,(R Z7332 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z5213 u84 84) u102 102),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2215,(R Z5674 u102 102),Z2215,Z2215⟩,⟨(R u113 Z2956 113),Z6463,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R Z7642 u94 94),(R u15 Z314 15)⟩,⟨(R u76 Z1430 76),(R Z5290 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5763 u36 36),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3118 u108 108),Z6599,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4825 u26 26) u72 72),Z7766,(R u15 Z622 15)⟩,⟨Z1737,Z5450,Z1737,Z1737⟩,⟨(R u113 Z2621 113),Z5968,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3257 127),Z6746,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5109 u26 26) u78 78),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1977,(R (R Z5550 u26 26) u36 36),Z1977,Z1977⟩,⟨Z2775,Z6244,Z2775,Z2775⟩,⟨Z3495,Z7058,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,Z7374,(R u1 Z101 1)⟩,⟨Z1268,(R (R Z5232 u26 26) u84 84),Z1268,Z1268⟩,⟨(R Z2265 u12 12),(R Z5714 u36 36),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2998,(R (R Z6514 u94 94) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z426 1),(R Z4527 u106 106),(R Z7678 u108 108),(R u1 Z426 1)⟩,⟨(R Z1494 u94 94),(R Z5309 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2476 u40 40),(R Z5783 u36 36),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3153 127),Z6628,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4857 u72 72),Z7815,(R Z697 u6 6)⟩,⟨Z1799,(R Z5478 u102 102),Z1799,Z1799⟩,⟨Z2662,Z6014,Z2662,Z2662⟩,⟨(R u127 Z3291 127),Z6790,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u18 Z985 18),(R (R Z5141 u78 78) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R (R Z5568 u26 26) u106 106),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u63 Z2811 63),(R Z6276 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3561,Z7112,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3794,Z7450,(R (R Z163 u12 12) u36 36)⟩,⟨Z1341,(R Z5255 u84 84),Z1341,Z1341⟩,⟨Z2331,Z5730,Z2331,Z2331⟩,⟨(R u127 Z3045 127),Z6547,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4773 u72 72) u84 84),(R Z7702 u94 94),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1522 u26 26),(R Z5353 u36 36),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2527 113),(R Z5805 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3200,(R Z6676 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5061 u78 78) u84 84),Z7849,(R u79 Z748 79)⟩,⟨Z1860,(R (R Z5511 u26 26) u36 36),Z1860,Z1860⟩,⟨(R Z2696 u84 84),Z6120,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3324,(R Z6830 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1065,(R (R (R Z5158 u78 78) u102 102) u106 106),Z1065,Z1065⟩,⟨Z2128,(R Z5599 u102 102),Z2128,Z2128⟩,⟨Z2870,Z6316,Z2870,Z2870⟩,⟨Z3616,Z7131,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R Z7164 u108 108),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),(R (R Z5194 u26 26) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2151,Z5659,Z2151,Z2151⟩,⟨(R u49 Z2921 49),(R Z6432 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z7624 u108 108),(R u65 Z239 65)⟩,⟨Z1394,(R (R Z5276 u36 36) u84 84),Z1394,Z1394⟩,⟨Z2359,Z5751,Z2359,Z2359⟩,⟨Z3093,Z6580,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z602 76),(R Z4811 u72 72),Z7746,(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5424 u26 26) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5850 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3241 63),Z6707,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5095 u78 78) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5535 u26 26) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6155,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3452,Z6870,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3722,Z7341,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1235,(R Z5219 u84 84),Z1235,Z1235⟩,⟨Z2235,(R Z5679 u102 102),Z2235,Z2235⟩,⟨Z2971,(R Z6475 u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R Z7647 u108 108),(R u79 Z343 79)⟩,⟨(R u76 Z1439 76),(R (R Z5295 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z5767 u36 36),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R Z3122 u108 108),(R Z6610 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4838 u72 72),Z7773,(R u79 Z658 79)⟩,⟨(R Z1761 u102 102),(R Z5457 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2632 113),Z5990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3261 127),(R Z6768 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5113 u26 26) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),(R (R Z5555 u26 26) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2779,(R Z6252 u94 94),Z2779,Z2779⟩,⟨Z3521,(R Z7063 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,Z7392,(R u65 Z116 65)⟩,⟨Z1283,(R Z5236 u84 84),Z1283,Z1283⟩,⟨Z2300,(R (R Z5718 u102 102) u106 106),Z2300,Z2300⟩,⟨Z3009,(R Z6523 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4751 u72 72) u78 78) u84 84),Z7682,(R u65 Z441 65)⟩,⟨Z1499,Z5315,Z1499,Z1499⟩,⟨(R u104 Z2494 104),(R Z5787 u36 36),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3164 127),Z6660,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4862 u36 36) u72 72),(R Z7835 u108 108),(R u15 Z730 15)⟩,⟨Z1813,(R Z5489 u106 106),Z1813,Z1813⟩,⟨(R Z2670 u36 36),Z6018,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3295 127),Z6817,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1025,(R Z5145 u78 78),Z1025,Z1025⟩,⟨Z2084,(R Z5573 u26 26),Z2084,Z2084⟩,⟨(R u63 Z2826 63),Z6286,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,Z7117,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3813,Z7465,(R u76 Z176 76)⟩,⟨Z1356,(R (R Z5259 u84 84) u102 102),Z1356,Z1356⟩,⟨Z2342,(R Z5734 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3056 127),(R Z6552 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4777 u72 72) u84 84) u106 106),(R (R Z7718 u94 94) u108 108),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5367,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5813 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3209,(R Z6682 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5065 u78 78) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,(R Z5517 u26 26),Z1873,Z1873⟩,⟨Z2700,(R Z6128 u94 94),Z2700,Z2700⟩,⟨Z3335,(R Z6835 u94 94),Z3335,Z3335⟩⟩,⟨⟨Z1075,(R (R Z5162 u78 78) u102 102),Z1075,Z1075⟩,⟨(R Z2134 u106 106),Z5606,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6334,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3620,Z7135,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7168,(R u65 Z24 65)⟩,⟨Z1167,(R Z5205 u84 84),Z1167,Z1167⟩,⟨Z2155,(R (R Z5663 u36 36) u102 102),Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z6442,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102),Z3864,Z7631,(R (R (R (R u70 Z297 70) u72 72) u78 78) u102 102)⟩,⟨Z1412,(R (R Z5280 u84 84) u102 102),Z1412,Z1412⟩,⟨Z2363,(R (R Z5755 u36 36) u102 102),Z2363,Z2363⟩,⟨Z3097,Z6588,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4815 u26 26) u72 72),Z7757,(R u76 Z612 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5430 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z5869,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3249 127),Z6732,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R Z5101 u78 78),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z1929,(R Z5539 u26 26),Z1929,Z1929⟩,⟨Z2756,Z6160,Z2756,Z2756⟩,⟨Z3460,(R Z6877 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3730,Z7353,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5223 u26 26) u84 84),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R Z2240 u108 108),(R Z5692 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z6482,Z2986,Z2986⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4195 u84 84),Z7651,(R (R Z374 u6 6) u24 24)⟩,⟨Z1456,(R Z5300 u84 84),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5771 u36 36) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3127 63),Z6616,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z677,(R (R Z4849 u36 36) u72 72),Z7794,Z677⟩,⟨Z1785,Z5462,Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z5995,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3267 63),(R Z6774 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z969,(R (R Z5128 u36 36) u78 78),Z969,Z969⟩,⟨(R u104 Z2009 104),(R (R Z5559 u26 26) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2794,Z6258,Z2794,Z2794⟩,⟨Z3536,(R Z7071 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7422,(R u65 Z127 65)⟩,⟨Z1317,(R Z5243 u84 84),Z1317,Z1317⟩,⟨Z2318,(R Z5722 u102 102),Z2318,Z2318⟩,⟨(R Z3015 u106 106),(R Z6531 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4757 u72 72) u78 78),Z7686,(R u65 Z450 65)⟩,⟨Z1508,(R Z5329 u26 26),Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R (R Z5796 u102 102) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3177,Z6666,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4867 u36 36) u72 72),Z7841,(R u15 Z739 15)⟩,⟨(R u104 Z1845 104),(R Z5493 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2679,Z6024,Z2679,Z2679⟩,⟨(R u127 Z3299 127),Z6821,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z1048 u17 17),(R (R Z5149 u36 36) u78 78),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2093,(R Z5582 u26 26),Z2093,Z2093⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R Z7122 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3827,Z7486,(R u1 Z206 1)⟩,⟨Z1370,(R Z5263 u84 84),Z1370,Z1370⟩,⟨Z2347,Z5739,Z2347,Z2347⟩,⟨(R u127 Z3063 127),Z6557,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4783 u72 72) u84 84),(R (R Z7724 u94 94) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5376 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z5819 u106 106),Z2541,Z2541⟩,⟨Z3224,Z6689,Z3224,Z3224⟩⟩,⟨⟨Z758,(R (R Z5071 u78 78) u84 84),Z758,Z758⟩,⟨Z1880,(R (R Z5522 u26 26) u36 36),Z1880,Z1880⟩,⟨(R u49 Z2713 49),Z6135,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3359,Z6840,Z3359,Z3359⟩⟩,⟨⟨Z1085,(R Z5168 u78 78),Z1085,Z1085⟩,⟨Z2139,(R Z5615 u36 36),Z2139,Z2139⟩,⟨(R u104 Z2897 104),Z6346,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3637,Z7146,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7151,(R u1 Z4 1)⟩,⟨(R u88 (R u70 Z1118 70) 88),(R (R Z5175 u78 78) u106 106),(R u88 (R u70 Z1118 70) 88),(R u88 (R u70 Z1118 70) 88)⟩,⟨Z2144,(R Z5636 u106 106),Z2144,Z2144⟩,⟨(R u88 Z2903 88),Z6411,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3832,(R Z7585 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1382,(R (R (R Z5268 u36 36) u84 84) u102 102),Z1382,Z1382⟩,⟨Z2352,Z5744,Z2352,Z2352⟩,⟨Z3083,Z6563,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4803 u36 36) u72 72),(R Z7730 u94 94),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),Z5417,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),(R Z5841 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3229 u94 94),Z6696,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5079 u78 78) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R Z5528 u26 26),Z1896,Z1896⟩,⟨(R u113 Z2731 113),Z6146,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,Z6846,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,Z7297,(R u65 Z34 65)⟩,⟨(R u88 Z1223 88),(R Z5210 u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2211,(R Z5671 u36 36),Z2211,Z2211⟩,⟨(R u113 Z2952 113),Z6455,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R Z7639 u94 94),(R u15 Z305 15)⟩,⟨Z1424,(R (R Z5285 u84 84) u106 106),Z1424,Z1424⟩,⟨Z2368,(R (R Z5760 u36 36) u102 102),Z2368,Z2368⟩,⟨Z3110,Z6594,Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4822 u26 26) u72 72),(R Z7762 u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1733 u36 36),(R Z5445 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2598 49),Z5959,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3254 127),Z6742,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z934,(R (R (R Z5106 u26 26) u78 78) u102 102),Z934,Z934⟩,⟨(R (R Z1947 u6 6) u40 40),(R (R Z5547 u26 26) u36 36),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2769,Z6168,Z2769,Z2769⟩,⟨Z3489,Z6882,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,Z7361,(R u1 Z90 1)⟩,⟨Z1264,(R (R (R Z5228 u26 26) u84 84) u106 106),Z1264,Z1264⟩,⟨Z2254,(R (R Z5710 u36 36) u106 106),Z2254,Z2254⟩,⟨(R Z2991 u26 26),(R Z6496 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z406,(R Z4419 u26 26),(R Z7673 u108 108),Z406⟩,⟨Z1490,(R Z5305 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5777 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),Z6624,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R Z4854 u72 72),(R Z7809 u108 108),Z694⟩,⟨Z1791,(R Z5472 u36 36),Z1791,Z1791⟩,⟨Z2656,Z6006,Z2656,Z2656⟩,⟨(R u63 Z3272 63),(R Z6782 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z979,(R (R Z5138 u36 36) u78 78),Z979,Z979⟩,⟨(R u104 Z2073 104),(R Z5565 u26 26),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2804 u102 102),Z6272,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3557,(R Z7107 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z7444,Z141⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5249 u84 84) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2328,Z5727,Z2328,Z2328⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z4770 u26 26) u72 72) u84 84),(R Z7694 u94 94),(R (R Z480 u12 12) u26 26)⟩,⟨Z1516,(R Z5338 u26 26),Z1516,Z1516⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5801 u102 102) u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3196,Z6672,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5058 u78 78) u84 84),(R Z7846 u108 108),(R u79 Z745 79)⟩,⟨Z1854,Z5508,Z1854,Z1854⟩,⟨Z2690,Z6110,Z2690,Z2690⟩,⟨Z3319,Z6827,Z3319,Z3319⟩⟩,⟨⟨Z1058,(R (R Z5155 u36 36) u78 78),Z1058,Z1058⟩,⟨Z2108,(R Z5589 u102 102),Z2108,Z2108⟩,⟨Z2855,Z6311,Z2855,Z2855⟩,⟨Z3613,(R Z7127 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7161,(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R Z5186 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,Z5655,Z2148,Z2148⟩,⟨(R u49 Z2914 49),Z6428,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7596,(R u65 Z233 65)⟩,⟨Z1390,(R (R Z5273 u36 36) u84 84),Z1390,Z1390⟩,⟨Z2356,Z5748,Z2356,Z2356⟩,⟨Z3088,Z6568,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z593 76),(R Z4807 u72 72),Z7738,(R u76 Z593 76)⟩,⟨(R u88 Z1649 88),(R (R Z5421 u26 26) u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5846 u106 106),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3235 63),Z6703,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5092 u36 36) u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1913,(R (R Z5532 u26 26) u36 36),Z1913,Z1913⟩,⟨(R u113 Z2739 113),(R Z6151 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3418,Z6860,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7333,(R u1 Z39 1)⟩,⟨(R u88 (R Z1232 u72 72) 88),(R Z5214 u84 84),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨Z2229,(R Z5676 u102 102),Z2229,Z2229⟩,⟨(R u113 Z2958 113),Z6464,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7643,(R u15 Z320 15)⟩,⟨(R u76 Z1432 76),(R Z5291 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z5764 u36 36),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3119,Z6600,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R Z4827 u72 72),Z7767,(R u15 Z634 15)⟩,⟨Z1754,Z5453,Z1754,Z1754⟩,⟨(R u113 Z2622 113),Z5970,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3258 127),Z6747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z960,(R (R Z5110 u26 26) u78 78),Z960,Z960⟩,⟨Z1989,(R (R Z5551 u26 26) u102 102),Z1989,Z1989⟩,⟨Z2776,Z6246,Z2776,Z2776⟩,⟨Z3496,Z7059,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,Z7385,(R u1 Z103 1)⟩,⟨Z1274,(R (R Z5233 u26 26) u84 84),Z1274,Z1274⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5715 u36 36),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3002,(R (R Z6515 u94 94) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),Z4539,(R Z7679 u108 108),(R u65 Z434 65)⟩,⟨(R Z1495 u94 94),(R Z5310 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2477,(R Z5784 u36 36),Z2477,Z2477⟩,⟨(R u127 Z3154 127),(R Z6654 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4858 u72 72),Z7816,(R u15 Z726 15)⟩,⟨Z1808,(R Z5479 u102 102),Z1808,Z1808⟩,⟨Z2665,Z6015,Z2665,Z2665⟩,⟨(R u127 Z3292 127),Z6791,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u18 Z986 18),(R Z5142 u78 78),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R (R Z5569 u26 26) u106 106),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u63 Z2814 63),Z6278,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3572,(R Z7113 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3799,Z7451,(R (R Z165 u12 12) u36 36)⟩,⟨Z1343,(R Z5256 u84 84),Z1343,Z1343⟩,⟨Z2338,Z5731,Z2338,Z2338⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4774 u36 36) u72 72) u84 84),(R Z7708 u94 94),(R Z484 u26 26)⟩,⟨(R Z1525 u26 26),(R Z5354 u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2528 113),(R Z5807 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3201,(R Z6678 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5062 u78 78) u84 84),Z7850,(R u79 Z749 79)⟩,⟨(R u104 Z1863 104),(R (R Z5512 u26 26) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2697 u84 84),Z6123,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3325,(R Z6831 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1070,(R (R Z5159 u78 78) u102 102),Z1070,Z1070⟩,⟨(R Z2130 u106 106),(R Z5601 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2880 u40 40),Z6326,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3617,(R Z7132 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7165 u108 108),(R u65 Z21 65)⟩,⟨(R u88 Z1161 88),(R Z5196 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2152,Z5660,Z2152,Z2152⟩,⟨(R u49 Z2926 49),Z6436,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u78 78),Z3861,(R Z7626 u108 108),(R (R (R u70 Z294 70) u72 72) u78 78)⟩,⟨Z1399,(R (R Z5277 u84 84) u102 102),Z1399,Z1399⟩,⟨Z2360,Z5752,Z2360,Z2360⟩,⟨Z3094,(R Z6582 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z603 76),(R Z4812 u72 72),(R Z7754 u108 108),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5427 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5851 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3244 63),Z6708,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u26 26),(R Z5098 u78 78),(R (R u18 (R Z885 u17 17) 18) u26 26),(R (R u18 (R Z885 u17 17) 18) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5536 u26 26),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6156,Z2750,Z2750⟩,⟨Z3455,Z6871,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3725,(R Z7343 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1248,(R Z5220 u84 84),Z1248,Z1248⟩,⟨(R Z2236 u108 108),(R Z5689 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2976,(R Z6476 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7648,(R u79 Z344 79)⟩,⟨(R Z1442 u84 84),(R (R Z5296 u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R Z5768 u36 36) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R Z3123 u108 108),(R Z6611 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4840 u72 72) u102 102),Z7784,(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),Z5458,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),Z5991,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3263 127),Z6769,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5114 u26 26) u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2004 104),(R (R Z5556 u26 26) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2781,Z6254,Z2781,Z2781⟩,⟨Z3522,Z7065,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,Z7395,(R u65 Z117 65)⟩,⟨Z1285,(R (R Z5237 u36 36) u84 84),Z1285,Z1285⟩,⟨Z2313,(R Z5719 u102 102),Z2313,Z2313⟩,⟨(R Z3012 u106 106),(R Z6524 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4753 u72 72) u78 78),Z7683,(R u65 Z446 65)⟩,⟨Z1502,(R Z5320 u106 106),Z1502,Z1502⟩,⟨(R u104 Z2495 104),(R Z5788 u36 36),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3165 127),Z6662,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4864 u36 36) u72 72),(R Z7836 u108 108),(R u15 Z731 15)⟩,⟨Z1814,(R Z5490 u106 106),Z1814,Z1814⟩,⟨(R Z2671 u36 36),Z6019,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3296 127),(R Z6818 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z1044 u17 17),(R Z5146 u78 78),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2086,(R Z5574 u26 26),Z2086,Z2086⟩,⟨(R u127 Z2834 127),Z6287,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3585,(R Z7118 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3817,(R Z7480 u108 108),(R u76 Z182 76)⟩,⟨Z1364,(R Z5260 u84 84),Z1364,Z1364⟩,⟨Z2343,(R Z5735 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3057 127),Z6554,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4780 u72 72) u84 84),(R Z7720 u94 94),(R (R Z510 u78 78) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5369,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5815 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3214,(R Z6683 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5066 u78 78) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1874,(R Z5519 u26 26),Z1874,Z1874⟩,⟨(R u49 Z2705 49),Z6130,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3351,(R Z6836 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z1076,(R (R Z5163 u78 78) u102 102),Z1076,Z1076⟩,⟨Z2135,Z5607,Z2135,Z2135⟩,⟨(R (R Z2885 u24 24) u40 40),Z6336,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3632,Z7136,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7169,(R u65 Z25 65)⟩,⟨Z1181,(R Z5206 u84 84),Z1181,Z1181⟩,⟨Z2156,(R Z5664 u36 36),Z2156,Z2156⟩,⟨(R u113 Z2940 113),Z6446,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u102 102),Z3866,Z7632,(R (R (R u70 Z298 70) u78 78) u102 102)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5281 u84 84) u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2364,(R (R Z5756 u36 36) u102 102),Z2364,Z2364⟩,⟨Z3099,Z6589,Z3099,Z3099⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R (R Z4816 u26 26) u36 36) u72 72),Z7758,(R (R u76 Z613 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5439,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),Z5883,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3250 127),(R Z6737 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R Z5102 u26 26) u78 78),(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z1930,(R Z5540 u26 26),Z1930,Z1930⟩,⟨Z2764,Z6162,Z2764,Z2764⟩,⟨Z3463,Z6878,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3732,Z7356,(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z5224 u26 26) u84 84),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2241,Z5704,Z2241,Z2241⟩,⟨(R Z2987 u26 26),Z6488,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z4211 u84 84),(R Z7655 u108 108),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1465,(R Z5301 u84 84),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5772 u36 36) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3128 63),Z6618,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z683,(R (R Z4850 u72 72) u102 102),Z7795,Z683⟩,⟨(R Z1786 u36 36),Z5463,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z5996,Z2645,Z2645⟩,⟨(R u63 Z3268 63),Z6775,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u18 Z972 18),(R (R Z5129 u78 78) u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2029,(R Z5561 u26 26),Z2029,Z2029⟩,⟨Z2797,Z6260,Z2797,Z2797⟩,⟨Z3539,Z7079,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7424,(R u65 Z128 65)⟩,⟨Z1318,(R Z5244 u84 84),Z1318,Z1318⟩,⟨Z2319,(R Z5723 u102 102),Z2319,Z2319⟩,⟨(R Z3016 u106 106),Z6534,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4759 u72 72) u78 78) u102 102),Z7687,(R u65 Z452 65)⟩,⟨Z1509,(R (R Z5330 u26 26) u36 36),Z1509,Z1509⟩,⟨(R u49 Z2511 49),(R (R Z5797 u102 102) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3182,Z6667,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4869 u72 72) u102 102) u106 106),Z7842,(R u15 Z741 15)⟩,⟨Z1847,Z5503,Z1847,Z1847⟩,⟨Z2681,Z6026,Z2681,Z2681⟩,⟨(R u127 Z3300 127),Z6823,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1051,(R (R (R Z5150 u36 36) u78 78) u106 106),Z1051,Z1051⟩,⟨Z2102,(R Z5583 u26 26),Z2102,Z2102⟩,⟨(R u127 Z2847 127),Z6298,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3598,(R (R Z7123 u94 94) u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3828,Z7487,(R u1 Z211 1)⟩,⟨Z1371,(R Z5264 u84 84),Z1371,Z1371⟩,⟨Z2348,Z5740,Z2348,Z2348⟩,⟨Z3068,Z6558,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4785 u26 26) u72 72),(R (R Z7726 u94 94) u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5378 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5820 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3225 u94 94),Z6691,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5072 u78 78) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1881,(R (R Z5523 u26 26) u102 102),Z1881,Z1881⟩,⟨(R u49 Z2717 49),Z6136,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3366,Z6842,Z3366,Z3366⟩⟩,⟨⟨(R u18 Z1094 18),(R Z5170 u78 78),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2140,(R Z5616 u36 36),Z2140,Z2140⟩,⟨(R u88 Z2898 88),Z6402,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3639,(R Z7147 u108 108),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7158 u108 108),(R u1 Z5 1)⟩,⟨Z1129,(R (R Z5176 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2145,Z5648,Z2145,Z2145⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6412,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3842,(R Z7587 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1387,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1387,Z1387⟩,⟨Z2353,Z5745,Z2353,Z2353⟩,⟨Z3085,Z6564,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4804 u72 72) u102 102),(R Z7731 u94 94),(R u79 Z555 79)⟩,⟨Z1629,(R Z5418 u26 26),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R Z5843 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3232 63),Z6699,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5086 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5529 u26 26),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6147,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,Z6847,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7304,Z35⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5211 u84 84),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2212,(R Z5672 u102 102),Z2212,Z2212⟩,⟨(R u113 Z2953 113),Z6456,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R Z7640 u94 94),(R u15 Z308 15)⟩,⟨(R u76 Z1426 76),(R Z5288 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2369,(R (R Z5761 u36 36) u106 106),Z2369,Z2369⟩,⟨Z3112,Z6595,Z3112,Z3112⟩⟩,⟨⟨Z618,(R (R Z4823 u26 26) u72 72),Z7763,Z618⟩,⟨(R Z1735 u36 36),Z5446,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2609 49),Z5960,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3255 127),(R Z6743 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z935,(R (R Z5107 u26 26) u78 78),Z935,Z935⟩,⟨(R (R Z1948 u6 6) u40 40),(R (R Z5548 u26 26) u36 36),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨Z2773,Z6234,Z2773,Z2773⟩,⟨Z3491,Z6883,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7368,(R u1 Z91 1)⟩,⟨Z1265,(R (R Z5230 u26 26) u84 84),Z1265,Z1265⟩,⟨(R Z2263 u36 36),(R Z5711 u36 36),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2992,(R Z6500 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4511,Z7674,(R u1 Z414 1)⟩,⟨Z1492,(R Z5307 u84 84),Z1492,Z1492⟩,⟨Z2454,(R Z5781 u36 36),Z2454,Z2454⟩,⟨(R u127 Z3151 127),Z6626,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4855 u72 72),(R Z7810 u108 108),(R Z695 u6 6)⟩,⟨Z1796,(R (R Z5474 u102 102) u106 106),Z1796,Z1796⟩,⟨Z2658,Z6007,Z2658,Z2658⟩,⟨(R u63 Z3273 63),Z6783,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z980,(R (R Z5139 u78 78) u102 102),Z980,Z980⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5566 u26 26) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2806,(R Z6274 u108 108),Z2806,Z2806⟩,⟨Z3559,Z7108,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z147,Z3774,Z7445,Z147⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5251 u84 84) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2329,Z5728,Z2329,Z2329⟩,⟨(R u63 Z3030 63),Z6540,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4771 u72 72) u84 84),(R Z7695 u94 94),(R Z481 u12 12)⟩,⟨Z1520,(R Z5339 u26 26),Z1520,Z1520⟩,⟨(R u113 Z2525 113),(R Z5802 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3197,(R Z6674 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5059 u26 26) u78 78) u84 84),(R Z7847 u108 108),(R u79 Z746 79)⟩,⟨(R u104 Z1856 104),(R Z5509 u26 26),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2694,Z6112,Z2694,Z2694⟩,⟨Z3320,Z6828,Z3320,Z3320⟩⟩,⟨⟨Z1059,(R (R Z5156 u36 36) u78 78),Z1059,Z1059⟩,⟨Z2109,(R Z5591 u106 106),Z2109,Z2109⟩,⟨Z2859,Z6312,Z2859,Z2859⟩,⟨Z3614,Z7128,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3665,Z7162,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1154 u24 24),(R Z5189 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2149,(R Z5656 u106 106),Z2149,Z2149⟩,⟨(R u49 Z2917 49),(R Z6430 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7604,(R u65 Z237 65)⟩,⟨Z1392,(R (R Z5274 u36 36) u84 84),Z1392,Z1392⟩,⟨Z2357,Z5749,Z2357,Z2357⟩,⟨Z3091,Z6570,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z594 76),(R Z4809 u72 72),(R Z7743 u108 108),(R u76 Z594 76)⟩,⟨(R u88 Z1650 88),(R (R Z5422 u26 26) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5847 u106 106),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3237 63),Z6704,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5093 u78 78) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R (R Z5533 u26 26) u102 102),Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z6152 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3420,Z6861,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3718,(R Z7338 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z5215 u84 84) u106 106),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2230,(R Z5677 u102 102),Z2230,Z2230⟩,⟨Z2965,Z6472,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7644,(R u79 Z340 79)⟩,⟨Z1433,(R (R Z5292 u84 84) u106 106),Z1433,Z1433⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5765 u36 36),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3120 u108 108),Z6607,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4832 u72 72),Z7768,(R u79 Z656 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5454 u36 36),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2623 113),Z5978,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3259 127),Z6764,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z961,(R (R Z5111 u26 26) u78 78),Z961,Z961⟩,⟨(R Z1999 u40 40),(R (R (R Z5552 u26 26) u102 102) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2777,Z6248,Z2777,Z2777⟩,⟨Z3498,Z7060,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7389 u108 108),(R u1 Z104 1)⟩,⟨Z1280,(R (R Z5234 u26 26) u84 84),Z1280,Z1280⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5716 u36 36),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3004,(R Z6520 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z437 65),Z4547,(R Z7680 u108 108),(R u65 Z437 65)⟩,⟨(R Z1496 u94 94),(R Z5311 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2478 u40 40),(R Z5785 u36 36),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3162 127),(R Z6655 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4859 u36 36) u72 72) u102 102),(R Z7833 u108 108),(R u15 Z727 15)⟩,⟨Z1809,(R Z5480 u102 102),Z1809,Z1809⟩,⟨(R Z2668 u36 36),Z6016,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3293 127),(R Z6807 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z990,(R Z5143 u78 78),Z990,Z990⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R (R Z5570 u26 26) u106 106),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R u63 Z2815 63),Z6280,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,Z7115,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3800,Z7458,(R (R Z166 u12 12) u36 36)⟩,⟨Z1345,(R Z5257 u84 84),Z1345,Z1345⟩,⟨Z2340,(R Z5732 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3050 127),(R Z6550 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R (R Z4775 u72 72) u84 84) u102 102),(R Z7709 u94 94),(R (R Z485 u12 12) u26 26)⟩,⟨Z1553,(R Z5363 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z5810 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3203,(R Z6679 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5063 u36 36) u78 78) u84 84),Z7852,(R u79 Z750 79)⟩,⟨(R Z1868 u108 108),(R (R Z5514 u26 26) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2698 u84 84),Z6124,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3326,(R Z6833 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1071,(R (R Z5160 u78 78) u102 102),Z1071,Z1071⟩,⟨(R Z2131 u106 106),Z5604,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6330 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3618,Z7133,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7166 u108 108),(R u65 Z22 65)⟩,⟨(R u88 Z1162 88),(R Z5197 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2153,Z5661,Z2153,Z2153⟩,⟨(R u49 Z2927 49),Z6438,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102),Z3862,Z7627,(R (R (R (R u70 Z295 70) u72 72) u78 78) u102 102)⟩,⟨Z1401,(R (R (R Z5278 u84 84) u102 102) u106 106),Z1401,Z1401⟩,⟨Z2361,(R (R Z5753 u36 36) u102 102),Z2361,Z2361⟩,⟨Z3095,(R Z6583 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4813 u26 26) u72 72),Z7755,(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5428 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z5853,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3247 63),Z6710,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u26 26),(R Z5099 u78 78),(R (R u18 (R Z886 u17 17) 18) u26 26),(R (R u18 (R Z886 u17 17) 18) u26 26)⟩,⟨(R Z1922 u102 102),(R Z5537 u26 26),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6158,Z2753,Z2753⟩,⟨Z3456,Z6873,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R Z7344 u94 94),(R u65 Z63 65)⟩,⟨Z1251,(R Z5221 u84 84),Z1251,Z1251⟩,⟨(R Z2237 u108 108),(R Z5690 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2977,Z6478,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),(R Z4007 u72 72),Z7649,(R u79 Z346 79)⟩,⟨Z1447,(R (R Z5297 u84 84) u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5769 u36 36) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3124,(R Z6612 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R Z4844 u72 72),(R Z7788 u108 108),(R u79 Z660 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5460,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z5992,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3265 63),Z6770,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5116 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2006 104),(R (R Z5557 u26 26) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2788,Z6255,Z2788,Z2788⟩,⟨Z3524,Z7067,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7396,(R u65 Z118 65)⟩,⟨Z1286,(R (R Z5238 u84 84) u102 102),Z1286,Z1286⟩,⟨Z2316,(R Z5720 u102 102),Z2316,Z2316⟩,⟨Z3013,(R Z6527 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4754 u26 26) u72 72) u78 78),Z7684,(R u65 Z447 65)⟩,⟨Z1503,(R Z5327 u26 26),Z1503,Z1503⟩,⟨(R Z2503 u108 108),(R (R Z5789 u102 102) u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3166 127),Z6663,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4865 u36 36) u72 72),Z7837,(R u15 Z732 15)⟩,⟨Z1815,(R Z5491 u106 106),Z1815,Z1815⟩,⟨(R Z2673 u36 36),Z6022,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3297 127),Z6819,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z1045 u17 17),(R Z5147 u78 78),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2089,(R Z5577 u26 26),Z2089,Z2089⟩,⟨(R u127 Z2837 127),Z6288,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z7119 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3823,Z7483,(R (R Z190 u72 72) u84 84)⟩,⟨Z1366,(R (R Z5261 u84 84) u106 106),Z1366,Z1366⟩,⟨Z2344,(R Z5736 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3061 127),Z6555,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R (R Z4781 u72 72) u84 84),(R Z7722 u94 94),Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5371,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5817 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3215,(R Z6684 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5069 u78 78) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1875,(R Z5520 u26 26),Z1875,Z1875⟩,⟨(R u49 Z2706 49),Z6131,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3352,(R Z6837 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u18 Z1081 18),(R (R Z5164 u78 78) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2137,(R (R Z5610 u36 36) u106 106),Z2137,Z2137⟩,⟨(R u88 Z2892 88),Z6338,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3633,Z7142,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,Z7170,(R u65 Z28 65)⟩,⟨(R u88 Z1210 88),(R Z5207 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2189,(R Z5668 u36 36),Z2189,Z2189⟩,⟨(R u113 Z2943 113),Z6448,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102),Z3868,(R Z7633 u94 94),(R (R (R (R u70 Z299 70) u72 72) u78 78) u102 102)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5282 u84 84) u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2365,(R (R Z5757 u36 36) u102 102),Z2365,Z2365⟩,⟨Z3101,Z6590,Z3101,Z3101⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R (R Z4817 u26 26) u72 72) u102 102),(R Z7759 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z5895,Z2594,Z2594⟩,⟨(R u127 Z3251 127),Z6738,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z917,(R (R Z5103 u26 26) u78 78),Z917,Z917⟩,⟨Z1932,(R Z5541 u26 26),Z1932,Z1932⟩,⟨Z2765,Z6163,Z2765,Z2765⟩,⟨Z3464,Z6879,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7357 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5225 u26 26) u36 36) u84 84),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2243,Z5707,Z2243,Z2243⟩,⟨(R Z2988 u26 26),Z6490,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R Z4246 u84 84),Z7657,(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1470,(R Z5302 u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5773 u36 36) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3136 63),Z6620,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z690,(R Z4851 u72 72),(R Z7803 u108 108),Z690⟩,⟨(R Z1787 u36 36),(R Z5465 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z5998,Z2647,Z2647⟩,⟨(R u63 Z3269 63),Z6776,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z5131 u78 78) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 Z2061 104),(R Z5562 u26 26),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2800 u102 102),Z6262,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3542,Z7080,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,Z7426,(R u65 Z129 65)⟩,⟨Z1324,(R Z5246 u84 84),Z1324,Z1324⟩,⟨Z2321,(R Z5724 u102 102),Z2321,Z2321⟩,⟨(R Z3017 u106 106),Z6535,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z459,(R (R Z4764 u72 72) u78 78),(R Z7689 u94 94),Z459⟩,⟨Z1510,(R (R Z5331 u26 26) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z5798 u102 102) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3186,Z6668,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4885 u72 72) u106 106),(R Z7843 u108 108),(R u79 Z742 79)⟩,⟨Z1848,Z5504,Z1848,Z1848⟩,⟨Z2684,Z6027,Z2684,Z2684⟩,⟨Z3316,(R Z6824 u108 108),Z3316,Z3316⟩⟩,⟨⟨Z1052,(R (R Z5152 u36 36) u78 78),Z1052,Z1052⟩,⟨Z2104,(R Z5584 u26 26),Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6302,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3601,(R Z7124 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,Z7568,(R u1 Z213 1)⟩,⟨Z1375,(R Z5265 u84 84),Z1375,Z1375⟩,⟨Z2349,Z5741,Z2349,Z2349⟩,⟨Z3071,Z6559,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4788 u72 72),(R Z7727 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5381 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5822 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3226 u94 94),Z6692,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5074 u26 26) u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1887,(R (R Z5525 u26 26) u106 106),Z1887,Z1887⟩,⟨(R u49 Z2718 49),Z6138,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3392,(R Z6843 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u88 (R u70 Z1105 70) 88),(R (R Z5172 u78 78) u106 106),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z2141,(R (R Z5618 u102 102) u106 106),Z2141,Z2141⟩,⟨(R u104 Z2899 104),Z6404,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3641,Z7148,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7159,(R u1 Z8 1)⟩,⟨Z1141,(R (R Z5177 u78 78) u106 106),Z1141,Z1141⟩,⟨Z2146,(R Z5653 u36 36),Z2146,Z2146⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6414,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3847,Z7594,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1388,(R (R Z5271 u36 36) u84 84),Z1388,Z1388⟩,⟨Z2354,Z5746,Z2354,Z2354⟩,⟨Z3086,Z6566,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4805 u72 72),Z7733,(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R Z5419 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5844 u106 106),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3233 63),Z6700,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5088 u26 26) u78 78),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,(R Z5530 u26 26),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6148,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3412,Z6853,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,Z7331,(R u1 Z37 1)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5212 u36 36) u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2214,(R (R Z5673 u102 102) u106 106),Z2214,Z2214⟩,⟨(R u113 Z2955 113),Z6460,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7641 u94 94),(R u15 Z309 15)⟩,⟨Z1427,(R Z5289 u84 84),Z1427,Z1427⟩,⟨Z2377,(R Z5762 u36 36),Z2377,Z2377⟩,⟨Z3115,Z6596,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4824 u26 26) u72 72),Z7765,(R u15 Z621 15)⟩,⟨(R Z1736 u36 36),(R Z5447 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z5966,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3256 127),Z6745,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z940 u17 17),(R (R (R Z5108 u26 26) u78 78) u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R Z5549 u26 26) u36 36),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨Z2774,Z6242,Z2774,Z2774⟩,⟨Z3493,(R Z7057 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R Z7372 u108 108),(R u1 Z92 1)⟩,⟨Z1267,(R (R Z5231 u26 26) u84 84),Z1267,Z1267⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5713 u36 36),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2995,(R Z6503 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z415 1),(R Z4519 u102 102),Z7677,(R u1 Z415 1)⟩,⟨Z1493,(R Z5308 u84 84),Z1493,Z1493⟩,⟨(R Z2475 u40 40),(R Z5782 u36 36),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3152 127),Z6627,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4856 u72 72),(R Z7811 u108 108),(R Z696 u6 6)⟩,⟨Z1797,(R Z5477 u102 102),Z1797,Z1797⟩,⟨Z2660,(R Z6011 u108 108),Z2660,Z2660⟩,⟨(R u63 Z3274 63),Z6789,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u18 Z984 18),(R Z5140 u78 78),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5567 u26 26) u106 106),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z2808 63),(R Z6275 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3560,Z7110,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z153,Z3793,(R Z7448 u108 108),Z153⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5254 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2330,Z5729,Z2330,Z2330⟩,⟨(R u63 Z3037 63),Z6546,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4772 u72 72) u84 84),(R Z7696 u94 94),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1521 u26 26),Z5340,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2526 113),(R Z5803 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3198,(R Z6675 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5060 u78 78) u84 84),(R Z7848 u108 108),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),(R Z5510 u26 26),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2695 u84 84),Z6118,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3322,(R Z6829 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1063,(R (R Z5157 u78 78) u102 102),Z1063,Z1063⟩,⟨Z2121,(R Z5598 u36 36),Z2121,Z2121⟩,⟨Z2860,Z6314,Z2860,Z2860⟩,⟨Z3615,Z7129,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R Z7163 u108 108),(R u65 Z19 65)⟩,⟨(R u88 Z1156 88),(R Z5192 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2150,Z5657,Z2150,Z2150⟩,⟨(R u49 Z2920 49),(R Z6431 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7611,(R u65 Z238 65)⟩,⟨Z1393,(R (R Z5275 u36 36) u84 84),Z1393,Z1393⟩,⟨Z2358,Z5750,Z2358,Z2358⟩,⟨Z3092,Z6572,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z599 76),(R Z4810 u72 72),Z7745,(R u76 Z599 76)⟩,⟨(R Z1655 u94 94),(R Z5423 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2568 113),(R Z5849 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3238 63),Z6706,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5094 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5534 u26 26),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6154,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3451,(R Z6869 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7340,(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),(R Z5218 u84 84),(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨Z2231,(R Z5678 u102 102),Z2231,Z2231⟩,⟨Z2968,(R Z6474 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7646,(R u79 Z341 79)⟩,⟨(R u76 Z1436 76),(R (R Z5294 u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5766 u36 36),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3121 u108 108),Z6608,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4836 u72 72),(R Z7771 u108 108),(R u79 Z657 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5455 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),(R Z5985 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3260 127),Z6767,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z962,(R (R Z5112 u26 26) u78 78),Z962,Z962⟩,⟨(R Z2001 u40 40),(R (R Z5554 u26 26) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2778,(R Z6250 u94 94),Z2778,Z2778⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7391 u108 108),(R u65 Z115 65)⟩,⟨Z1282,(R Z5235 u84 84),Z1282,Z1282⟩,⟨Z2295,(R Z5717 u102 102),Z2295,Z2295⟩,⟨Z3006,(R Z6522 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z440 65),(R Z4663 u106 106),(R Z7681 u108 108),(R u65 Z440 65)⟩,⟨(R Z1497 u94 94),(R Z5312 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u40 40),(R Z5786 u36 36),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3163 127),(R Z6656 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4861 u36 36) u72 72) u106 106),(R Z7834 u108 108),(R u15 Z728 15)⟩,⟨Z1812,(R Z5481 u106 106),Z1812,Z1812⟩,⟨Z2669,Z6017,Z2669,Z2669⟩,⟨(R u127 Z3294 127),Z6814,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1023,(R Z5144 u78 78),Z1023,Z1023⟩,⟨Z2083,(R (R Z5571 u26 26) u106 106),Z2083,Z2083⟩,⟨(R u63 Z2821 63),Z6282,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3578,Z7116,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3810,(R Z7463 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨Z1355,(R (R Z5258 u36 36) u84 84),Z1355,Z1355⟩,⟨Z2341,(R Z5733 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3051 127),(R Z6551 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4776 u72 72) u84 84),(R Z7710 u94 94),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5364 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5812 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3208,(R Z6680 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5064 u78 78) u84 84) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5515 u26 26),Z1871,Z1871⟩,⟨(R Z2699 u84 84),(R Z6126 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3327,(R (R Z6834 u94 94) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1072,(R (R Z5161 u78 78) u102 102),Z1072,Z1072⟩,⟨(R Z2133 u106 106),Z5605,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6331 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3619,Z7134,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7167,(R u65 Z23 65)⟩,⟨(R u88 Z1165 88),(R (R Z5199 u84 84) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2154,Z5662,Z2154,Z2154⟩,⟨(R u49 Z2930 49),Z6440,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3863,Z7630,(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1403,(R (R Z5279 u84 84) u102 102),Z1403,Z1403⟩,⟨Z2362,(R (R (R Z5754 u36 36) u102 102) u106 106),Z2362,Z2362⟩,⟨Z3096,(R Z6584 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4814 u26 26) u72 72),Z7756,(R u76 Z608 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5429 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z5865,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3248 127),Z6711,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z5100 u78 78),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1923,(R Z5538 u26 26),Z1923,Z1923⟩,⟨Z2755,Z6159,Z2755,Z2755⟩,⟨Z3458,(R Z6875 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7350 u94 94),(R u65 Z65 65)⟩,⟨Z1254,(R (R Z5222 u26 26) u84 84),Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R Z5691 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2979,Z6480,Z2979,Z2979⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4154 u78 78) u102 102),Z7650,(R Z349 u72 72)⟩,⟨Z1452,(R Z5299 u84 84),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5770 u36 36) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3125 63),Z6615,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4848 u72 72),Z7791,(R Z669 u78 78)⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z5994,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3266 63),Z6771,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5118 u78 78) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2007 104),(R (R Z5558 u26 26) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2790,Z6256,Z2790,Z2790⟩,⟨Z3525,Z7070,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7397,(R u65 Z126 65)⟩,⟨Z1287,(R (R Z5240 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2317,(R Z5721 u102 102),Z2317,Z2317⟩,⟨(R Z3014 u106 106),(R Z6530 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4756 u72 72) u78 78),Z7685,(R u65 Z449 65)⟩,⟨Z1504,(R Z5328 u26 26),Z1504,Z1504⟩,⟨(R u49 Z2509 49),(R Z5792 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3175,Z6664,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4866 u36 36) u72 72),Z7839,(R u15 Z735 15)⟩,⟨Z1817,(R Z5492 u106 106),Z1817,Z1817⟩,⟨Z2678,Z6023,Z2678,Z2678⟩,⟨(R u127 Z3298 127),Z6820,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z1046 u17 17),(R (R (R Z5148 u36 36) u78 78) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2090,(R Z5581 u26 26),Z2090,Z2090⟩,⟨(R u127 Z2840 127),Z6290,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z7120 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3826,Z7484,Z194⟩,⟨Z1369,(R Z5262 u84 84),Z1369,Z1369⟩,⟨Z2345,(R Z5737 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3062 127),Z6556,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4782 u72 72) u84 84),(R (R Z7723 u94 94) u108 108),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5372,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z5818 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3220,(R Z6686 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5070 u78 78) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1879,(R Z5521 u26 26),Z1879,Z1879⟩,⟨(R u49 Z2707 49),Z6132,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3357,(R Z6838 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u18 Z1083 18),(R (R Z5165 u78 78) u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2138,(R Z5614 u36 36),Z2138,Z2138⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6343,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3635,Z7144,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z7171,(R u65 Z29 65)⟩,⟨(R u88 Z1212 88),(R (R Z5208 u26 26) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2191,(R Z5669 u36 36),Z2191,Z2191⟩,⟨(R u113 Z2946 113),(R Z6450 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3873,(R Z7635 u94 94),Z300⟩,⟨Z1421,(R (R Z5283 u84 84) u102 102),Z1421,Z1421⟩,⟨Z2366,(R (R Z5758 u36 36) u102 102),Z2366,Z2366⟩,⟨Z3106,Z6591,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4819 u26 26) u72 72) u106 106),(R Z7760 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z5915,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3252 127),Z6739,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z922,(R (R Z5104 u26 26) u78 78),Z922,Z922⟩,⟨Z1941,(R (R (R Z5542 u26 26) u36 36) u102 102),Z1941,Z1941⟩,⟨Z2767,Z6164,Z2767,Z2767⟩,⟨Z3465,Z6880,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7359,Z88⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z5226 u26 26) u84 84) u102 102),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2245,(R (R Z5708 u36 36) u102 102),Z2245,Z2245⟩,⟨(R Z2989 u26 26),(R Z6494 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4267,(R Z7662 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1471,(R Z5303 u84 84),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5775 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3137 63),Z6622,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4852 u72 72) u106 106),Z7805,(R Z692 u6 6)⟩,⟨(R Z1788 u36 36),(R (R Z5466 u36 36) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z5999,Z2652,Z2652⟩,⟨(R u63 Z3270 63),Z6777,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u18 Z974 18),(R Z5134 u78 78),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u104 Z2062 104),(R Z5563 u26 26),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2801,Z6264,Z2801,Z2801⟩,⟨Z3543,Z7081,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z7429 u108 108),(R u65 Z130 65)⟩,⟨Z1330,(R Z5247 u84 84),Z1330,Z1330⟩,⟨Z2326,(R Z5725 u106 106),Z2326,Z2326⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨Z466,(R (R Z4767 u72 72) u78 78),(R (R Z7692 u94 94) u108 108),Z466⟩,⟨Z1514,(R (R Z5333 u26 26) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2515 49),(R (R Z5799 u102 102) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,Z6670,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4886 u72 72) u106 106),(R Z7844 u108 108),(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),Z5505,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2685,Z6106,Z2685,Z2685⟩,⟨Z3317,Z6825,Z3317,Z3317⟩⟩,⟨⟨Z1053,(R (R Z5153 u36 36) u78 78),Z1053,Z1053⟩,⟨Z2105,(R Z5585 u26 26),Z2105,Z2105⟩,⟨(R u127 Z2850 127),(R Z6307 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3602,(R Z7125 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3830,(R Z7573 u108 108),(R Z218 u6 6)⟩,⟨Z1376,(R Z5266 u84 84),Z1376,Z1376⟩,⟨Z2350,Z5742,Z2350,Z2350⟩,⟨Z3079,Z6560,Z3079,Z3079⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4799 u26 26) u72 72),(R Z7728 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,(R Z5399 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z5838 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3227 u94 94),Z6694,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5076 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1892,(R Z5526 u26 26),Z1892,Z1892⟩,⟨(R u49 Z2719 49),Z6139,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3393,Z6844,Z3393,Z3393⟩⟩,⟨⟨(R u88 Z1106 88),(R (R Z5173 u78 78) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2142,(R Z5623 u102 102),Z2142,Z2142⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6406 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3642,Z7149,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33468 ok33468)
